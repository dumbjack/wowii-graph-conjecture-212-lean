/-
Copyright 2026 Hong Haomiao (洪浩淼).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.Multiset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The degree sequence of a graph, sorted in nondecreasing order. -/
noncomputable def degreeSequence (G : SimpleGraph α) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture212

open SimpleGraph

private def counterAdjBool (u v : Fin 11) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && (b == 5 || b == 6 || b == 7 || b == 8 || b == 9 || b == 10)) ||
  (a == 1 && (b == 6 || b == 7)) ||
  ((a == 2 || a == 3 || a == 4) && (b == 9 || b == 10)) ||
  (a == 5 && b == 8) ||
  (a == 6 && (b == 7 || b == 8 || b == 9 || b == 10)) ||
  (a == 7 && (b == 8 || b == 9 || b == 10)) ||
  (a == 8 && (b == 9 || b == 10))

private def counterGraph : SimpleGraph (Fin 11) where
  Adj u v := counterAdjBool u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel counterGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (counterAdjBool u v = true))

private lemma counterGraph_connected : counterGraph.Connected := by
  refine ⟨fun u v => ?_⟩
  have h9 : ∀ w : Fin 11, counterGraph.Reachable w 9 := by
    intro w
    fin_cases w
    · exact Adj.reachable (by decide : counterGraph.Adj 0 9)
    · exact (Adj.reachable (by decide : counterGraph.Adj 1 6)).trans
        (Adj.reachable (by decide : counterGraph.Adj 6 9))
    · exact Adj.reachable (by decide : counterGraph.Adj 2 9)
    · exact Adj.reachable (by decide : counterGraph.Adj 3 9)
    · exact Adj.reachable (by decide : counterGraph.Adj 4 9)
    · exact (Adj.reachable (by decide : counterGraph.Adj 5 0)).trans
        (Adj.reachable (by decide : counterGraph.Adj 0 9))
    · exact Adj.reachable (by decide : counterGraph.Adj 6 9)
    · exact Adj.reachable (by decide : counterGraph.Adj 7 9)
    · exact Adj.reachable (by decide : counterGraph.Adj 8 9)
    · exact Reachable.refl 9
    · exact (Adj.reachable (by decide : counterGraph.Adj 10 0)).trans
        (Adj.reachable (by decide : counterGraph.Adj 0 9))
  exact (h9 u).trans (h9 v).symm

private lemma deg_vals :
    counterGraph.degree 0 = 6 ∧ counterGraph.degree 1 = 2 ∧
    counterGraph.degree 2 = 2 ∧ counterGraph.degree 3 = 2 ∧
    counterGraph.degree 4 = 2 ∧ counterGraph.degree 5 = 2 ∧
    counterGraph.degree 6 = 6 ∧ counterGraph.degree 7 = 6 ∧
    counterGraph.degree 8 = 6 ∧ counterGraph.degree 9 = 7 ∧
    counterGraph.degree 10 = 7 := by
  decide

private lemma minDegree_eq_two : counterGraph.minDegree = 2 := by
  apply le_antisymm
  · exact (counterGraph.minDegree_le_degree 1).trans (by rw [deg_vals.2.1])
  · obtain ⟨v, hv⟩ := counterGraph.exists_minimal_degree_vertex
    rw [hv]
    fin_cases v <;> simp [deg_vals]

private lemma degreeSequence_compl :
    degreeSequence counterGraphᶜ = [3, 3, 4, 4, 4, 4, 8, 8, 8, 8, 8] := by
  unfold SimpleGraph.degreeSequence
  have hval : (Finset.univ.val.map fun v : Fin 11 => counterGraphᶜ.degree v) =
      ({3, 3, 4, 4, 4, 4, 8, 8, 8, 8, 8} : Multiset ℕ) := by
    decide
  rw [hval]
  have hsorted : ([3, 3, 4, 4, 4, 4, 8, 8, 8, 8, 8] : List ℕ).Pairwise (· ≤ ·) := by decide
  have hperm : (({3, 3, 4, 4, 4, 4, 8, 8, 8, 8, 8} : Multiset ℕ).sort (· ≤ ·)).Perm
      [3, 3, 4, 4, 4, 4, 8, 8, 8, 8, 8] := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
    rfl
  exact hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hsorted

private lemma setA_eq :
    (Finset.univ.filter fun v : Fin 11 => counterGraph.degree v = counterGraph.minDegree) =
      {1, 2, 3, 4, 5} := by
  rw [minDegree_eq_two]
  decide

private lemma card_NA_sdiff_A :
    let A := Finset.univ.filter fun v : Fin 11 => counterGraph.degree v = counterGraph.minDegree
    let NA := Finset.univ.filter fun v : Fin 11 => ∃ u ∈ A, counterGraph.Adj u v
    (NA \ A).card = 6 := by
  dsimp only
  rw [setA_eq]
  decide

private def isSep (v : Fin 11) : Bool := decide (9 ≤ v.val)

private def compId (v : Fin 11) : Option (Fin 4) :=
  if v.val ≥ 9 then none
  else if v.val = 2 then some 1
  else if v.val = 3 then some 2
  else if v.val = 4 then some 3
  else some 0

private lemma adj_same_comp {u v : Fin 11} (h : counterGraph.Adj u v)
    (hu : isSep u = false) (hv : isSep v = false) : compId u = compId v := by
  revert h hu hv
  fin_cases u <;> fin_cases v <;> decide

private lemma compId_eq_none_of_isSep {u : Fin 11} (h : isSep u = true) : compId u = none := by
  revert h
  fin_cases u <;> decide

private lemma walk_comp_bound :
    ∀ {u v : Fin 11} (p : counterGraph.Walk u v),
      (p.support.filterMap compId).toFinset.card ≤
        p.support.countP isSep + (if isSep u then 0 else 1)
  | u, _, .nil => by
    cases h : isSep u
    · simp only [Walk.support_nil, List.countP_cons, List.countP_nil, h,
        Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      cases hc : compId u with
      | none => simp [List.filterMap_cons_none hc]
      | some c => simp [List.filterMap_cons_some hc]
    · simp only [Walk.support_nil, List.countP_cons, List.countP_nil, h,
        ↓reduceIte, List.filterMap_cons_none (compId_eq_none_of_isSep h), List.filterMap_nil,
        List.toFinset_nil, Finset.card_empty]
      omega
  | u, _, @Walk.cons _ _ _ w _ hadj q => by
    have ih := walk_comp_bound q
    cases hu : isSep u
    · cases hw : isSep w
      · have hsame : compId u = compId w := adj_same_comp hadj hu hw
        have hmem_w : w ∈ q.support := Walk.start_mem_support q
        have hsub : ( (Walk.cons hadj q).support.filterMap compId ).toFinset =
            (q.support.filterMap compId).toFinset := by
          ext c
          simp only [Walk.support_cons, List.mem_toFinset, List.mem_filterMap, List.mem_cons]
          constructor
          · rintro ⟨x, rfl | hx, hcx⟩
            · exact ⟨w, hmem_w, hsame.symm.trans hcx⟩
            · exact ⟨x, hx, hcx⟩
          · rintro ⟨x, hx, hcx⟩
            exact ⟨x, Or.inr hx, hcx⟩
        rw [hsub]
        simp only [Walk.support_cons, List.countP_cons, hu, hw, Bool.false_eq_true, ↓reduceIte] at ih ⊢
        omega
      · simp only [Walk.support_cons, List.countP_cons, hu, hw, Bool.false_eq_true, ↓reduceIte] at ih ⊢
        cases hc : compId u with
        | none =>
          rw [List.filterMap_cons_none hc]
          omega
        | some c =>
          rw [List.filterMap_cons_some hc, List.toFinset_cons]
          have := Finset.card_insert_le c (q.support.filterMap compId).toFinset
          omega
    · have hnone : compId u = none := compId_eq_none_of_isSep hu
      simp only [Walk.support_cons, List.countP_cons, hu, ↓reduceIte,
        List.filterMap_cons_none hnone] at ih ⊢
      cases hw : isSep w <;> simp only [hw, Bool.false_eq_true, ↓reduceIte] at ih <;> omega

private lemma no_hamiltonian_path :
    ¬ ∃ a b : Fin 11, ∃ p : counterGraph.Walk a b, p.IsHamiltonian := by
  rintro ⟨a, b, p, hp⟩
  have hperm : p.support.Perm (List.finRange 11) := by
    rw [List.perm_iff_count]
    intro v
    rw [hp v, List.count_finRange]
  have hsep : p.support.countP isSep = 2 := by
    rw [hperm.countP_eq]
    decide
  have hcomp : (p.support.filterMap compId).toFinset.card = 4 := by
    have heq : (p.support.filterMap compId).toFinset = Finset.univ := by
      ext c
      simp only [List.mem_toFinset, List.mem_filterMap, Finset.mem_univ, iff_true]
      fin_cases c
      · exact ⟨0, by rw [hperm.mem_iff]; decide, by decide⟩
      · exact ⟨2, by rw [hperm.mem_iff]; decide, by decide⟩
      · exact ⟨3, by rw [hperm.mem_iff]; decide, by decide⟩
      · exact ⟨4, by rw [hperm.mem_iff]; decide, by decide⟩
    rw [heq]
    decide
  have hb := walk_comp_bound p
  rw [hcomp, hsep] at hb
  cases ha : isSep a <;> simp [ha] at hb

/--
WOWII Conjecture 212 claims that a simple connected graph $G$ on $n > 1$ vertices has a Hamiltonian
path if
$$2 \bigl(\mathrm{median}(\overline{G}) - 1\bigr) \le |N(A) \setminus A|,$$
where $\mathrm{median}(\overline{G})$ is the median of the degree sequence of the complement
$\overline{G}$ (the mean of the two middle entries when $n$ is even), $A$ is the set of vertices of
minimum degree, and $N(A)$ is the set of vertices adjacent to a vertex of $A$.

The claim is false.
-/
theorem conjecture212 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      let d := degreeSequence Gᶜ
      let n := Fintype.card α
      let median : ℝ :=
        if Odd n then d.getD (n / 2) 0 else (d.getD (n / 2 - 1) 0 + d.getD (n / 2) 0) / 2
      let A := Finset.univ.filter fun v => G.degree v = G.minDegree
      let NA := Finset.univ.filter fun v => ∃ u ∈ A, G.Adj u v
      2 * (median - 1) ≤ (NA \ A).card →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  intro hall
  have h := hall (Fin 11) counterGraph counterGraph_connected (by decide)
  have hcond :
      let d := degreeSequence counterGraphᶜ
      let n := Fintype.card (Fin 11)
      let median : ℝ :=
        if Odd n then d.getD (n / 2) 0 else (d.getD (n / 2 - 1) 0 + d.getD (n / 2) 0) / 2
      let A := Finset.univ.filter fun v => counterGraph.degree v = counterGraph.minDegree
      let NA := Finset.univ.filter fun v => ∃ u ∈ A, counterGraph.Adj u v
      2 * (median - 1) ≤ (NA \ A).card := by
    dsimp only
    rw [degreeSequence_compl]
    have hodd : Odd (Fintype.card (Fin 11)) := ⟨5, by decide⟩
    rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hodd))]
    have hcard : ((Finset.univ.filter fun v : Fin 11 =>
        ∃ u ∈ Finset.univ.filter fun v : Fin 11 => counterGraph.degree v = counterGraph.minDegree,
        counterGraph.Adj u v) \
        (Finset.univ.filter fun v : Fin 11 => counterGraph.degree v = counterGraph.minDegree)).card = 6 :=
      card_NA_sdiff_A
    rw [hcard]
    norm_num
  exact no_hamiltonian_path (h hcond)

end WrittenOnTheWallII.GraphConjecture212
