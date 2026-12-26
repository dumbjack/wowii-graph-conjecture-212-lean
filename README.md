# Written on the Wall II — Conjecture 212 Disproof in Lean 4

Formalization of the disproof of **Written on the Wall II, Conjecture 212** (`WrittenOnTheWallII.GraphConjecture212.conjecture212`) from [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture212.lean) in Lean 4 (`v4.36.0`).

## Statement

WOWII Conjecture 212 claimed that every finite connected simple graph $G$ on $n > 1$ vertices has a Hamiltonian path whenever

$$2 \bigl(\mathrm{median}(\overline{G}) - 1\bigr) \le |N(A) \setminus A|,$$

where $\mathrm{median}(\overline{G})$ is the median of the degree sequence of the complement $\overline{G}$, $A$ is the set of vertices of minimum degree, and $N(A)$ is the set of vertices adjacent to a vertex of $A$.

The theorem `WrittenOnTheWallII.GraphConjecture212.conjecture212` proves the negation of this claim.

## Counterexample & Proof Overview

Take the $11$-vertex graph on `Fin 11` with the $24$ edges listed in the register (`0-5, 0-6, 0-7, 0-8, 0-9, 0-10, 1-6, 1-7, 2-9, 2-10, 3-9, 3-10, 4-9, 4-10, 5-8, 6-7, 6-8, 6-9, 6-10, 7-8, 7-9, 7-10, 8-9, 8-10`):

- **Connectivity**: Every vertex reaches $9$ in at most $2$ steps.
- **Complement degree sequence & median**: $\overline{G}$ has sorted degree sequence $[3, 3, 4, 4, 4, 4, 8, 8, 8, 8, 8]$, so $\mathrm{median}(\overline{G}) = 4$ and $2(\mathrm{median}(\overline{G}) - 1) = 6$.
- **Minimum degree neighborhood**: $\delta(G) = 2$ with $A = \{1, 2, 3, 4, 5\}$ and $N(A) \setminus A = \{0, 6, 7, 8, 9, 10\}$, so $|N(A) \setminus A| = 6 \ge 6$.
- **No Hamiltonian path**: Removing the $2$-vertex separator $S = \{9, 10\}$ partitions the remaining vertices into $4$ mutually non-adjacent components ($\{0, 1, 5, 6, 7, 8\}$, $\{2\}$, $\{3\}$, and $\{4\}$). By induction on walks, any walk can visit at most $|S \cap \mathrm{support}| + 1$ of these components; a Hamiltonian path visits $S$ only twice, so it can reach at most $3 < 4$ components.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build` compiles `Solution` with 0 errors, 0 warnings, and 0 `sorry`
- **Axioms**: `propext`, `Classical.choice`, `Quot.sound` only
- **Statement fidelity**: `set_option pp.all true` output for `SimpleGraph.degreeSequence` and `WrittenOnTheWallII.GraphConjecture212.conjecture212` matches `Challenge.lean` identically

## References

- E. DeLaViña, *Written on the Wall II: Conjectures of Graffiti.pc*, Conjecture 212: https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html
- `google-deepmind/formal-conjectures`: https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture212.lean

## Contributions and license

- Project lead: 洪浩淼 (Hong Haomiao)
- License: Apache-2.0

Hong Haomiao directed the project and maintains the repository. Gemini Neon generated and debugged the Lean proofs. Codex reviewed the metadata, recompiled the Lean files and checked the target signatures and axioms. The intentional placeholders in `Challenge.lean` specify the comparison targets.
