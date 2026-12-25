# OQM N23: the Gazi et al. equality box is quantum exactly when it is local, proved in Lean

**Status: proved in Lean 4.37.1 with Mathlib v4.37.1, with Lean's module system.** The package has
seven Lean files and 1,367 lines, with no added axiom, no `native_decide` and no `sorry` outside the
statement file [Challenge.lean](lean/Challenge.lean). The two compared theorems and the lemmas they
rest on depend only on `propext`, `Classical.choice` and `Quot.sound`
([output/axioms.txt](output/axioms.txt)), and a clean-room build with a `leanchecker` replay of all
seven modules passed ([output/replay.txt](output/replay.txt)). The answer is not new: Zach Sparks
claimed it in a research note in December 2026, and the witness and the local model used here are
his; he also published Lean code for the exclusion from the commuting-operator set (see
[Credits](#credits)). What this repository adds is a machine-checked proof of the whole statement,
both directions for the local set and for each of the four quantum sets, in which one step is
proved differently, with a statement file that imports only Mathlib.

## The question

Gazi, Chatterjee, Karmakar, Patra, Banik and Das Bhowmik
([arXiv:2610.41448](https://arxiv.org/abs/2610.41448v1), version 1, Table 2) study the following box
`p_N(ab|xy)` with `N` settings per party and two outcomes:

| settings | `ab = 00` | `01` | `10` | `11` |
|---|---|---|---|---|
| `x = y` | 1/17 | 2/17 | 2/17 | 12/17 |
| `x ≠ y` | 0 | 3/17 | 3/17 | 11/17 |

They prove that `p_N` is almost quantum for every `N ≥ 2` (Theorem 2), local if and only if
`N ≤ 13` (Proposition 1), and outside the commuting-operator set for `N ≥ 18` (Corollary 2). At the
end of Section 6, after Proposition 1 (p. 19 of version 1), they write: "Whether it is quantum for
14 ≤ N ≤ 17 is left open." The Open Quantum Problems catalogue lists the question as
[entry N23](https://openquantumproblems.com/p/N23): for `14 ≤ N ≤ 17`, does `p_N` belong to the
finite-dimensional, the spatial, the approximate or the commuting-operator quantum set? The
catalogue also reports that the sequential bound (S44) of Chaturvedi and Pawłowski
([arXiv:2611.21371](https://arxiv.org/abs/2611.21371v1)), which holds at every level of the
Navascués–Pironio–Acín hierarchy that contains the tested words, reads `(m + 2)/17 ≤ 1` on `m`
settings of `p_N` and so excludes `N ≥ 16`. According to the catalogue, their paper does not make
this reduction to the box; the catalogue attributes it to Zach Sparks and checked it. Sparks's note
in turn credits the exclusion of `N ≥ 16` to Chaturvedi and Pawłowski and counts `N = 14` and
`N = 15` as its own additions (see [Credits](#credits)).

## Why it matters

Gazi et al. built `p_N` to separate almost-quantum correlations, the `1 + AB` level of the
Navascués–Pironio–Acín hierarchy, from commuting-operator correlations. In a zero-error test of
equality of `N ≥ 3` labels with one bit of communication, every quantum model, up to commuting
operators, certifies equality with probability at most `1/N` (their Theorem 1 and Corollary 1), the
value of shared randomness, whereas `p_N` does so with probability `1/17` at every `N`. Their face witness excludes `p_N` from the quantum sets only from
`N = 18`, while `p_N` is nonlocal from `N = 14`, which left the window `14 ≤ N ≤ 17`. The theorem
here closes it: for this box the quantum and the local thresholds coincide, so, with Theorem 2 of
Gazi et al. (not formalized here), `p_N` is almost quantum and in none of the quantum sets for every
`N ≥ 14`. The separation therefore begins exactly where nonlocality does. The tool is the linear
inequality `169 S + N (W − 25 D) ≥ 0` (see [How the proof goes](#how-the-proof-goes)), valid for
every commuting-operator correlation with two outcomes and any number of settings, without the
exact zeros that the face witness of Gazi et al. requires. The question concerns researchers on Bell
nonlocality and the boundary of the quantum set of correlations: the Navascués–Pironio–Acín
hierarchy and almost-quantum correlations.

## The result

Two theorems, for Hilbert spaces in any universe `u`:

* **`N23.threshold`.** For every `N`, the box `p_N` lies in the local set if and only if `N ≤ 13`.
  The same holds, separately, for each of the four quantum sets: the finite-dimensional set `Cq`,
  the spatial set `Cqs`, the approximate set `Cqa` and the commuting-operator set `Cqc`.
* **`N23.outsideQuantum`.** For `14 ≤ N ≤ 17`, the box lies in none of `Cq`, `Cqs`, `Cqa` and `Cqc`.
  This answers the question of N23 in the negative, for each of the four sets.

In Lean ([lean/N23/Defs.lean](lean/N23/Defs.lean), copied without change into
[lean/Challenge.lean](lean/Challenge.lean)):

```lean
def OutsideQuantum.{u} : Prop :=
  ∀ N : ℕ, 14 ≤ N → N ≤ 17 →
    box N ∉ Cq N ∧ box N ∉ Cqs.{u} N ∧ box N ∉ Cqa N ∧ box N ∉ Cqc.{u} N

def Threshold.{u} : Prop :=
  ∀ N : ℕ, (box N ∈ Local N ↔ N ≤ 13) ∧ (box N ∈ Cq N ↔ N ≤ 13) ∧ (box N ∈ Cqs.{u} N ↔ N ≤ 13) ∧
    (box N ∈ Cqa N ↔ N ≤ 13) ∧ (box N ∈ Cqc.{u} N ↔ N ≤ 13)

theorem threshold.{u} : Threshold.{u}            -- proved in N23/Main.lean
theorem outsideQuantum.{u} : OutsideQuantum.{u}  -- proved in N23/Main.lean
```

[lean/comparator.json](lean/comparator.json) selects these two theorems. Two more theorems are
proved but not compared:

* **`N23.no_state_realizes_box`** ([Main.lean](lean/N23/Main.lean)). Let `N ≥ 14`, and let `E x`
  and `F y` be two-outcome measurements in a unital C*-algebra such that every `E x a` commutes with
  every `F y b`. Then no positive functional `φ` satisfies `p_N(ab|xy) = φ(E x a · F y b)` for all
  `a, b, x, y`. On `B(H)` this covers every state, normal or not.
* **`N23.paper_threshold`** ([PaperSets.lean](lean/N23/PaperSets.lean)). The threshold for the sets
  exactly as Gazi et al. define them (see below).

## The definitions, compared with the catalogue entry

All definitions are in [lean/N23/Defs.lean](lean/N23/Defs.lean), each with a docstring. A table
`p : Table N` is a real function `p a b x y` of the outcomes `a, b : Fin 2` and the settings
`x, y : Fin N`. A two-outcome POVM is a pair of positive operators summing to the identity
(`IsPOVM`; `IsMatrixPOVM` for positive semidefinite matrices).

| Catalogue entry | Lean | Notes |
|---|---|---|
| the box `p_N` | `box N a b x y`: entry `(a, b)` of the matrix `!![δ, 3 - δ; 3 - δ, 11 + δ] / 17`, with `δ = 1` if `x = y` and `δ = 0` otherwise | `box_eq_paperBox` proves that it is the paper's Table 2, and `box_probability` that each `p_N(··\|xy)` is a probability distribution with both marginals 3/17 (in PaperSets.lean). |
| local | `Local N`: a shared variable with `k` values and weights `w i ≥ 0` summing to 1; Alice answers `f i x` and Bob `g i y` | Deterministic answers; the paper allows random responses. |
| `C_q`, finite-dimensional | `Cq N`: dimensions `d`, `e`; POVMs `E x` and `F y` given by complex `d × d` and `e × e` matrices; a density matrix `ρ` on `ℂ^d ⊗ ℂ^e`; `p = Tr((E x a ⊗ F y b) ρ)`, with the Kronecker product | A unit vector `ψ` is the case `ρ = ψψ*`. |
| `C_qs`, spatial | `Cqs N`: complex Hilbert spaces `H` and `K` of any dimension; POVMs of bounded operators; a unit vector `ψ` of the completion of the algebraic tensor product `H ⊗ K`; `p = ⟪ψ, (E x a ⊗ F y b) ψ⟫` | The completion is the Hilbert space tensor product: its norm comes from the inner product with `⟪v ⊗ w, v' ⊗ w'⟫ = ⟪v, v'⟫ ⟪w, w'⟫`. `tensorOp S T`, the operator `S ⊗ T`, is the continuous extension of `v ⊗ w ↦ S v ⊗ T w`. Mathlib's `extend` returns `0` unless the embedding is dense and uniformly inducing; the embedding of `H ⊗ K` into its completion is both, and `tensorOp_coe` (Models.lean) proves that `tensorOp S T` agrees with `S ⊗ T` on `H ⊗ K`. |
| `C_qa`, approximate | `Cqa N := closure (Cq N)` | Closure for entrywise convergence of tables. |
| `C_qc`, commuting-operator | `Cqc N`: one complex Hilbert space `H`; POVMs `E x` and `F y` on `H`, every `E x a` commuting with every `F y b`; a unit vector `ψ`; `p = ⟪ψ, E x a F y b ψ⟫` | |

## Modelling choices and caveats

A separate agent reviewed the statement before the proofs, and another audited the package after
them (see [How this was made](#how-this-was-made)). These points came up.

* **Measurements.** The paper defines the quantum sets with projective measurements; here any
  two-outcome POVMs are allowed. This can only enlarge the quantum sets, so the exclusion proved
  here is at least as strong as the one asked for, and for `N ≤ 13` the box is realized with
  projections anyway. The paper notes that POVMs give the same `C_q` and `C_qc`.
* **States.** `Cq` allows density matrices, which the paper says give nothing new. `Cqs` and `Cqc`
  use unit vectors, as in the paper and the catalogue. Other states, normal or not, are covered by
  `no_state_realizes_box`, outside the comparison.
* **Local models.** `Local` uses finitely many values of the shared variable and deterministic
  answers. The paper allows random responses, which are mixtures of deterministic ones; the
  equivalence is not proved here, but `paper_threshold` covers the paper's local set.
* **The paper's own definitions.** [PaperSets.lean](lean/N23/PaperSets.lean) transcribes them:
  `PaperLocal` (random responses, finitely many values of the shared variable), `PaperCq`
  (projective measurements and a unit vector, in coordinates), `PaperCqs` (projective measurements
  and a unit vector of a Hilbert tensor product given by its universal property) and `PaperCqc`.
  Each of the paper's quantum sets lies in the corresponding Lean set, the paper's local set lies in
  `Cq`, and the 17-label model below lies in each of the paper's sets. Hence `paper_threshold`: the
  box lies in the paper's local set, `C_q`, `C_qs`, closure of `C_q` or `C_qc` if and only if
  `N ≤ 13`.
* **`Cqa`** is defined as the closure of `Cq`. The paper also writes it as the closure of `C_qs`;
  that equality is not proved here.
* **The chain** `C_q ⊆ C_qs ⊆ C_qa ⊆ C_qc`, which the catalogue recalls, is not part of the
  statement and is not proved. Each set is treated on its own; the proof uses only
  `Local ⊆ Cq`, `Local ⊆ Cqs`, `Cqs ⊆ Cqc` and `Cq ⊆ Cqa`.
* **Small `N`.** The catalogue takes `N ≥ 2`. `threshold` holds for every `N`, including `N = 0`,
  where the only table is the empty one, and `N = 1`.
* **Universes.** `Cqs` and `Cqc` take Hilbert spaces in a universe `u`, the same `u` for both
  spaces of `Cqs`. The theorems hold for every `u`.
* **One value of `t`.** The note proves `r + t² w − 2 t d ≥ 0` for every `t` in `[0, 1]` and
  deduces `d² ≤ r w`. Only `t = 1/13` is needed for the box, and only that case is formalized.
* **Not formalized.** The almost-quantum membership of `p_N` (Theorem 2 of the paper), and the
  note's later supplements: certificates for the Navascués–Pironio–Acín hierarchy at `N = 14`, a
  noise radius and a one-sided relaxation threshold.

## How the proof goes

**The witness** ([Exclusion.lean](lean/N23/Exclusion.lean)). For a table `p`, let
`S = Σ_{x,y} p(00|xy)`, `D = Σ_x p(00|xx)` and `W = Σ_x p(11|xx)`, and

```
witness N p = 169 S + N (W − 25 D).
```

On the box `S = D = N/17` and `W = 12N/17`, so `witness N (box N) = 13 N (13 − N) / 17`
(`witness_box`), which is negative for `N ≥ 14`. It remains to show that the witness is
nonnegative on each quantum set. This is the note's inequality `r + t² w − 2 t d ≥ 0` at
`t = 1/13`, with integer coefficients: `witness N p = 169 N² (r + w/169 − 2d/13)`, where `r` is the
mean of `p(00|xy)` over all pairs, `d` the mean of `p(00|xx)`, and `w` the mean of
`p(00|xx) + p(11|xx)`.

**The operator inequality.** Write `P_x = E x 0` and `Q_y = F y 0`, let `a` and `b` be the
averages of the `P_x` and of the `Q_y`, and let `c` be the average of the products `P_x Q_x`. Then
`a` and `b` commute, `0 ≤ c ≤ a ≤ 1` and `c ≤ b ≤ 1`. Replacing `p(ab|xy)` by `E x a · F y b` in the
witness gives `N² (169 a b + 1 − a − b − 24 c)` (`witnessOp`), so the claim is

```
24 c ≤ 169 a b + 1 − a − b          (operator_ineq)
```

It is proved in any unital C*-algebra, in three steps.

1. *A harmonic-mean bound* (`le_harmonicMean`). If `a + b` is invertible, with `i = (a + b)⁻¹`,
   then `c ≤ 2 a b i`. With `u = a i` and `v = b i` one has `u + v = 1`, `u b u + v a v = a b i` and
   `2 (u b u + v a v) − c = 2 u (b − c) u + 2 v (a − c) v + (u − v) c (u − v) ≥ 0`. The element `c`
   need not commute with `a` and `b`.
2. *An algebraic identity* (`harmonicMean_ineq`). With `h = a b i`,

   ```
   169 a b + 1 − a − b − 48 h
     = h (117 + 676 h) (a − b)² i + (1 − 26 h)² ((1 − a)(1 − b) + h ((1 − a) + (1 − b) + 2)).
   ```

   Only `a`, `b` and `i` occur, and they commute, so the identity is checked by
   `linear_combination` in a commutative ring (`exists_commRing`). Every term on the right is a
   product of commuting nonnegative elements. With step 1, `24 c ≤ 48 h ≤ 169 a b + 1 − a − b`
   (`operator_ineq_of_isUnit`).
3. *A limit* (`operator_ineq`). In general, apply steps 1 and 2 (`operator_ineq_of_isUnit`) to
   `(1 − ε) a + ε`, `(1 − ε) b + ε` and `(1 − ε) c` for `0 < ε < 1`; the first two then have an
   invertible sum. Let `ε → 0`, using that the order of a C*-algebra is closed.

**From operators to tables.**

* `witnessOp_nonneg`: the witness operator is nonnegative for two-outcome measurements in a unital
  C*-algebra whose effects commute across the parties.
* `witness_nonneg_of_positive`: hence `witness N p ≥ 0` whenever `p(ab|xy) = φ(E x a · F y b)` for
  a positive functional `φ`.
* `witness_nonneg_of_mem_Cqc`: on `B(H)`, take `φ(T) = ⟪ψ, T ψ⟫`.
* `witness_nonneg_of_mem_Cq`: on matrices, take `φ(T) = Tr(T ρ)`, with the commuting effects
  `E x a ⊗ 1` and `1 ⊗ F y b`.
* `Cqs_subset_Cqc` ([Models.lean](lean/N23/Models.lean)): a spatial strategy is a
  commuting-operator strategy on the Hilbert tensor product, with the effects `E x a ⊗ 1` and
  `1 ⊗ F y b`. The rules used for `tensorOp` (products, sums, positivity) are proved on the
  algebraic tensor product and pass to its completion by density and continuity.
* `witness_nonneg_of_mem_Cqa` ([Main.lean](lean/N23/Main.lean)): the witness is continuous, so it
  is nonnegative on the closure of `Cq`.

**The local model for `N ≤ 13`** ([Models.lean](lean/N23/Models.lean), `box_mem_Local`). This is
the note's model. A label `i` is uniform on `{0, …, 16}`. Alice answers 0 exactly on the labels
`{x, 13, 14}`, and Bob exactly on `{y, 15, 16}`. The two sets have three elements each and share
one label if `x = y` and none otherwise, so the numbers of labels giving `00, 01, 10, 11` are
`1, 2, 2, 12` on equal settings and `0, 3, 3, 11` on different ones. `card_labels` checks these
counts for all settings below 13 by `decide`. `Local_subset_Cq` realizes any local table with the
diagonal density matrix `Σ_i w_i |ii⟩⟨ii|` and diagonal projections, and `Local_subset_Cqs` with
the same projections and the unit vector `Σ_i √w_i e_i ⊗ e_i`.

**Assembly** ([Main.lean](lean/N23/Main.lean)). `threshold` combines the local model, the
nonnegativity of the witness on each set and `witness_box`. `outsideQuantum` is its case
`14 ≤ N ≤ 17`, and `no_state_realizes_box` applies `witness_nonneg_of_positive` directly.

### Compared with the note

* The note bounds `c` by two harmonic means, `h(a, b)` and `a + b − 1 + h(1 − a, 1 − b)`, takes a
  convex combination of the two bounds, and checks a scalar inequality on the joint spectrum of
  `a` and `b`, for every `t` in `[0, 1]`. Here only `t = 1/13` is treated: the first bound suffices,
  and the scalar inequality is replaced by the identity of step 2, which the proving agent derived
  for this formalization without opening Zach Sparks's Lean; whether that Lean or the literature
  uses a similar identity was not checked.
* The note defines `b/(a + b)` and `a/(a + b)` by the joint spectral calculus, with the value 1/2 on
  the joint kernel. Here the limit of step 3 replaces that construction.
* The note passes from operators to states by positivity or the GNS construction. Here one lemma
  about positive functionals gives `Cqc` (vector states), `Cq` (density matrices) and
  `no_state_realizes_box` (all states).
* The witness and the 17-label model are the note's. The note's own proof of the operator
  inequality was not checked line by line.

## Files

| File | Content |
|---|---|
| [lean/N23/Defs.lean](lean/N23/Defs.lean) | the statement: the box, the five sets, `OutsideQuantum`, `Threshold` (94 lines) |
| [lean/N23/Exclusion.lean](lean/N23/Exclusion.lean) | the witness, the operator inequality, nonnegativity on `Cq` and `Cqc` (334 lines) |
| [lean/N23/Models.lean](lean/N23/Models.lean) | `tensorOp`, `Cqs ⊆ Cqc`, `Local ⊆ Cq`, `Local ⊆ Cqs`, the 17-label model (311 lines) |
| [lean/N23/Main.lean](lean/N23/Main.lean) | `Cqa`, `threshold`, `outsideQuantum`, `no_state_realizes_box` (78 lines) |
| [lean/N23/PaperSets.lean](lean/N23/PaperSets.lean) | the paper's definitions and `paper_threshold` (416 lines) |
| [lean/Challenge.lean](lean/Challenge.lean) | the definitions of Defs and the two theorems with `sorry`; imports only Mathlib (122 lines) |
| [lean/Solution.lean](lean/Solution.lean) | imports Main, which proves the two theorems (12 lines) |
| [lean/comparator.json](lean/comparator.json) | the Comparator configuration |
| [lean/formalization.yaml](lean/formalization.yaml) | metadata: sources, authorship, AI use, review |
| [lean/build.sh](lean/build.sh) | a build with plain `lean`, without lake |
| [output/axioms.txt](output/axioms.txt) | the axiom report |
| [output/replay.txt](output/replay.txt) | the report of the clean-room build and `leanchecker` replay |

## How to check it

**With lake.** With Lean 4.37.1 (through [elan](https://github.com/leanprover/elan);
`lean/lean-toolchain` selects it), run in `lean/`:

```sh
lake exe cache get
lake build
lake comparator
```

`lake-manifest.json` pins Mathlib at tag v4.37.1 (commit `58f6e1ab`). `lake build` builds the
libraries `N23`, `Challenge` and `Solution`; the only warnings expected are the two `sorry`s of
Challenge.lean. `lake comparator` reads `comparator.json` and checks that `N23.threshold` and
`N23.outsideQuantum`, as provided by Solution.lean, have the statements of Challenge.lean, which
imports only Mathlib, with the same definitions, and that their proofs use no axioms other than
`propext`, `Quot.sound` and `Classical.choice`. It needs Linux with bubblewrap. The workflow
[palomar-preflight.yml](.github/workflows/palomar-preflight.yml) runs Palomar's own verification on
a given commit, which also checks the exported proofs with Lean's kernel and the independent kernel
con-ron, and replays them in NanoDa as an advisory check.

**Without lake.** [lean/build.sh](lean/build.sh) compiles each module with plain `lean` against a
prebuilt Mathlib v4.37.1, with warnings counted as errors; Challenge.lean is compiled without that
option and may print only its two `sorry` warnings. The script then prints the axioms of
`threshold`, `outsideQuantum`, `no_state_realizes_box` and `paper_threshold`, failing on any axiom
other than the three standard ones, and replays every module in the kernel with `leanchecker`. Set
`LEAN` to a Lean 4.37.1 binary and `PKG` to a directory of built lake packages; the defaults are
paths on the machine where the proof was checked.

**What has been run.**

* On Lean 4.37.1 (this version), 24 December 2026: every module compiled with warnings as errors,
  and Challenge.lean with only its two `sorry` warnings; then the axiom report
  [output/axioms.txt](output/axioms.txt).
* On Lean 4.37.1, the same day, on a fresh copy of the same seven files (same sha256): a clean-room
  check, with a scan for forbidden constructs, the same strict build module by module, the axioms
  of the two compared theorems, and a `leanchecker` replay of all seven modules (N23.Defs,
  N23.Exclusion, N23.Models, N23.Main, N23.PaperSets, Challenge, Solution). Everything passed; the
  report is [output/replay.txt](output/replay.txt). This check used the coordinating agent's own
  scripts, with plain `lean` and without lake; `lean/build.sh` itself, which runs the same steps,
  has not been run on this version.
* `lake comparator` has not been run locally. Comparator, Lean's kernel and con-ron are run by
  Palomar's verification, whose report for the submitted commit is the record of that check.
* On Lean 4.33.0 (the first version, before the module system, Challenge.lean, Solution.lean and
  PaperSets.lean): a build of a fresh copy with warnings as errors, the axiom check, and a
  `leanchecker` replay of the four modules Defs, Exclusion, Models and Main.
* The port to Lean 4.37.1 changed no statement. Defs.lean differs from the Lean 4.33.0 version only
  in its module header (`module` and `public import Mathlib` instead of `import Mathlib`), in its
  `noncomputable section` line, which became `@[expose] public noncomputable section`, and in the
  line breaks of six docstrings. The definitions in Challenge.lean are those of Defs.lean, byte for
  byte.

## Credits

* **The box and the question** are due to Rafiuddin Gazi, Biswadeep Chatterjee, Jayashree Karmakar,
  Ram Krishna Patra, Manik Banik and Anandamay Das Bhowmik, "An Unbounded Separation of
  Almost-Quantum and Commuting-Operator Correlations in Zero-Error Communication",
  [arXiv:2610.41448](https://arxiv.org/abs/2610.41448v1) (version 1, 30 October 2026). They proved
  the threshold for local models and the exclusion for `N ≥ 18`.
* **The answer** was claimed by Zach Sparks (falsIF.ai) in "An exact quantum membership threshold
  for the fixed Gazi et al. equality box", a research note dated 10 December 2026
  ([commit 6c48867](https://github.com/zpsparks2026/falsifai-quantum-correlations/blob/6c48867e242843759e74fc481d4657c69e2dc2da/harmonic-mean-bounds/fixed-box-threshold/README.md);
  consolidated record at
  [commit 18d5ac8](https://github.com/zpsparks2026/falsifai-quantum-correlations/blob/18d5ac8cd5a56f6e712b7160f1b04cc8b7e1ef5f/harmonic-mean-bounds/fixed-box-threshold/CONSOLIDATED.md)),
  submitted to the catalogue in
  [issue #141](https://github.com/jpbruneton/open_quantum_problems/issues/141). The threshold
  `N ≤ 13` for the four quantum sets (the local threshold is Proposition 1 of Gazi et al.), the
  integer witness `169 S + N (W − 25 D)` at `t = 1/13` with its value `13 N (13 − N) / 17`, and the
  17-label local model are his. The note reports GPT-6.2 assistance under his direction. For its
  harmonic-mean bounds it cites Z. Tarcsay, "On the parallel sum of positive operators, forms, and
  functionals", Acta Math. Hungar. 147, 408–426 (2015).
* **The exclusion of `N ≥ 16`.** According to the catalogue, in its entry and in its
  [review of 17 December 2026](https://github.com/jpbruneton/open_quantum_problems/blob/main/docs/reviews/2026-12-17-literature-update.md),
  the sequential bound (S44) of A. Chaturvedi and M. Pawłowski, "Information Causality Defeats
  Every Finite NPA Level", [arXiv:2611.21371](https://arxiv.org/abs/2611.21371v1) (Supplement S5.1,
  as the catalogue and the note cite it), reads `(m + 2)/17 ≤ 1` on `m` settings of the box and so
  excludes `N ≥ 16`. Also according to the catalogue, their paper does not apply the bound to this
  box: the reduction is Zach Sparks's, and the catalogue checked it. Sparks's note credits the
  exclusion of `N ≥ 16` to Chaturvedi and Pawłowski and counts `N = 14` and `N = 15` as its own
  additions. Their paper was not read for this formalization and is not used in the proof.
* **Earlier Lean.** Zach Sparks also published Lean code for the exclusion half
  ([`N23.gazi_box_commuting_operator_bound`, commit 70a107a](https://github.com/zpsparks2026/falsifai-quantum-correlations/blob/70a107a28972c681386cca0d383cfe1de86211b8/harmonic-mean-bounds/fixed-box-threshold/lean/N23/Hilbert.lean)):
  if positive contractions `P_i` and `Q_j` on a complex Hilbert space commute across the parties,
  and a unit vector gives the correlations `δ_ij/17` and the marginals `3/17` of the box, then
  `n ≤ 13`. Its proof applies an operator inequality from his `N23/Main.lean`, which was not read
  here; judging from the coefficients 169 and 24 in that proof, it is the same integer inequality
  at `t = 1/13`. According to the catalogue, the local model and the passage from general states to
  vector states are not formalized there, and its build was not rerun here. This repository does
  not use it, and no code from it appears here. The agents that wrote, reviewed and audited the
  statement here read its main theorem for comparison, and the file was read in full for this
  account after the proofs were complete; the agent that proved the exclusion did not open it.
* **The catalogue** "Open Problems in Quantum Mechanics for AI Agents" (J.-P. Bruneton and
  contributors), for the entry and its account of the literature.
* **Mathlib and Lean**, on which everything here rests.

No novelty is claimed. The sources above come from the catalogue entry, the catalogue's review of
17 December 2026 and the note; no further literature search was made.

## How this was made

Brett Kuprel chose the problem and directed the work. Anthropic's Claude, running as Claude Code
agents, wrote everything in this repository: the Lean statement, the proofs, this README, the
metadata and the build script. The statement (Defs.lean) was written first. Before any proof was
attempted, a separate agent reviewed it against the paper, the note and the catalogue entry. Two
agents then proved the exclusion and the local models in parallel against that fixed statement,
following a plan written by the coordinating agent; the prover of the exclusion changed the plan,
and steps 1 to 3 above are its version. A separate agent audited the result: a build of a fresh
copy, the axioms, a kernel replay, a second comparison of the statement with the sources, and
further checks in Lean, among them a transcription of the paper's definitions and the exclusion
for general states. Another agent ported the package to Lean 4.37.1 and the module system, added
Challenge.lean and Solution.lean, and turned those two checks of the auditor into PaperSets.lean
and `no_state_realizes_box`. The coordinating agent then ran the clean-room check of the ported
package recorded in [output/replay.txt](output/replay.txt). The statement, the review, the proofs
and the audit used claude-opus-5-6; the port and this documentation used claude-opus-5-5. All of
this took place on 24 December 2026.

No human expert has reviewed the statement or the proofs. The Lean kernel checks the proofs.
Whether the Lean statement says what the question asks rests on the agents' reviews and on the
comparison given above, which a reader can check against Defs.lean.

## Palomar

The `lean/` directory follows the layout of the [Palomar](https://palomar-registry.org) registry:
Challenge.lean, Solution.lean, comparator.json and formalization.yaml, with the licence at the
repository root.

## License

[Apache License 2.0](LICENSE).
