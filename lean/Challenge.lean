module

public import Mathlib

/-!
# Challenge: quantum membership of the Gazi et al. equality box (OQM N23)

For `N` settings per party and two outcomes, the equality box `p_N` of Gazi et al.
(arXiv:2610.41448) gives the outcome pairs `00, 01, 10, 11` on the settings `x`, `y` the
probabilities `(δ, 3 - δ, 3 - δ, 11 + δ) / 17`, where `δ = 1` if `x = y` and `δ = 0` otherwise.
Gazi et al. show that it is local exactly for `N ≤ 13` and outside the commuting-operator set for
`N ≥ 18`, and leave open whether it is quantum for `14 ≤ N ≤ 17`. The two theorems below settle
this:

* `N23.threshold`: for every `N`, the box lies in the local set, in the finite-dimensional set
  `Cq`, in the spatial set `Cqs`, in the approximate set `Cqa` or in the commuting-operator set
  `Cqc` (each one separately) if and only if `N ≤ 13`. This is the claim of Zach Sparks, "An exact
  quantum membership threshold for the fixed Gazi et al. equality box" (research note, issue #141
  of the Open Quantum Problems catalogue).
* `N23.outsideQuantum`: for `14 ≤ N ≤ 17` the box lies in none of `Cq`, `Cqs`, `Cqa` and `Cqc`,
  the question of the catalogue entry N23.

The definitions are copied without change from `N23/Defs.lean`. Each `sorry` below marks a
statement to be proved; it is not a proof. `Solution.lean` provides both theorems, proved in
`N23/Main.lean`, and Comparator checks that their statements and the definitions they use are the
same as here.
-/

open scoped InnerProductSpace TensorProduct ComplexOrder Kronecker
open UniformSpace

@[expose] public noncomputable section

namespace N23

/-- Tables of conditional probabilities: `p a b x y` is the probability of the outcomes `a`, `b` on
the settings `x`, `y`. -/
abbrev Table (N : ℕ) : Type := Fin 2 → Fin 2 → Fin N → Fin N → ℝ

/-- The equality box `p_N(00, 01, 10, 11 | x, y) = (δ, 3 - δ, 3 - δ, 11 + δ) / 17` with
`δ = δ_{xy}`. -/
def box (N : ℕ) : Table N := fun a b x y =>
  let δ : ℝ := if x = y then 1 else 0
  !![δ, 3 - δ; 3 - δ, 11 + δ] a b / 17

/-- Local tables: finite shared randomness `i`, drawn with probability `w i`, and answers `f i x`
and `g i y`. -/
def Local (N : ℕ) : Set (Table N) :=
  {p | ∃ (k : ℕ) (w : Fin k → ℝ) (f g : Fin k → Fin N → Fin 2),
    (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
    ∀ a b x y, p a b x y = ∑ i, if f i x = a ∧ g i y = b then w i else 0}

/-- A two-outcome measurement (POVM) given by matrices. -/
structure IsMatrixPOVM {n : Type*} [Fintype n] [DecidableEq n] (E : Fin 2 → Matrix n n ℂ) : Prop where
  posSemidef : ∀ a, (E a).PosSemidef
  sum_eq_one : ∑ a, E a = 1

/-- `C_q`: finite-dimensional tensor-product strategies, with any density operator and any POVMs. -/
def Cq (N : ℕ) : Set (Table N) :=
  {p | ∃ (d e : ℕ) (E : Fin N → Fin 2 → Matrix (Fin d) (Fin d) ℂ)
      (F : Fin N → Fin 2 → Matrix (Fin e) (Fin e) ℂ)
      (ρ : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ),
    (∀ x, IsMatrixPOVM (E x)) ∧ (∀ y, IsMatrixPOVM (F y)) ∧ ρ.PosSemidef ∧ ρ.trace = 1 ∧
    ∀ a b x y, (p a b x y : ℂ) = ((E x a ⊗ₖ F y b) * ρ).trace}

/-- A two-outcome measurement (POVM) on a Hilbert space. -/
structure IsPOVM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (E : Fin 2 → H →L[ℂ] H) :
    Prop where
  isPositive : ∀ a, (E a).IsPositive
  sum_eq_one : ∑ a, E a = 1

/-- `S ⊗ T` on the Hilbert space tensor product, the completion of the algebraic tensor product
`H ⊗ K`: the continuous extension of `v ⊗ w ↦ S v ⊗ T w`. -/
def tensorOp {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (S : H →L[ℂ] H) (T : K →L[ℂ] K) :
    Completion (H ⊗[ℂ] K) →L[ℂ] Completion (H ⊗[ℂ] K) :=
  (Completion.toComplL ∘L TensorProduct.mapL S T).extend Completion.toComplL

/-- `C_qs`: spatial strategies, on a tensor product of two Hilbert spaces of any dimension. -/
def Cqs.{u} (N : ℕ) : Set (Table N) :=
  {p | ∃ (H K : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (E : Fin N → Fin 2 → H →L[ℂ] H) (F : Fin N → Fin 2 → K →L[ℂ] K) (ψ : Completion (H ⊗[ℂ] K)),
    (∀ x, IsPOVM (E x)) ∧ (∀ y, IsPOVM (F y)) ∧ ‖ψ‖ = 1 ∧
    ∀ a b x y, (p a b x y : ℂ) = ⟪ψ, tensorOp (E x a) (F y b) ψ⟫_ℂ}

/-- `C_qa`: the closure of `C_q`, approximate finite-dimensional strategies. -/
def Cqa (N : ℕ) : Set (Table N) := closure (Cq N)

/-- `C_qc`: commuting-operator strategies, on one Hilbert space of any dimension, where every effect
of Alice commutes with every effect of Bob. -/
def Cqc.{u} (N : ℕ) : Set (Table N) :=
  {p | ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (E F : Fin N → Fin 2 → H →L[ℂ] H) (ψ : H),
    (∀ x, IsPOVM (E x)) ∧ (∀ y, IsPOVM (F y)) ∧ (∀ x y a b, Commute (E x a) (F y b)) ∧ ‖ψ‖ = 1 ∧
    ∀ a b x y, (p a b x y : ℂ) = ⟪ψ, (E x a * F y b) ψ⟫_ℂ}

/-- **OQM N23, the question.** For `14 ≤ N ≤ 17` the box `p_N` lies in none of the
finite-dimensional, spatial, approximate and commuting-operator quantum sets. -/
def OutsideQuantum.{u} : Prop :=
  ∀ N : ℕ, 14 ≤ N → N ≤ 17 →
    box N ∉ Cq N ∧ box N ∉ Cqs.{u} N ∧ box N ∉ Cqa N ∧ box N ∉ Cqc.{u} N

/-- **The threshold.** For every `N`, membership of `p_N` in each of the local and quantum sets is
equivalent to `N ≤ 13`. -/
def Threshold.{u} : Prop :=
  ∀ N : ℕ, (box N ∈ Local N ↔ N ≤ 13) ∧ (box N ∈ Cq N ↔ N ≤ 13) ∧ (box N ∈ Cqs.{u} N ↔ N ≤ 13) ∧
    (box N ∈ Cqa N ↔ N ≤ 13) ∧ (box N ∈ Cqc.{u} N ↔ N ≤ 13)

/-- **The threshold.** The box `p_N` is local, finite-dimensional quantum, spatial quantum,
approximately quantum or commuting-operator quantum if and only if `N ≤ 13`. The `sorry` marks the
statement to be proved; the proof is in `N23/Main.lean`. -/
theorem threshold.{u} : Threshold.{u} := by
  sorry

/-- **OQM N23.** For `14 ≤ N ≤ 17` the box `p_N` lies in none of the finite-dimensional, spatial,
approximate and commuting-operator quantum sets. The `sorry` marks the statement to be proved; the
proof is in `N23/Main.lean`. -/
theorem outsideQuantum.{u} : OutsideQuantum.{u} := by
  sorry

end N23
