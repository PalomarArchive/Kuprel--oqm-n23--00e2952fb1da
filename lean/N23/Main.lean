module

public import N23.Exclusion
public import N23.Models

/-!
# OQM N23: the equality box is quantum exactly when it is local, `N ≤ 13`

* For `N ≤ 13` the box has a local model (`box_mem_Local`), and local tables lie in every quantum
  set.
* The witness is nonnegative on every quantum set, and its value on the box is
  `13 N (13 - N) / 17`, which is negative for `N ≥ 14`.

`threshold` says this for every `N` and for the local, finite-dimensional, spatial, approximate and
commuting-operator sets. `outsideQuantum` is the case `14 ≤ N ≤ 17`, the question of Gazi et al.
(arXiv:2610.41448). `no_state_realizes_box` adds general states: for `N ≥ 14` no state, normal or
not, on any unital C⋆-algebra gives the box with commuting two-outcome measurements.

Credit. The box and the question are due to Gazi et al. The answer proved here, that the box is
quantum exactly when `N ≤ 13`, was claimed by Zach Sparks, "An exact quantum membership threshold
for the fixed Gazi et al. equality box" (research note, issue #141 of the Open Quantum Problems
catalogue). His note is also the source of the integer witness `169 S + N (W - 25 D)` at
`t = 1/13` (see `N23.Exclusion`) and of the 17-label local model with the sets `{x, 13, 14}` and
`{y, 15, 16}` (see `N23.Models`).
-/

@[expose] public noncomputable section

namespace N23

/-- The witness is nonnegative on `C_qa`, the closure of `C_q`, because it is continuous. -/
theorem witness_nonneg_of_mem_Cqa {N : ℕ} {p : Table N} (hp : p ∈ Cqa N) : 0 ≤ witness N p :=
  closure_minimal (t := {q | 0 ≤ witness N q}) (fun _ h => witness_nonneg_of_mem_Cq h)
    (isClosed_le continuous_const (continuous_witness N)) hp

/-- If the witness is nonnegative on the equality box, then `N ≤ 13`. -/
theorem le_of_witness_box_nonneg {N : ℕ} (h : 0 ≤ witness N (box N)) : N ≤ 13 := by
  by_contra hN
  have hN' : (14 : ℝ) ≤ N := by exact_mod_cast Nat.lt_of_not_le hN
  rw [witness_box] at h
  nlinarith

/-- **The threshold.** The box `p_N` is local, finite-dimensional quantum, spatial quantum,
approximately quantum or commuting-operator quantum if and only if `N ≤ 13`. -/
theorem threshold.{u} : Threshold.{u} := fun N =>
  ⟨⟨fun h => le_of_witness_box_nonneg (witness_nonneg_of_mem_Cq (Local_subset_Cq N h)),
      box_mem_Local⟩,
    ⟨fun h => le_of_witness_box_nonneg (witness_nonneg_of_mem_Cq h),
      fun hN => Local_subset_Cq N (box_mem_Local hN)⟩,
    ⟨fun h => le_of_witness_box_nonneg (witness_nonneg_of_mem_Cqc.{u} (Cqs_subset_Cqc.{u} N h)),
      fun hN => Local_subset_Cqs.{u} N (box_mem_Local hN)⟩,
    ⟨fun h => le_of_witness_box_nonneg (witness_nonneg_of_mem_Cqa h),
      fun hN => subset_closure (Local_subset_Cq N (box_mem_Local hN))⟩,
    ⟨fun h => le_of_witness_box_nonneg (witness_nonneg_of_mem_Cqc.{u} h),
      fun hN => Cqs_subset_Cqc.{u} N (Local_subset_Cqs.{u} N (box_mem_Local hN))⟩⟩

/-- **OQM N23.** For `14 ≤ N ≤ 17` the box `p_N` lies in none of the quantum sets. -/
theorem outsideQuantum.{u} : OutsideQuantum.{u} := fun N h14 _ => by
  obtain ⟨-, hq, hqs, hqa, hqc⟩ := threshold.{u} N
  have hN : ¬N ≤ 13 := Nat.not_le.2 h14
  exact ⟨mt hq.1 hN, mt hqs.1 hN, mt hqa.1 hN, mt hqc.1 hN⟩

open scoped ComplexOrder in
/-- **General states.** For `N ≥ 14` the box `p_N` is not the table of any state, normal or not, on
any unital C⋆-algebra `𝒜` with two-outcome measurements `E x` and `F y` in `𝒜` such that every
effect `E x a` commutes with every effect `F y b`: no positive functional `φ` on `𝒜` satisfies
`p_N(ab|x,y) = φ (E x a * F y b)` for all `a`, `b`, `x`, `y`. A state is a positive functional
with `φ 1 = 1`; that condition is not assumed here, because these equations force it. For
`𝒜 = B(H)` this covers density operators, vector states and states that are not normal. -/
theorem no_state_realizes_box {N : ℕ} (hN : 14 ≤ N) {𝒜 : Type*} [CStarAlgebra 𝒜]
    [PartialOrder 𝒜] [StarOrderedRing 𝒜] (φ : 𝒜 →ₚ[ℂ] ℂ) {E F : Fin N → Fin 2 → 𝒜}
    (hE : ∀ x a, 0 ≤ E x a) (hE1 : ∀ x, ∑ a, E x a = 1) (hF : ∀ y b, 0 ≤ F y b)
    (hF1 : ∀ y, ∑ b, F y b = 1) (hEF : ∀ x y a b, Commute (E x a) (F y b)) :
    ¬ ∀ a b x y, (box N a b x y : ℂ) = φ (E x a * F y b) := fun h => by
  have := le_of_witness_box_nonneg (witness_nonneg_of_positive φ hE hE1 hF hF1 hEF h)
  omega

end N23
