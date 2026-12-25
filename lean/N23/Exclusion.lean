module

public import N23.Defs

/-!
# The witness

Every commuting-operator correlation satisfies `r + t² w - 2 t d ≥ 0` at `t = 1/13`; the equality
box violates it as soon as `N ≥ 14`. Here `r` is the average of `p(00|x,y)` over all pairs of
settings, `d` the average of `p(00|x,x)`, and `w` the average of `p(00|x,x) + p(11|x,x)`.

Credit. This inequality, the integer witness `169 S + N (W - 25 D)` at `t = 1/13` (with
`S = ∑_{x,y} p(00|x,y)`, `W = ∑_x p(11|x,x)` and `D = ∑_x p(00|x,x)`) and the threshold claim
`N ≤ 13` are due to Zach Sparks, "An exact quantum membership threshold for the fixed Gazi et al.
equality box" (research note, issue #141 of the Open Quantum Problems catalogue). The box is the
one of Gazi et al. (arXiv:2610.41448). The proof of the operator inequality given here differs
from the note's: it uses only one of its two harmonic-mean bounds, a different algebraic
certificate, and a limit argument instead of the joint spectral calculus.

The inequality holds for operators, in every C⋆-algebra (`witnessOp_nonneg`), so it holds for every
positive functional (`witness_nonneg_of_positive`). Vector states on `B(H)` give `C_qc`, density
matrices give `C_q`.

Proof of the operator inequality. Let `a` and `b` be the averages of the effects `P_x` and `Q_y` of
the outcome `0`, and let `c` be the average of the products `P_x Q_x`. Then `a` and `b` commute,
`0 ≤ c ≤ a ≤ 1` and `c ≤ b ≤ 1`, and the claim is `24 c ≤ 169 a b + 1 - a - b` (`operator_ineq`).

1. If `a + b` is invertible, then `c ≤ 2 a b (a + b)⁻¹`, the harmonic mean (`le_harmonicMean`).
2. The harmonic mean `q` satisfies `24 q ≤ 169 a b + 1 - a - b` (`harmonicMean_ineq`). Only the
   commuting elements `a`, `b`, `(a + b)⁻¹` occur, and the difference of the two sides is an
   explicit sum of products of nonnegative elements.
3. In general, apply this to `(1 - ε) a + ε`, `(1 - ε) b + ε`, `(1 - ε) c` and let `ε → 0`.
-/

open scoped InnerProductSpace ComplexOrder

@[expose] public noncomputable section

namespace N23

/-- The linear witness `169 ∑_{x,y} p(00|x,y) + N ∑_x p(11|x,x) - 25 N ∑_x p(00|x,x)`, which is
`169 N² (r + t² w - 2 t d)` at `t = 1/13`. -/
def witness (N : ℕ) (p : Table N) : ℝ :=
  169 * ∑ x, ∑ y, p 0 0 x y + N * ∑ x, p 1 1 x x - 25 * N * ∑ x, p 0 0 x x

/-- The value of the witness on the equality box, negative for `N ≥ 14`. -/
theorem witness_box (N : ℕ) : witness N (box N) = 13 * N * (13 - N) / 17 := by
  have h1 : ∀ x y : Fin N, box N 0 0 x y = if x = y then 1 / 17 else 0 := fun x y => by
    by_cases h : x = y <;> simp [box, h]
  have h2 : ∀ x : Fin N, box N 1 1 x x = 12 / 17 := fun x => by
    simp only [box, ite_true, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  simp only [witness, h1, h2, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem continuous_witness (N : ℕ) : Continuous (witness N) := by
  unfold witness
  fun_prop

/-! ### Commuting elements of a ring -/

open scoped IsMulCommutative in
/-- Commuting elements `a`, `b`, `i` of a ring come from a commutative ring, by an injective
homomorphism. So polynomial identities between them can be proved with `ring`. -/
theorem exists_commRing.{v} {A : Type v} [Ring A] {a b i : A} (hab : Commute a b)
    (hai : Commute a i) (hbi : Commute b i) :
    ∃ (R : Type v) (_ : CommRing R) (φ : R →+* A) (a' b' i' : R),
      φ a' = a ∧ φ b' = b ∧ φ i' = i ∧ Function.Injective φ := by
  have hcomm : ∀ x ∈ ({a, b, i} : Set A), ∀ y ∈ ({a, b, i} : Set A), x * y = y * x := by
    rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl)
    exacts [rfl, hab.eq, hai.eq, hab.eq.symm, rfl, hbi.eq, hai.eq.symm, hbi.eq.symm, rfl]
  have := Algebra.isMulCommutative_adjoin ℤ fun x hx y hy _ => hcomm x hx y hy
  have hs : ({a, b, i} : Set A) ⊆ Algebra.adjoin ℤ {a, b, i} := Algebra.subset_adjoin
  exact ⟨Algebra.adjoin ℤ ({a, b, i} : Set A), inferInstance,
    (Algebra.adjoin ℤ ({a, b, i} : Set A)).val.toRingHom, ⟨a, hs (by simp)⟩, ⟨b, hs (by simp)⟩,
    ⟨i, hs (by simp)⟩, rfl, rfl, rfl, Subtype.val_injective⟩

/-! ### The operator inequality -/

section CStar

variable {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]

/-- **Harmonic mean bound.** Let `a` and `b` commute, with `i = (a + b)⁻¹`. If `0 ≤ c ≤ a` and
`c ≤ b`, then `c ≤ 2 a b i`. The element `c` need not commute with `a` and `b`. With `u = a i` and
`v = b i` we have `u + v = 1`, and
`2 (u b u + v a v) - c = 2 u (b - c) u + 2 v (a - c) v + (u - v) c (u - v) ≥ 0`. -/
theorem le_harmonicMean {a b c i : 𝒜} (hc : 0 ≤ c) (hca : c ≤ a) (hcb : c ≤ b) (hi : 0 ≤ i)
    (hab : Commute a b) (hai : Commute a i) (hbi : Commute b i) (h : (a + b) * i = 1) :
    c ≤ 2 • (a * b * i) := by
  have hu : IsSelfAdjoint (a * i) := (Commute.mul_nonneg (hc.trans hca) hi hai).isSelfAdjoint
  have hv : IsSelfAdjoint (b * i) := (Commute.mul_nonneg (hc.trans hcb) hi hbi).isSelfAdjoint
  have e1 : a * i * b * (a * i) + b * i * a * (b * i) = a * b * i := by
    obtain ⟨R, _, φ, a, b, i, rfl, rfl, rfl, hφ⟩ := exists_commRing hab hai hbi
    have h' : (a + b) * i = 1 := hφ (by simpa using h)
    simp only [← map_mul, ← map_add]
    congr 1
    linear_combination (a * b * i) * h'
  have e2 : a * i + b * i = 1 := by rw [← add_mul, h]
  have h1 := hu.conjugate_nonneg (sub_nonneg.2 hcb)
  have h2 := hv.conjugate_nonneg (sub_nonneg.2 hca)
  have h3 := (hu.sub hv).conjugate_nonneg hc
  rw [← e1, ← sub_nonneg]
  generalize a * i = u at *
  generalize b * i = v at *
  have e3 : 2 • (u * b * u + v * a * v) - c
      = 2 • (u * (b - c) * u) + 2 • (v * (a - c) * v) + (u - v) * c * (u - v) := by
    have e4 : c = (u + v) * c * (u + v) := by rw [e2, one_mul, mul_one]
    nth_rewrite 1 [e4]
    noncomm_ring
  rw [e3]
  exact add_nonneg (add_nonneg (nsmul_nonneg h1 2) (nsmul_nonneg h2 2)) h3

/-- **The inequality for commuting elements.** Let `0 ≤ a, b ≤ 1` commute, with `i = (a + b)⁻¹`.
Then the harmonic mean `q = 2 h`, `h = a b i`, satisfies `24 q ≤ 169 a b + 1 - a - b`, because
`169 a b + 1 - a - b - 48 h = h (117 + 676 h) (a - b)² i
  + (1 - 26 h)² ((1 - a) (1 - b) + h ((1 - a) + (1 - b) + 2))`. -/
theorem harmonicMean_ineq {a b i : 𝒜} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha1 : a ≤ 1) (hb1 : b ≤ 1)
    (hi : 0 ≤ i) (hab : Commute a b) (hai : Commute a i) (hbi : Commute b i)
    (h : (a + b) * i = 1) : 48 • (a * b * i) ≤ 169 • (a * b) + (1 - a - b) := by
  obtain ⟨R, _, φ, a, b, i, rfl, rfl, rfl, hφ⟩ := exists_commRing hab hai hbi
  replace h : (a + b) * i = 1 := hφ (by simpa using h)
  have mul : ∀ {x y : R}, 0 ≤ φ x → 0 ≤ φ y → 0 ≤ φ (x * y) := fun hx hy => by
    rw [map_mul]
    exact Commute.mul_nonneg hx hy ((Commute.all _ _).map φ)
  have add : ∀ {x y : R}, 0 ≤ φ x → 0 ≤ φ y → 0 ≤ φ (x + y) := fun hx hy => by
    rw [map_add]
    exact add_nonneg hx hy
  have nat : ∀ n : ℕ, 0 ≤ φ n := fun n => by
    rw [map_natCast]
    exact Nat.cast_nonneg' n
  have sq : ∀ {x y : R}, 0 ≤ φ x → 0 ≤ φ y → 0 ≤ φ ((x - y) * (x - y)) := fun hx hy => by
    rw [map_mul, map_sub]
    exact (hx.isSelfAdjoint.sub hy.isSelfAdjoint).mul_self_nonneg
  have ha' : 0 ≤ φ (1 - a) := by rwa [map_sub, map_one, sub_nonneg]
  have hb' : 0 ≤ φ (1 - b) := by rwa [map_sub, map_one, sub_nonneg]
  have hh : 0 ≤ φ (a * b * i) := mul (mul ha hb) hi
  have e : 169 • (a * b) + (1 - a - b) - 48 • (a * b * i)
      = a * b * i * ((117 : ℕ) + (676 : ℕ) * (a * b * i)) * ((a - b) * (a - b) * i)
        + ((1 : ℕ) - (26 : ℕ) * (a * b * i)) * ((1 : ℕ) - (26 : ℕ) * (a * b * i))
          * ((1 - a) * (1 - b) + a * b * i * ((1 - a) + (1 - b) + (2 : ℕ))) := by
    simp only [nsmul_eq_mul]
    push_cast
    linear_combination (a * b * (676 * a ^ 2 * b ^ 2 * i ^ 2 - 676 * a ^ 2 * b * i ^ 2
      - 676 * a * b ^ 2 * i ^ 2 - 52 * a * b * i - 117 * a * i - 117 * b * i - 168)) * h
  have key : 0 ≤ φ (169 • (a * b) + (1 - a - b) - 48 • (a * b * i)) := by
    rw [e]
    exact add (mul (mul hh (add (nat _) (mul (nat _) hh))) (mul (sq ha hb) hi))
      (mul (sq (nat _) (mul (nat _) hh)) (add (mul ha' hb') (mul hh (add (add ha' hb') (nat _)))))
  rw [← sub_nonneg]
  simpa only [map_sub, map_add, map_nsmul, map_mul, map_one] using key

/-- The operator inequality when `a + b` is invertible: combine the two bounds above. -/
theorem operator_ineq_of_isUnit {a b c : 𝒜} (hc : 0 ≤ c) (hca : c ≤ a) (hcb : c ≤ b) (ha1 : a ≤ 1)
    (hb1 : b ≤ 1) (hab : Commute a b) (hs : IsUnit (a + b)) :
    24 • c ≤ 169 • (a * b) + (1 - a - b) := by
  have ha := hc.trans hca
  have hb := hc.trans hcb
  obtain ⟨s, hs⟩ := hs
  have hi : (0 : 𝒜) ≤ ↑s⁻¹ := CFC.inv_nonneg_of_nonneg s (by rw [hs]; exact add_nonneg ha hb)
  have hai : Commute a ↑s⁻¹ :=
    Commute.units_inv_right (by rw [hs]; exact (Commute.refl a).add_right hab)
  have hbi : Commute b ↑s⁻¹ :=
    Commute.units_inv_right (by rw [hs]; exact hab.symm.add_right (Commute.refl b))
  have h : (a + b) * ↑s⁻¹ = 1 := by rw [← hs, Units.mul_inv]
  calc 24 • c ≤ 24 • 2 • (a * b * ↑s⁻¹) :=
        nsmul_le_nsmul_right (le_harmonicMean hc hca hcb hi hab hai hbi h) 24
    _ = 48 • (a * b * ↑s⁻¹) := smul_smul 24 2 _
    _ ≤ _ := harmonicMean_ineq ha hb ha1 hb1 hi hab hai hbi h

/-- **The operator inequality.** If `a` and `b` commute, `0 ≤ c ≤ a ≤ 1` and `c ≤ b ≤ 1`, then
`24 c ≤ 169 a b + 1 - a - b`. Mixing `a` and `b` with the identity makes `a + b` invertible and
keeps the hypotheses; then the weight of the identity goes to zero. -/
theorem operator_ineq {a b c : 𝒜} (hc : 0 ≤ c) (hca : c ≤ a) (hcb : c ≤ b) (ha1 : a ≤ 1)
    (hb1 : b ≤ 1) (hab : Commute a b) : 24 • c ≤ 169 • (a * b) + (1 - a - b) := by
  let M : 𝒜 → ℝ → 𝒜 := fun x ε => (1 - ε) • x + ε • 1
  have hM : ∀ x, Continuous (M x) := fun x => by fun_prop
  have key : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      24 • ((1 - ε) • c) ≤ 169 • (M a ε * M b ε) + (1 - M a ε - M b ε) := by
    rintro ε ⟨h0, h1⟩
    have h1' : 0 ≤ 1 - ε := sub_nonneg.2 h1.le
    have hε : 0 ≤ ε • (1 : 𝒜) := smul_nonneg h0.le zero_le_one
    have hle : ∀ {x}, c ≤ x → (1 - ε) • c ≤ M x ε := fun hx =>
      (smul_le_smul_of_nonneg_left hx h1').trans (le_add_of_nonneg_right hε)
    have hle1 : ∀ {x}, x ≤ 1 → M x ε ≤ 1 := fun {x} hx =>
      calc M x ε ≤ (1 - ε) • 1 + ε • 1 :=
            add_le_add_left (smul_le_smul_of_nonneg_left hx h1') _
        _ = 1 := by rw [← add_smul, sub_add_cancel, one_smul]
    have hc' : 0 ≤ (1 - ε) • c := smul_nonneg h1' hc
    refine operator_ineq_of_isUnit hc' (hle hca) (hle hcb) (hle1 ha1) (hle1 hb1) ?_ ?_
    · exact (((hab.smul_left _).smul_right _).add_right
        ((Commute.one_right _).smul_right _)).add_left ((Commute.one_left _).smul_left _)
    · refine CStarAlgebra.isUnit_of_le (ε • 1) ?_ (.smul h0 isStrictlyPositive_one)
      have h2 : ε • (1 : 𝒜) ≤ M a ε := le_add_of_nonneg_left (smul_nonneg h1' (hc.trans hca))
      exact h2.trans (le_add_of_nonneg_right (hc'.trans (hle hcb)))
  have hcl : IsClosed {ε : ℝ |
      24 • ((1 - ε) • c) ≤ 169 • (M a ε * M b ε) + (1 - M a ε - M b ε)} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have h0 : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  have h1 : 24 • ((1 - (0 : ℝ)) • c) ≤ 169 • (M a 0 * M b 0) + (1 - M a 0 - M b 0) :=
    hcl.closure_subset_iff.2 key h0
  simpa only [M, sub_zero, one_smul, zero_smul, add_zero] using h1

/-! ### Families of commuting effects -/

/-- The witness evaluated on the effects themselves: `p(ab|x,y)` is replaced by `E x a * F y b`. -/
def witnessOp {N : ℕ} (E F : Fin N → Fin 2 → 𝒜) : 𝒜 :=
  169 • ∑ x, ∑ y, E x 0 * F y 0 + N • ∑ x, E x 1 * F x 1 - (25 * N) • ∑ x, E x 0 * F x 0

/-- **The witness is a nonnegative operator** for two-outcome measurements `E x` and `F y` in a
C⋆-algebra such that every effect `E x a` commutes with every effect `F y b`. -/
theorem witnessOp_nonneg {N : ℕ} {E F : Fin N → Fin 2 → 𝒜} (hE : ∀ x a, 0 ≤ E x a)
    (hE1 : ∀ x, ∑ a, E x a = 1) (hF : ∀ y b, 0 ≤ F y b) (hF1 : ∀ y, ∑ b, F y b = 1)
    (hEF : ∀ x y a b, Commute (E x a) (F y b)) : 0 ≤ witnessOp E F := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [witnessOp]
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hr : 0 ≤ (N : ℝ)⁻¹ := by positivity
  simp only [Fin.sum_univ_two] at hE1 hF1
  have hE' : ∀ x, E x 1 = 1 - E x 0 := fun x => by rw [← hE1 x, add_sub_cancel_left]
  have hF' : ∀ y, F y 1 = 1 - F y 0 := fun y => by rw [← hF1 y, add_sub_cancel_left]
  have hN1 : (N : ℝ) • (1 : 𝒜) = ∑ _x : Fin N, (1 : 𝒜) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  have avg : ∀ G : Fin N → 𝒜, (∀ x, G x ≤ 1) → (N : ℝ)⁻¹ • ∑ x, G x ≤ 1 := fun G hG =>
    calc (N : ℝ)⁻¹ • ∑ x, G x ≤ (N : ℝ)⁻¹ • ∑ _x : Fin N, (1 : 𝒜) :=
          smul_le_smul_of_nonneg_left (Finset.sum_le_sum fun x _ => hG x) hr
      _ = 1 := by rw [← hN1, smul_smul, inv_mul_cancel₀ hN', one_smul]
  -- the averages `a`, `b`, `c` satisfy the hypotheses of `operator_ineq`
  have key := operator_ineq (a := (N : ℝ)⁻¹ • ∑ x, E x 0) (b := (N : ℝ)⁻¹ • ∑ y, F y 0)
    (c := (N : ℝ)⁻¹ • ∑ x, E x 0 * F x 0)
    (smul_nonneg hr (Finset.sum_nonneg fun x _ =>
      Commute.mul_nonneg (hE x 0) (hF x 0) (hEF x x 0 0)))
    (smul_le_smul_of_nonneg_left (Finset.sum_le_sum fun x _ => by
      have := Commute.mul_nonneg (hE x 0) (hF x 1) (hEF x x 0 1)
      rwa [hF', mul_sub, mul_one, sub_nonneg] at this) hr)
    (smul_le_smul_of_nonneg_left (Finset.sum_le_sum fun x _ => by
      have := Commute.mul_nonneg (hE x 1) (hF x 0) (hEF x x 1 0)
      rwa [hE', sub_mul, one_mul, sub_nonneg] at this) hr)
    (avg _ fun x => by have := hE x 1; rwa [hE', sub_nonneg] at this)
    (avg _ fun y => by have := hF y 1; rwa [hF', sub_nonneg] at this)
    (((Commute.sum_left _ _ _ fun x _ => Commute.sum_right _ _ _ fun y _ =>
      hEF x y 0 0).smul_left _).smul_right _)
  -- and the witness is `N²` times the difference of the two sides
  have e : witnessOp E F = ((N : ℝ) * N) • (169 • (((N : ℝ)⁻¹ • ∑ x, E x 0) *
      ((N : ℝ)⁻¹ • ∑ y, F y 0)) + (1 - (N : ℝ)⁻¹ • ∑ x, E x 0 - (N : ℝ)⁻¹ • ∑ y, F y 0)
      - 24 • ((N : ℝ)⁻¹ • ∑ x, E x 0 * F x 0)) := by
    have h1 : ∑ x, E x 1 * F x 1 = (N : ℝ) • (1 : 𝒜) - ∑ x, E x 0 - ∑ x, F x 0
        + ∑ x, E x 0 * F x 0 := by
      rw [hN1, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hE', hF']
      noncomm_ring
    rw [witnessOp, h1, ← Finset.sum_mul_sum, smul_mul_smul_comm]
    match_scalars <;> field_simp
    ring
  rw [e]
  exact smul_nonneg (by positivity) (sub_nonneg.2 key)

/-- The witness is nonnegative on the table `p(ab|x,y) = φ (E x a * F y b)` of every positive
functional `φ` on a C⋆-algebra, in particular of every state, normal or not, on `B(H)`. -/
theorem witness_nonneg_of_positive {N : ℕ} {p : Table N} (φ : 𝒜 →ₚ[ℂ] ℂ)
    {E F : Fin N → Fin 2 → 𝒜} (hE : ∀ x a, 0 ≤ E x a) (hE1 : ∀ x, ∑ a, E x a = 1)
    (hF : ∀ y b, 0 ≤ F y b) (hF1 : ∀ y, ∑ b, F y b = 1)
    (hEF : ∀ x y a b, Commute (E x a) (F y b))
    (hp : ∀ a b x y, (p a b x y : ℂ) = φ (E x a * F y b)) : 0 ≤ witness N p := by
  have h : φ (witnessOp E F) = (witness N p : ℂ) := by
    simp only [witnessOp, witness, map_sub, map_add, map_nsmul, map_sum, ← hp]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  have h0 := map_nonneg φ (witnessOp_nonneg hE hE1 hF hF1 hEF)
  rw [h] at h0
  exact_mod_cast h0

end CStar

/-! ### The commuting-operator and the finite-dimensional sets -/

/-- The operator inequality in `B(H)`, for the strategies in the definition of `Cqc`. -/
theorem witnessOp_isPositive {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N : ℕ} {E F : Fin N → Fin 2 → H →L[ℂ] H} (hE : ∀ x, IsPOVM (E x))
    (hF : ∀ y, IsPOVM (F y)) (hEF : ∀ x y a b, Commute (E x a) (F y b)) :
    (witnessOp E F).IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive.1 <| witnessOp_nonneg
    (fun x a => ContinuousLinearMap.nonneg_iff_isPositive.2 ((hE x).isPositive a))
    (fun x => (hE x).sum_eq_one)
    (fun y b => ContinuousLinearMap.nonneg_iff_isPositive.2 ((hF y).isPositive b))
    (fun y => (hF y).sum_eq_one) hEF

/-- The witness is nonnegative on `C_qc`: the functional is `T ↦ ⟪ψ, T ψ⟫` on `B(H)`. -/
theorem witness_nonneg_of_mem_Cqc.{u} {N : ℕ} {p : Table N} (hp : p ∈ Cqc.{u} N) :
    0 ≤ witness N p := by
  obtain ⟨H, _, _, _, E, F, ψ, hE, hF, hEF, -, h⟩ := hp
  let φ : (H →L[ℂ] H) →ₚ[ℂ] ℂ := .mk₀
    ((innerSL ℂ ψ).toLinearMap ∘ₗ (ContinuousLinearMap.apply ℂ H ψ).toLinearMap)
    fun T hT => (ContinuousLinearMap.nonneg_iff_isPositive.1 hT).inner_nonneg_right ψ
  exact witness_nonneg_of_positive φ
    (fun x a => ContinuousLinearMap.nonneg_iff_isPositive.2 ((hE x).isPositive a))
    (fun x => (hE x).sum_eq_one)
    (fun y b => ContinuousLinearMap.nonneg_iff_isPositive.2 ((hF y).isPositive b))
    (fun y => (hF y).sum_eq_one) hEF h

open scoped MatrixOrder Matrix.Norms.L2Operator Kronecker in
/-- The witness is nonnegative on `C_q`: the functional is `T ↦ Tr (T ρ)` on matrices, and the
commuting effects are `E x a ⊗ 1` and `1 ⊗ F y b`. -/
theorem witness_nonneg_of_mem_Cq {N : ℕ} {p : Table N} (hp : p ∈ Cq N) : 0 ≤ witness N p := by
  obtain ⟨d, e, E, F, ρ, hE, hF, hρ, -, h⟩ := hp
  let φ : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ →ₚ[ℂ] ℂ := .mk₀
    (Matrix.traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulRight ℂ ρ) fun T hT => by
      obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hT
      change 0 ≤ (star R * R * ρ).trace
      rw [mul_assoc, Matrix.trace_mul_comm]
      exact (hρ.mul_mul_conjTranspose_same R).trace_nonneg
  refine witness_nonneg_of_positive φ (E := fun x a => E x a ⊗ₖ 1) (F := fun y b => 1 ⊗ₖ F y b)
    (fun x a => ?_) (fun x => ?_) (fun y b => ?_) (fun y => ?_) (fun x y a b => ?_)
    (fun a b x y => ?_)
  · exact (((hE x).posSemidef a).kronecker .one).nonneg
  · have := (hE x).sum_eq_one
    rw [Fin.sum_univ_two] at this ⊢
    rw [← Matrix.add_kronecker, this, Matrix.one_kronecker_one]
  · exact (Matrix.PosSemidef.one.kronecker ((hF y).posSemidef b)).nonneg
  · have := (hF y).sum_eq_one
    rw [Fin.sum_univ_two] at this ⊢
    rw [← Matrix.kronecker_add, this, Matrix.one_kronecker_one]
  · rw [commute_iff_eq, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one,
      one_mul, mul_one]
  · rw [h]
    change _ = (E x a ⊗ₖ 1 * 1 ⊗ₖ F y b * ρ).trace
    rw [← Matrix.mul_kronecker_mul, one_mul, mul_one]

end N23
