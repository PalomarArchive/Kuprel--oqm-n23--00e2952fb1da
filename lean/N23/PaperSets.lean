module

public import N23.Main

/-!
# The threshold for the sets as Gazi et al. define them

Section 2 of Gazi et al. (arXiv:2610.41448) defines the quantum sets with projective measurements
and unit vectors, and local models with random responses. `N23.Defs` allows any two-outcome POVMs
(and any density operator for `C_q`), and local models with deterministic answers. This file
transcribes the paper's definitions and proves the threshold for them too (`paper_threshold`): the
box of the paper's table (`paperBox`, equal to `box`) lies in the paper's local set, in its `C_q`,
`C_qs` and `C_qc`, and in the closure of its `C_q`, if and only if `N ≤ 13`.

* `PaperLocal`: shared randomness with finitely many values and random responses.
* `PaperCq`: projective measurements on `ℂ^d` and `ℂ^e` and a unit vector, in coordinates.
* `PaperCqs`: projective measurements on Hilbert spaces `H`, `K` and a unit vector of a Hilbert
  tensor product `T` of `H` and `K`, given by its universal property: a bilinear map `τ` with
  `⟪τ v w, τ v' w'⟫ = ⟪v, v'⟫ ⟪w, w'⟫` whose values span a dense subspace, and operators with
  `(A ⊗ B) (τ v w) = τ (A v) (B w)`.
* `PaperCqc`: projective measurements on one Hilbert space, every projection of Alice commuting
  with every projection of Bob, and a unit vector.

Each of the paper's quantum sets lies in the corresponding set of `N23.Defs`, and its local set
lies in `Cq`, so the exclusion for `N ≥ 14` carries over. For `N ≤ 13` the 17-label model of
`N23.Models`, made of diagonal projections, lies in each of the paper's sets. The transcription
was written as an independent check during the audit of this package.
-/

open scoped InnerProductSpace TensorProduct ComplexOrder Kronecker
open UniformSpace

@[expose] public noncomputable section

namespace N23

/-- Every element of `Fin 2` is `0` or `1`. -/
theorem fin_two_cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

/-! ### The box, from the table in the paper -/

/-- The box as tabulated by Gazi et al.: `(1, 2, 2, 12) / 17` for equal settings and
`(0, 3, 3, 11) / 17` for different ones. -/
def paperBox (N : ℕ) : Table N := fun a b x y =>
  if x = y then ![![1/17, 2/17], ![2/17, 12/17]] a b else ![![0, 3/17], ![3/17, 11/17]] a b

/-- The box of `N23.Defs` is the box of the paper's table. -/
theorem box_eq_paperBox (N : ℕ) : box N = paperBox N := by
  funext a b x y
  fin_cases a <;> fin_cases b <;> by_cases h : x = y <;> simp [box, paperBox, h] <;> norm_num

/-- The box is a table of probabilities, with both marginals of the outcome `0` equal to `3/17`. -/
theorem box_probability (N : ℕ) (x y : Fin N) : (∀ a b, 0 ≤ box N a b x y) ∧
    ∑ a, ∑ b, box N a b x y = 1 ∧ ∑ b, box N 0 b x y = 3 / 17 ∧ ∑ a, box N a 0 x y = 3 / 17 := by
  rw [box_eq_paperBox]
  refine ⟨fun a b => ?_, ?_, ?_, ?_⟩
  · fin_cases a <;> fin_cases b <;> by_cases h : x = y <;> simp [paperBox, h] <;> norm_num
  all_goals by_cases h : x = y <;> simp [paperBox, h, Fin.sum_univ_two] <;> norm_num

/-! ### Local models with random responses -/

/-- Local models in the paper's sense: shared randomness `l` with probability `q l`, and random
responses with probabilities `pA a x l` and `pB b y l`. -/
def PaperLocal (N : ℕ) : Set (Table N) :=
  {p | ∃ (k : ℕ) (q : Fin k → ℝ) (pA pB : Fin 2 → Fin N → Fin k → ℝ),
    (∀ l, 0 ≤ q l) ∧ ∑ l, q l = 1 ∧
    (∀ a x l, 0 ≤ pA a x l) ∧ (∀ x l, pA 0 x l + pA 1 x l = 1) ∧
    (∀ b y l, 0 ≤ pB b y l) ∧ (∀ y l, pB 0 y l + pB 1 y l = 1) ∧
    ∀ a b x y, p a b x y = ∑ l, q l * pA a x l * pB b y l}

/-- Deterministic answers are random responses. -/
theorem Local_subset_PaperLocal (N : ℕ) : Local N ⊆ PaperLocal N := by
  rintro p ⟨k, w, f, g, hw, hw1, h⟩
  refine ⟨k, w, fun a x l => if f l x = a then 1 else 0, fun b y l => if g l y = b then 1 else 0,
    hw, hw1, fun a x l => by dsimp only; split_ifs <;> norm_num, fun x l => ?_,
    fun b y l => by dsimp only; split_ifs <;> norm_num, fun y l => ?_, fun a b x y => ?_⟩
  · rcases fin_two_cases (f l x) with h | h <;> simp [h]
  · rcases fin_two_cases (g l y) with h | h <;> simp [h]
  · rw [h]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : f i x = a <;> by_cases h2 : g i y = b <;> simp [h1, h2]

/-- Random responses are diagonal effects in the classically correlated state `∑ q_l |ll⟩⟨ll|`. -/
theorem PaperLocal_subset_Cq (N : ℕ) : PaperLocal N ⊆ Cq N := by
  rintro p ⟨k, q, pA, pB, hq, hq1, hA, hA1, hB, hB1, h⟩
  refine ⟨k, k, fun x a => Matrix.diagonal fun l => (pA a x l : ℂ),
    fun y b => Matrix.diagonal fun l => (pB b y l : ℂ),
    Matrix.diagonal fun z => if z.1 = z.2 then (q z.1 : ℂ) else 0,
    fun x => ⟨fun a => ?_, ?_⟩, fun y => ⟨fun b => ?_, ?_⟩, ?_, ?_, fun a b x y => ?_⟩
  · exact Matrix.PosSemidef.diagonal fun l => Complex.zero_le_real.mpr (hA a x l)
  · rw [Fin.sum_univ_two, Matrix.diagonal_add, ← Matrix.diagonal_one]
    congr 1; funext l; exact_mod_cast hA1 x l
  · exact Matrix.PosSemidef.diagonal fun l => Complex.zero_le_real.mpr (hB b y l)
  · rw [Fin.sum_univ_two, Matrix.diagonal_add, ← Matrix.diagonal_one]
    congr 1; funext l; exact_mod_cast hB1 y l
  · refine Matrix.PosSemidef.diagonal fun z => ?_
    dsimp only [Pi.zero_apply]
    split_ifs
    · exact Complex.zero_le_real.mpr (hq _)
    · exact le_rfl
  · rw [Matrix.trace_diagonal, Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact_mod_cast hq1
  · rw [h, Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
      Fintype.sum_prod_type]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by ring

/-! ### `C_q` in coordinates -/

/-- A projective two-outcome measurement given by matrices: self-adjoint idempotents with sum
`1`. -/
structure IsMatrixPVM {n : Type*} [Fintype n] [DecidableEq n] (E : Fin 2 → Matrix n n ℂ) :
    Prop where
  adj : ∀ a, (E a).conjTranspose = E a
  idem : ∀ a, E a * E a = E a
  sum : E 0 + E 1 = 1

/-- A projective measurement is a POVM. -/
theorem IsMatrixPVM.isMatrixPOVM {n : Type*} [Fintype n] [DecidableEq n]
    {E : Fin 2 → Matrix n n ℂ} (h : IsMatrixPVM E) : IsMatrixPOVM E := by
  refine ⟨fun a => ?_, by rw [Fin.sum_univ_two, h.sum]⟩
  have := Matrix.posSemidef_conjTranspose_mul_self (E a)
  rwa [h.adj, h.idem] at this

/-- The paper's `C_q`: projective measurements `A x` on `ℂ^d` and `B y` on `ℂ^e`, a unit vector
`ψ` of `ℂ^d ⊗ ℂ^e` in coordinates, and
`p(a,b|x,y) = ⟪ψ, (A ⊗ B) ψ⟫ = ∑ conj ψ_{ij} A_{ii'} B_{jj'} ψ_{i'j'}`. -/
def PaperCq (N : ℕ) : Set (Table N) :=
  {p | ∃ (d e : ℕ) (A : Fin N → Fin 2 → Matrix (Fin d) (Fin d) ℂ)
      (B : Fin N → Fin 2 → Matrix (Fin e) (Fin e) ℂ) (ψ : Fin d → Fin e → ℂ),
    (∀ x, IsMatrixPVM (A x)) ∧ (∀ y, IsMatrixPVM (B y)) ∧ ∑ i, ∑ j, ‖ψ i j‖ ^ 2 = 1 ∧
    ∀ a b x y, (p a b x y : ℂ) =
      ∑ i, ∑ j, ∑ i', ∑ j', (starRingEnd ℂ) (ψ i j) * (A x a i i' * B y b j j') * ψ i' j'}

/-- The paper's `C_q` lies in `Cq`: the density matrix is `|ψ⟩⟨ψ|`. -/
theorem PaperCq_subset_Cq (N : ℕ) : PaperCq N ⊆ Cq N := by
  rintro p ⟨d, e, A, B, ψ, hA, hB, hψ, h⟩
  let v : Fin d × Fin e → ℂ := fun z => ψ z.1 z.2
  refine ⟨d, e, A, B, Matrix.vecMulVec v (star v), fun x => (hA x).isMatrixPOVM,
    fun y => (hB y).isMatrixPOVM, Matrix.posSemidef_vecMulVec_self_star v, ?_, fun a b x y => ?_⟩
  · have : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply, this, v,
      Fintype.sum_prod_type]
    exact_mod_cast hψ
  · rw [h]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Pi.star_apply, v]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
    rw [Complex.star_def]
    ring

/-- Deterministic answers as diagonal projections. -/
theorem isMatrixPVM_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → Fin 2) :
    IsMatrixPVM fun a => Matrix.diagonal fun i => if f i = a then (1 : ℂ) else 0 := by
  refine ⟨fun a => ?_, fun a => ?_, ?_⟩
  · rw [Matrix.diagonal_conjTranspose]
    congr 1; funext i; by_cases h : f i = a <;> simp [h]
  · rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i; by_cases h : f i = a <;> simp [h]
  · rw [Matrix.diagonal_add, ← Matrix.diagonal_one]
    congr 1; funext i; rcases fin_two_cases (f i) with h | h <;> simp [h]

/-- Local tables lie in the paper's `C_q`: diagonal projections and `ψ = ∑ √w_i e_i ⊗ e_i`. -/
theorem Local_subset_PaperCq (N : ℕ) : Local N ⊆ PaperCq N := by
  rintro p ⟨k, w, f, g, hw, hw1, h⟩
  refine ⟨k, k, fun x a => Matrix.diagonal fun i => if f i x = a then 1 else 0,
    fun y b => Matrix.diagonal fun i => if g i y = b then 1 else 0,
    fun i j => if i = j then (√(w i) : ℂ) else 0,
    fun x => isMatrixPVM_diagonal fun i => f i x, fun y => isMatrixPVM_diagonal fun i => g i y,
    ?_, ?_⟩
  · rw [← hw1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [Real.sq_sqrt (hw i)]
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  · intro a b x y
    rw [h]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : (√(w i) : ℂ) * (√(w i) : ℂ) = w i := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw i)]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i, Finset.sum_eq_single i]
    · rw [ite_eq_left rfl, Complex.conj_ofReal, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
      by_cases h1 : f i x = a <;> by_cases h2 : g i y = b
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩, mul_one, mul_one, hs]
      all_goals simp [h1, h2]
    · intro j' _ hj'; simp [Ne.symm hj']
    · simp
    · intro i' _ hi'; simp [Matrix.diagonal_apply, Ne.symm hi']
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp

/-! ### `C_qc` -/

/-- A projective two-outcome measurement on a Hilbert space: self-adjoint idempotents with sum
the identity. -/
structure IsPVM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Fin 2 → H →L[ℂ] H) : Prop where
  adj : ∀ a, ContinuousLinearMap.adjoint (E a) = E a
  idem : ∀ a, E a ∘L E a = E a
  sum : E 0 + E 1 = ContinuousLinearMap.id ℂ H

/-- A projective measurement is a POVM. -/
theorem IsPVM.isPOVM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : Fin 2 → H →L[ℂ] H} (h : IsPVM E) : IsPOVM E := by
  refine ⟨fun a => ?_, ?_⟩
  · have := ContinuousLinearMap.isPositive_adjoint_comp_self (E a)
    rwa [h.adj, h.idem] at this
  · rw [Fin.sum_univ_two]; exact h.sum

/-- The paper's `C_qc`: commuting projective measurements on one Hilbert space and a unit vector,
with `p(a,b|x,y) = ⟪ψ, A x a (B y b ψ)⟫`. -/
def PaperCqc.{u} (N : ℕ) : Set (Table N) :=
  {p | ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (A B : Fin N → Fin 2 → H →L[ℂ] H) (ψ : H),
    (∀ x, IsPVM (A x)) ∧ (∀ y, IsPVM (B y)) ∧
    (∀ x y a b, A x a ∘L B y b = B y b ∘L A x a) ∧ ‖ψ‖ = 1 ∧
    ∀ a b x y, (p a b x y : ℂ) = ⟪ψ, A x a (B y b ψ)⟫_ℂ}

/-- The paper's `C_qc` lies in `Cqc`. -/
theorem PaperCqc_subset_Cqc.{u} (N : ℕ) : PaperCqc.{u} N ⊆ Cqc.{u} N := by
  rintro p ⟨H, _, _, _, A, B, ψ, hA, hB, hAB, hψ, h⟩
  exact ⟨H, inferInstance, inferInstance, inferInstance, A, B, ψ, fun x => (hA x).isPOVM,
    fun y => (hB y).isPOVM, fun x y a b => hAB x y a b, hψ, h⟩

/-- A projective measurement by matrices acts on Euclidean space as a projective measurement. -/
theorem IsMatrixPVM.isPVM {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Fin 2 → Matrix ι ι ℂ}
    (h : IsMatrixPVM E) : IsPVM fun a => Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (E a) := by
  refine ⟨fun a => ?_, fun a => ?_, ?_⟩
  · rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, Matrix.star_eq_conjTranspose, h.adj]
  · change Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (E a) *
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (E a) = _
    rw [← map_mul, h.idem]
  · rw [← map_add, h.sum, map_one]; rfl

/-- Products of diagonal matrices, on Euclidean space. -/
theorem toEuclideanCLM_diagonal_comp {ι : Type*} [Fintype ι] [DecidableEq ι] (c d : ι → ℂ) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (Matrix.diagonal c) ∘L
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (Matrix.diagonal d) =
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (Matrix.diagonal fun i => c i * d i) := by
  change Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (Matrix.diagonal c) *
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (Matrix.diagonal d) = _
  rw [← map_mul, Matrix.diagonal_mul_diagonal]

/-- Local tables lie in the paper's `C_qc`: commuting diagonal projections on one space and the
vector `∑ √w_i e_i`. -/
theorem Local_subset_PaperCqc.{u} (N : ℕ) : Local N ⊆ PaperCqc.{u} N := by
  rintro p ⟨k, w, f, g, hw, hw1, h⟩
  refine ⟨EuclideanSpace ℂ (ULift.{u} (Fin k)), inferInstance, inferInstance, inferInstance,
    fun x a => Matrix.toEuclideanCLM (n := ULift.{u} (Fin k)) (𝕜 := ℂ)
      (Matrix.diagonal fun i => if f i.down x = a then 1 else 0),
    fun y b => Matrix.toEuclideanCLM (n := ULift.{u} (Fin k)) (𝕜 := ℂ)
      (Matrix.diagonal fun i => if g i.down y = b then 1 else 0),
    WithLp.toLp 2 fun i => (√(w i.down) : ℂ),
    fun x => (isMatrixPVM_diagonal fun i : ULift.{u} (Fin k) => f i.down x).isPVM,
    fun y => (isMatrixPVM_diagonal fun i : ULift.{u} (Fin k) => g i.down y).isPVM,
    fun x y a b => ?_, ?_, fun a b x y => ?_⟩
  · rw [toEuclideanCLM_diagonal_comp, toEuclideanCLM_diagonal_comp]
    congr 2; funext i; ring
  · rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, ← hw1, ← Equiv.ulift.{u}.sum_comp w]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.sq_sqrt (hw i.down)]
  · rw [h, PiLp.inner_apply, ← Equiv.ulift.{u}.sum_comp]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : ((|√(w i.down)| : ℝ) : ℂ) ^ 2 = w i.down := by
      rw [← Complex.ofReal_pow, sq_abs, Real.sq_sqrt (hw i.down)]
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal,
      Matrix.mulVec_diagonal]
    by_cases h1 : f i.down x = a <;> by_cases h2 : g i.down y = b
    · simp [h1, h2, hs]
    all_goals simp [h1, h2]

/-! ### `C_qs`: the Hilbert tensor product by its universal property -/

/-- The paper's `C_qs`. `T` with the bilinear map `τ` is a Hilbert tensor product of `H` and `K`:
`⟪τ v w, τ v' w'⟫ = ⟪v, v'⟫ ⟪w, w'⟫`, and the vectors `τ v w` span a dense subspace. The operator
`AB a b x y` is the bounded operator with `AB (τ v w) = τ (A v) (B w)`. -/
def PaperCqs.{u} (N : ℕ) : Set (Table N) :=
  {p | ∃ (H K T : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (_ : NormedAddCommGroup T) (_ : InnerProductSpace ℂ T)
      (_ : CompleteSpace T) (τ : H →ₗ[ℂ] K →ₗ[ℂ] T)
      (A : Fin N → Fin 2 → H →L[ℂ] H) (B : Fin N → Fin 2 → K →L[ℂ] K)
      (AB : Fin 2 → Fin 2 → Fin N → Fin N → T →L[ℂ] T) (ψ : T),
    (∀ v w v' w', ⟪τ v w, τ v' w'⟫_ℂ = ⟪v, v'⟫_ℂ * ⟪w, w'⟫_ℂ) ∧
    Dense (Submodule.span ℂ {t | ∃ v w, τ v w = t} : Set T) ∧
    (∀ a b x y v w, AB a b x y (τ v w) = τ (A x a v) (B y b w)) ∧
    (∀ x, IsPVM (A x)) ∧ (∀ y, IsPVM (B y)) ∧ ‖ψ‖ = 1 ∧
    ∀ a b x y, (p a b x y : ℂ) = ⟪ψ, AB a b x y ψ⟫_ℂ}

/-- The paper's `C_qs` lies in `Cqs`: a Hilbert tensor product `T` in the sense of the universal
property is isometric to the completion of the algebraic tensor product, by a unitary `U` that
takes `tensorOp (A x a) (B y b)` to `AB a b x y`. -/
theorem PaperCqs_subset_Cqs.{u} (N : ℕ) : PaperCqs.{u} N ⊆ Cqs.{u} N := by
  rintro p ⟨H, K, T, _, _, _, _, _, _, _, _, _, τ, A, B, AB, ψ, hτ, hd, hAB, hA, hB, hψ, h⟩
  let V : H ⊗[ℂ] K →ₗ[ℂ] T := TensorProduct.lift τ
  have hVt : ∀ v w, V (v ⊗ₜ w) = τ v w := fun v w => TensorProduct.lift.tmul v w
  have hV : ∀ z z', ⟪V z, V z'⟫_ℂ = ⟪z, z'⟫_ℂ := by
    intro z z'
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ => rw [map_add, inner_add_left, inner_add_left, h₁, h₂]
    | tmul v w =>
      induction z' using TensorProduct.inductionOn with
      | add z₁ z₂ h₁ h₂ => rw [map_add, inner_add_right, inner_add_right, h₁, h₂]
      | tmul v' w' => rw [hVt, hVt, hτ, TensorProduct.inner_tmul]
  have hn : ∀ z, ‖V z‖ = ‖z‖ := (V.isometryOfInner hV).norm_map
  have hr : DenseRange V := by
    refine hd.mono ?_
    rw [← LinearMap.coe_range]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨v, w, rfl⟩
    exact ⟨v ⊗ₜ w, hVt v w⟩
  let c : H ⊗[ℂ] K →ₗ[ℂ] Completion (H ⊗[ℂ] K) :=
    (Completion.toComplL (S := ℂ) (α := H ⊗[ℂ] K)).toLinearMap
  have hcd : DenseRange c := Completion.denseRange_coe
  have hcn : ∀ z, ‖V (LinearEquiv.refl ℂ (H ⊗[ℂ] K) z)‖ = ‖c z‖ := fun z =>
    (hn z).trans (Completion.norm_coe z).symm
  let U : Completion (H ⊗[ℂ] K) ≃ₗᵢ[ℂ] T :=
    (LinearEquiv.refl ℂ (H ⊗[ℂ] K)).extendOfIsometry c V hcd hr hcn
  have hU : ∀ z : H ⊗[ℂ] K, U (z : Completion (H ⊗[ℂ] K)) = V z := fun z =>
    LinearEquiv.extendOfIsometry_eq (LinearEquiv.refl ℂ (H ⊗[ℂ] K)) c V hcd hr hcn z
  have key : ∀ a b x y (z : Completion (H ⊗[ℂ] K)),
      U (tensorOp (A x a) (B y b) z) = AB a b x y (U z) := by
    intro a b x y z
    induction z using Completion.induction_on with
    | hp =>
      exact isClosed_eq (U.continuous.comp (ContinuousLinearMap.continuous _))
        ((ContinuousLinearMap.continuous _).comp U.continuous)
    | ih z =>
      rw [Models.tensorOp_coe, hU, hU]
      induction z using TensorProduct.inductionOn with
      | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | tmul v w => rw [TensorProduct.mapL_tmul, hVt, hVt, hAB]
  refine ⟨H, K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, A, B, U.symm ψ, fun x => (hA x).isPOVM, fun y => (hB y).isPOVM,
    by rw [U.symm.norm_map, hψ], fun a b x y => ?_⟩
  rw [h, ← U.inner_map_map, key, U.apply_symm_apply]

/-- Local tables lie in the paper's `C_qs`, with `T` the completion of the algebraic tensor
product. -/
theorem Local_subset_PaperCqs.{u} (N : ℕ) : Local N ⊆ PaperCqs.{u} N := by
  rintro p ⟨k, w, f, g, hw, hw1, h⟩
  have he : Orthonormal ℂ fun i : ULift.{u} (Fin k) => EuclideanSpace.single i (1 : ℂ) :=
    EuclideanSpace.orthonormal_single
  refine ⟨EuclideanSpace ℂ (ULift.{u} (Fin k)), EuclideanSpace ℂ (ULift.{u} (Fin k)),
    Completion (EuclideanSpace ℂ (ULift.{u} (Fin k)) ⊗[ℂ] EuclideanSpace ℂ (ULift.{u} (Fin k))),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    (TensorProduct.mk ℂ _ _).compr₂ (Completion.toComplL (S := ℂ)).toLinearMap,
    fun x a => Matrix.toEuclideanCLM (n := ULift.{u} (Fin k)) (𝕜 := ℂ)
      (Matrix.diagonal fun i => if f i.down x = a then 1 else 0),
    fun y b => Matrix.toEuclideanCLM (n := ULift.{u} (Fin k)) (𝕜 := ℂ)
      (Matrix.diagonal fun i => if g i.down y = b then 1 else 0),
    fun a b x y => tensorOp (Matrix.toEuclideanCLM (n := ULift.{u} (Fin k)) (𝕜 := ℂ)
      (Matrix.diagonal fun i => if f i.down x = a then 1 else 0))
      (Matrix.toEuclideanCLM (n := ULift.{u} (Fin k)) (𝕜 := ℂ)
      (Matrix.diagonal fun i => if g i.down y = b then 1 else 0)),
    (Models.schmidtVector (fun i : ULift.{u} (Fin k) => EuclideanSpace.single i (1 : ℂ))
      (fun i : ULift.{u} (Fin k) => EuclideanSpace.single i (1 : ℂ))
      fun i : ULift.{u} (Fin k) => w i.down),
    fun v w v' w' => ?_, ?_, fun a b x y v w => ?_,
    fun x => (isMatrixPVM_diagonal fun i : ULift.{u} (Fin k) => f i.down x).isPVM,
    fun y => (isMatrixPVM_diagonal fun i : ULift.{u} (Fin k) => g i.down y).isPVM, ?_,
    fun a b x y => ?_⟩
  · exact (Completion.inner_coe _ _).trans (TensorProduct.inner_tmul ℂ v v' w w')
  · have e : {t : Completion (EuclideanSpace ℂ (ULift.{u} (Fin k)) ⊗[ℂ]
          EuclideanSpace ℂ (ULift.{u} (Fin k))) | ∃ v w, (TensorProduct.mk ℂ _ _).compr₂
          (Completion.toComplL (S := ℂ)).toLinearMap v w = t} =
        (Completion.toComplL (S := ℂ)).toLinearMap '' {t | ∃ v w, v ⊗ₜ[ℂ] w = t} := by
      ext t
      constructor
      · rintro ⟨v, w, rfl⟩; exact ⟨_, ⟨v, w, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨v, w, rfl⟩, rfl⟩; exact ⟨v, w, rfl⟩
    rw [e, Submodule.span_image, TensorProduct.span_tmul_eq_top, Submodule.map_top,
      LinearMap.coe_range]
    exact Completion.denseRange_coe
  · exact Models.tensorOp_coe _ _ (v ⊗ₜ w)
  · rw [Completion.norm_coe]
    refine Models.norm_schmidtVector he he (fun i => hw i.down) ?_
    rw [← hw1]
    exact Equiv.ulift.sum_comp w
  · rw [h, Models.tensorOp_coe, Completion.inner_coe,
      Models.inner_schmidtVector he he (fun i : ULift.{u} (Fin k) => hw i.down)
        (Models.toEuclideanCLM_diagonal_single _) (Models.toEuclideanCLM_diagonal_single _)]
    push_cast
    rw [← Equiv.ulift.{u}.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((if f i.down x = a ∧ g i.down y = b then w i.down else 0 : ℝ) : ℂ) = _
    by_cases h1 : f i.down x = a <;> by_cases h2 : g i.down y = b <;> simp [h1, h2]

/-! ### The threshold for the paper's sets -/

/-- **The threshold for the sets of the paper.** The box of the paper's table lies in the paper's
local set, `C_q`, `C_qs`, closure of `C_q` or `C_qc` (projective measurements, unit vectors, local
models with random responses) if and only if `N ≤ 13`. -/
theorem paper_threshold.{u} (N : ℕ) :
    (paperBox N ∈ PaperLocal N ↔ N ≤ 13) ∧ (paperBox N ∈ PaperCq N ↔ N ≤ 13) ∧
    (paperBox N ∈ PaperCqs.{u} N ↔ N ≤ 13) ∧ (paperBox N ∈ closure (PaperCq N) ↔ N ≤ 13) ∧
    (paperBox N ∈ PaperCqc.{u} N ↔ N ≤ 13) := by
  rw [← box_eq_paperBox]
  obtain ⟨hL, hq, hqs, hqa, hqc⟩ := threshold.{u} N
  exact ⟨⟨fun h => hq.1 (PaperLocal_subset_Cq N h), fun h => Local_subset_PaperLocal N (hL.2 h)⟩,
    ⟨fun h => hq.1 (PaperCq_subset_Cq N h), fun h => Local_subset_PaperCq N (hL.2 h)⟩,
    ⟨fun h => hqs.1 (PaperCqs_subset_Cqs N h), fun h => Local_subset_PaperCqs N (hL.2 h)⟩,
    ⟨fun h => hqa.1 (closure_mono (PaperCq_subset_Cq N) h),
      fun h => subset_closure (Local_subset_PaperCq N (hL.2 h))⟩,
    ⟨fun h => hqc.1 (PaperCqc_subset_Cqc N h), fun h => Local_subset_PaperCqc N (hL.2 h)⟩⟩

end N23
