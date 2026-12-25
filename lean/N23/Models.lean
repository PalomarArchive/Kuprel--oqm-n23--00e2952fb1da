module

public import N23.Defs

/-!
# Inclusions between the sets of correlations, and the local model for `N ≤ 13`

* `Cqs_subset_Cqc`: a spatial strategy `E`, `F` on `H`, `K` is a commuting-operator strategy on the
  Hilbert space tensor product of `H` and `K`, with the effects `E ⊗ 1` and `1 ⊗ F`. The rules for
  `tensorOp` used here (products, sums, positivity) hold on the algebraic tensor product, which is
  dense in its completion, and pass to the completion by continuity.
* `Local_subset_Cq`: the shared randomness is the diagonal density matrix `∑ w_i |ii⟩⟨ii|`, and the
  answers are read off by diagonal projections.
* `Local_subset_Cqs`: the same projections in the vector state `∑ √w_i e_i ⊗ e_i`.
* `box_mem_Local`: the 17-label model of the equality box, checked by counting labels.

Credit. The 17-label local model, in which the label is uniform, Alice answers `0` on the labels
`{x, 13, 14}` and Bob on `{y, 15, 16}`, is due to Zach Sparks, "An exact quantum membership
threshold for the fixed Gazi et al. equality box" (research note, issue #141 of the Open Quantum
Problems catalogue). The box is the one of Gazi et al. (arXiv:2610.41448).
-/

open scoped InnerProductSpace TensorProduct ComplexOrder Kronecker
open UniformSpace

@[expose] public noncomputable section

namespace N23

namespace Models

/-! ### The operators `S ⊗ T` on the Hilbert space tensor product -/

section TensorOp

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K]

/-- On the algebraic tensor product, `tensorOp S T` is the algebraic `S ⊗ T`. -/
theorem tensorOp_coe (S : H →L[ℂ] H) (T : K →L[ℂ] K) (z : H ⊗[ℂ] K) :
    tensorOp S T (z : Completion (H ⊗[ℂ] K)) =
      ((TensorProduct.mapL S T z : H ⊗[ℂ] K) : Completion (H ⊗[ℂ] K)) :=
  ContinuousLinearMap.extend_eq (e := Completion.toComplL) _ Completion.denseRange_coe
    (Completion.isUniformInducing_coe _) z

/-- Bounded operators on the completion that agree on the algebraic tensor product are equal. -/
theorem ext_coe {A B : Completion (H ⊗[ℂ] K) →L[ℂ] Completion (H ⊗[ℂ] K)}
    (h : ∀ z : H ⊗[ℂ] K, A z = B z) : A = B :=
  ContinuousLinearMap.coeFn_injective
    (Completion.denseRange_coe.equalizer A.continuous B.continuous (funext h))

/-- `(S ⊗ T) (S' ⊗ T') = S S' ⊗ T T'`. -/
theorem tensorOp_mul (S S' : H →L[ℂ] H) (T T' : K →L[ℂ] K) :
    tensorOp S T * tensorOp S' T' = tensorOp (S * S') (T * T') := by
  refine ext_coe fun z => ?_
  rw [mul_apply_eq_comp, tensorOp_coe, tensorOp_coe, tensorOp_coe, TensorProduct.mapL_mul,
    mul_apply_eq_comp]

/-- `1 ⊗ 1 = 1` on the algebraic tensor product. -/
theorem mapL_one_one (z : H ⊗[ℂ] K) :
    TensorProduct.mapL (1 : H →L[ℂ] H) (1 : K →L[ℂ] K) z = z :=
  congrArg (fun A : H ⊗[ℂ] K →L[ℂ] H ⊗[ℂ] K => A z) TensorProduct.mapL_id_id

/-- `1 ⊗ 1 = 1`. -/
theorem tensorOp_one_one : tensorOp (1 : H →L[ℂ] H) (1 : K →L[ℂ] K) = 1 :=
  ext_coe fun z => by rw [tensorOp_coe, mapL_one_one, one_apply_eq_self]

/-- `(S + S') ⊗ T = S ⊗ T + S' ⊗ T`. -/
theorem tensorOp_add_left (S S' : H →L[ℂ] H) (T : K →L[ℂ] K) :
    tensorOp (S + S') T = tensorOp S T + tensorOp S' T := by
  refine ext_coe fun z => ?_
  rw [add_apply, tensorOp_coe, tensorOp_coe, tensorOp_coe, TensorProduct.mapL_add_left, add_apply,
    Completion.coe_add]

/-- `S ⊗ (T + T') = S ⊗ T + S ⊗ T'`. -/
theorem tensorOp_add_right (S : H →L[ℂ] H) (T T' : K →L[ℂ] K) :
    tensorOp S (T + T') = tensorOp S T + tensorOp S T' := by
  refine ext_coe fun z => ?_
  rw [add_apply, tensorOp_coe, tensorOp_coe, tensorOp_coe, TensorProduct.mapL_add_right, add_apply,
    Completion.coe_add]

/-- `⟪(R†R ⊗ Q†Q) z, z'⟫ = ⟪(R ⊗ Q) z, (R ⊗ Q) z'⟫` on the algebraic tensor product. -/
theorem inner_mapL_star_mul_self [CompleteSpace H] [CompleteSpace K] (R : H →L[ℂ] H)
    (Q : K →L[ℂ] K) (z z' : H ⊗[ℂ] K) :
    ⟪TensorProduct.mapL (star R * R) (star Q * Q) z, z'⟫_ℂ =
      ⟪TensorProduct.mapL R Q z, TensorProduct.mapL R Q z'⟫_ℂ := by
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, inner_add_left, inner_add_left, h₁, h₂]
  | tmul v w =>
    induction z' using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ => rw [map_add, inner_add_right, inner_add_right, h₁, h₂]
    | tmul v' w' =>
      simp only [TensorProduct.mapL_tmul, TensorProduct.inner_tmul, mul_apply_eq_comp,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- The tensor product of two positive operators is positive: write `S = R†R` and `T = Q†Q`, so that
`⟪(S ⊗ T) z, z⟫ = ‖(R ⊗ Q) z‖²` on the dense algebraic tensor product. -/
theorem isPositive_tensorOp [CompleteSpace H] [CompleteSpace K] {S : H →L[ℂ] H} {T : K →L[ℂ] K}
    (hS : S.IsPositive) (hT : T.IsPositive) : (tensorOp S T).IsPositive := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr hS)
  obtain ⟨Q, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT)
  have key : ∀ x : Completion (H ⊗[ℂ] K),
      0 ≤ ⟪tensorOp (star R * R) (star Q * Q) x, x⟫_ℂ := fun x => by
    induction x using Completion.induction_on with
    | hp =>
      exact isClosed_le continuous_const ((ContinuousLinearMap.continuous _).inner continuous_id)
    | ih z =>
      rw [tensorOp_coe, Completion.inner_coe, inner_mapL_star_mul_self,
        inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
      exact RCLike.ofReal_nonneg.mpr (sq_nonneg _)
  refine (ContinuousLinearMap.isPositive_iff_complex _).mpr fun x => ?_
  obtain ⟨h1, h2⟩ := Complex.nonneg_iff.mp (key x)
  exact ⟨Complex.ext rfl (by simpa using h2), h1⟩

end TensorOp

/-! ### Deterministic answers as diagonal projections -/

section Diagonal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Deterministic answers `f` as a measurement: the outcome `a` is the diagonal projection onto the
labels with the answer `a`. -/
theorem isMatrixPOVM_diagonal (f : ι → Fin 2) :
    IsMatrixPOVM fun a => Matrix.diagonal fun i => if f i = a then (1 : ℂ) else 0 := by
  refine ⟨fun a => Matrix.PosSemidef.diagonal fun i => ?_, ?_⟩
  · dsimp only [Pi.zero_apply]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  · rw [Fin.sum_univ_two, Matrix.diagonal_add, ← Matrix.diagonal_one]
    congr 1
    funext i
    rcases Fin.exists_fin_two.mp ⟨f i, rfl⟩ with h | h <;> simp [h]

/-- A measurement given by matrices is a measurement on Euclidean space. -/
theorem isPOVM_toEuclideanCLM {E : Fin 2 → Matrix ι ι ℂ} (hE : IsMatrixPOVM E) :
    IsPOVM fun a => Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (E a) := by
  refine ⟨fun a => (ContinuousLinearMap.isPositive_toLinearMap_iff _).mp ?_, ?_⟩
  · rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.isPositive_toEuclideanLin_iff]
    exact hE.posSemidef a
  · rw [← map_sum, hE.sum_eq_one, map_one]

/-- A diagonal matrix acts on the standard basis by its diagonal entries. -/
theorem toEuclideanCLM_diagonal_single (d : ι → ℂ) (i : ι) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (Matrix.diagonal d) (EuclideanSpace.single i 1) =
      d i • EuclideanSpace.single i (1 : ℂ) := by
  ext j
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

end Diagonal

/-! ### Vectors with given Schmidt coefficients -/

section Schmidt

variable {H K ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] [Fintype ι]

/-- The vector `∑ √w_i e_i ⊗ e'_i`. -/
def schmidtVector (e : ι → H) (e' : ι → K) (w : ι → ℝ) : H ⊗[ℂ] K :=
  ∑ i, (√(w i) : ℂ) • (e i ⊗ₜ[ℂ] e' i)

/-- If `D e_i = d_i e_i` and `D' e'_i = d'_i e'_i` for orthonormal families `e` and `e'`, then the
expectation of `D ⊗ D'` in the state `∑ √w_i e_i ⊗ e'_i` is `∑ w_i d_i d'_i`. -/
theorem inner_schmidtVector {e : ι → H} {e' : ι → K} (he : Orthonormal ℂ e)
    (he' : Orthonormal ℂ e') {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {D : H →L[ℂ] H} {D' : K →L[ℂ] K}
    {d d' : ι → ℂ} (hD : ∀ i, D (e i) = d i • e i) (hD' : ∀ i, D' (e' i) = d' i • e' i) :
    ⟪schmidtVector e e' w, TensorProduct.mapL D D' (schmidtVector e e' w)⟫_ℂ =
      ∑ i, (w i : ℂ) * (d i * d' i) := by
  have ho : Orthonormal ℂ fun i : ι => e i ⊗ₜ[ℂ] e' i :=
    (he.tmul he').comp (fun i : ι => (i, i)) fun i j h => congrArg Prod.fst h
  have h1 : TensorProduct.mapL D D' (schmidtVector e e' w) =
      ∑ i, ((√(w i) : ℂ) * (d i * d' i)) • (e i ⊗ₜ[ℂ] e' i) := by
    rw [schmidtVector, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, TensorProduct.mapL_tmul, hD, hD', TensorProduct.smul_tmul_smul, smul_smul]
  rw [h1, schmidtVector, ho.inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (hw i)]

/-- If the weights `w_i` are nonnegative and sum to 1, then `∑ √w_i e_i ⊗ e'_i` is a unit vector. -/
theorem norm_schmidtVector {e : ι → H} {e' : ι → K} (he : Orthonormal ℂ e)
    (he' : Orthonormal ℂ e') {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    ‖schmidtVector e e' w‖ = 1 := by
  have h := inner_schmidtVector he he' hw (D := 1) (D' := 1) (d := fun _ => 1) (d' := fun _ => 1)
    (fun i => (one_smul ℂ (e i)).symm) fun i => (one_smul ℂ (e' i)).symm
  rw [mapL_one_one] at h
  have h2 : ((‖schmidtVector e e' w‖ : ℝ) : ℂ) ^ 2 = ∑ i, (w i : ℂ) * (1 * 1) :=
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (schmidtVector e e' w)).symm.trans h
  simp only [mul_one] at h2
  have h3 : ‖schmidtVector e e' w‖ ^ 2 = 1 := by
    rw [← hw1]
    exact_mod_cast h2
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h3

end Schmidt

/-! ### The labels of the local model for `N ≤ 13` -/

/-- Alice's answer in the 17-label model: `0` on the labels `{x, 13, 14}`. -/
def answerA (i : Fin 17) (x : ℕ) : Fin 2 :=
  if i.val = x ∨ i.val = 13 ∨ i.val = 14 then 0 else 1

/-- Bob's answer in the 17-label model: `0` on the labels `{y, 15, 16}`. -/
def answerB (i : Fin 17) (y : ℕ) : Fin 2 :=
  if i.val = y ∨ i.val = 15 ∨ i.val = 16 then 0 else 1

/-- The number of labels with the answers `a`, `b` on the settings `x`, `y`, a finite check. -/
theorem card_labels : ∀ (a b : Fin 2) (x y : Fin 13),
    (Finset.univ.filter fun i : Fin 17 => answerA i x = a ∧ answerB i y = b).card =
      (!![if x = y then 1 else 0, if x = y then 2 else 3;
        if x = y then 2 else 3, if x = y then 12 else 11] : Matrix (Fin 2) (Fin 2) ℕ) a b := by
  decide

end Models

open Models

/-! ### The inclusions and the local model -/

/-- Spatial strategies are commuting-operator strategies, on the Hilbert space tensor product. -/
theorem Cqs_subset_Cqc.{u} (N : ℕ) : Cqs.{u} N ⊆ Cqc.{u} N := by
  rintro p ⟨H, K, _, _, _, _, _, _, E, F, ψ, hE, hF, hψ, h⟩
  refine ⟨Completion (H ⊗[ℂ] K), inferInstance, inferInstance, inferInstance,
    fun x a => tensorOp (E x a) 1, fun y b => tensorOp 1 (F y b), ψ, fun x => ⟨fun a => ?_, ?_⟩,
    fun y => ⟨fun b => ?_, ?_⟩, fun x y a b => ?_, hψ, fun a b x y => ?_⟩
  · exact isPositive_tensorOp ((hE x).isPositive a) ContinuousLinearMap.isPositive_one
  · have h1 := (hE x).sum_eq_one
    rw [Fin.sum_univ_two] at h1 ⊢
    rw [← tensorOp_add_left, h1, tensorOp_one_one]
  · exact isPositive_tensorOp ContinuousLinearMap.isPositive_one ((hF y).isPositive b)
  · have h1 := (hF y).sum_eq_one
    rw [Fin.sum_univ_two] at h1 ⊢
    rw [← tensorOp_add_right, h1, tensorOp_one_one]
  · change tensorOp (E x a) 1 * tensorOp 1 (F y b) = tensorOp 1 (F y b) * tensorOp (E x a) 1
    rw [tensorOp_mul, tensorOp_mul, mul_one, one_mul, mul_one, one_mul]
  · rw [h, tensorOp_mul, mul_one, one_mul]

/-- Local tables are finite-dimensional quantum tables: measure the labels in the classically
correlated state `∑ w_i |ii⟩⟨ii|`. -/
theorem Local_subset_Cq (N : ℕ) : Local N ⊆ Cq N := by
  rintro p ⟨k, w, f, g, hw, hw1, h⟩
  refine ⟨k, k, fun x a => Matrix.diagonal fun i => if f i x = a then 1 else 0,
    fun y b => Matrix.diagonal fun i => if g i y = b then 1 else 0,
    Matrix.diagonal fun z => if z.1 = z.2 then (w z.1 : ℂ) else 0,
    fun x => isMatrixPOVM_diagonal fun i => f i x, fun y => isMatrixPOVM_diagonal fun i => g i y,
    Matrix.PosSemidef.diagonal fun z => ?_, ?_, fun a b x y => ?_⟩
  · dsimp only [Pi.zero_apply]
    split_ifs
    · exact Complex.zero_le_real.mpr (hw _)
    · exact le_rfl
  · rw [Matrix.trace_diagonal, Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact_mod_cast hw1
  · rw [h, Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
      Fintype.sum_prod_type]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : f i x = a <;> by_cases h2 : g i y = b <;> simp [h1, h2]

/-- Local tables are spatial tables: measure the labels in the state `∑ √w_i e_i ⊗ e_i`. -/
theorem Local_subset_Cqs.{u} (N : ℕ) : Local N ⊆ Cqs.{u} N := by
  rintro p ⟨k, w, f, g, hw, hw1, h⟩
  have he : Orthonormal ℂ fun i : ULift.{u} (Fin k) => EuclideanSpace.single i (1 : ℂ) :=
    EuclideanSpace.orthonormal_single
  refine ⟨EuclideanSpace ℂ (ULift.{u} (Fin k)), EuclideanSpace ℂ (ULift.{u} (Fin k)), inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun x a => Matrix.toEuclideanCLM (n := ULift.{u} (Fin k)) (𝕜 := ℂ)
      (Matrix.diagonal fun i => if f i.down x = a then 1 else 0),
    fun y b => Matrix.toEuclideanCLM (n := ULift.{u} (Fin k)) (𝕜 := ℂ)
      (Matrix.diagonal fun i => if g i.down y = b then 1 else 0),
    (schmidtVector (fun i : ULift.{u} (Fin k) => EuclideanSpace.single i (1 : ℂ))
      (fun i : ULift.{u} (Fin k) => EuclideanSpace.single i (1 : ℂ))
      fun i : ULift.{u} (Fin k) => w i.down),
    fun x => isPOVM_toEuclideanCLM (isMatrixPOVM_diagonal fun i : ULift.{u} (Fin k) => f i.down x),
    fun y => isPOVM_toEuclideanCLM (isMatrixPOVM_diagonal fun i : ULift.{u} (Fin k) => g i.down y),
    ?_, fun a b x y => ?_⟩
  · rw [Completion.norm_coe]
    refine norm_schmidtVector he he (fun i => hw i.down) ?_
    rw [← hw1]
    exact Equiv.ulift.sum_comp w
  · rw [h, tensorOp_coe, Completion.inner_coe,
      inner_schmidtVector he he (fun i : ULift.{u} (Fin k) => hw i.down)
        (toEuclideanCLM_diagonal_single _) (toEuclideanCLM_diagonal_single _)]
    push_cast
    rw [← Equiv.ulift.{u}.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((if f i.down x = a ∧ g i.down y = b then w i.down else 0 : ℝ) : ℂ) = _
    by_cases h1 : f i.down x = a <;> by_cases h2 : g i.down y = b <;> simp [h1, h2]

/-- The 17-label model: the label `i` is uniform on `{0, …, 16}`, Alice answers `0` on
`{x, 13, 14}` and Bob on `{y, 15, 16}`. -/
theorem box_mem_Local {N : ℕ} (hN : N ≤ 13) : box N ∈ Local N := by
  refine ⟨17, fun _ => 1 / 17, fun i x => answerA i x, fun i y => answerB i y,
    fun _ => by norm_num, by simp, fun a b x y => ?_⟩
  have h := card_labels a b (Fin.castLE hN x) (Fin.castLE hN y)
  simp only [Fin.val_castLE, (Fin.castLE_injective hN).eq_iff] at h
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, h]
  simp only [box]
  fin_cases a <;> fin_cases b <;> by_cases hxy : x = y <;> simp [hxy] <;> norm_num

end N23
