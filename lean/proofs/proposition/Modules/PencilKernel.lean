import TangentMatrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NoncommRing

open Matrix

namespace MecPencil

variable {d : ℕ}

/-- Linear packing of tangent directions, with the last matrix written as the actual right action. -/
def packDirections :
    (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin d) (Fin d) ℂ ×
      Matrix (Fin d) (Fin d) ℂ) →ₗ[ℂ] (Directions d → ℂ) where
  toFun p := joinDirections p.1 p.2.1 p.2.2.transpose
  map_add' p q := by ext i; rcases i with a | (a | a) <;> rfl
  map_smul' c p := by ext i; rcases i with a | (a | a) <;> rfl

theorem packDirections_apply (v : State d) (X : Matrix (Fin 2) (Fin 2) ℂ)
    (Y Z : Matrix (Fin d) (Fin d) ℂ) (i : Fin 2) (j k : Fin d) :
    ((coefficients v).transpose *ᵥ packDirections (X,Y,Z)) (i, j, k) =
      (∑ a, X i a * v (a, j, k)) + ((Y * slice v i) + (slice v i * Z)) j k := by
  simpa only [packDirections, LinearMap.coe_mk, AddHom.coe_mk, transpose_transpose]
    using tangent_apply v X Y Z.transpose i j k

def centralizer (T : Matrix (Fin d) (Fin d) ℂ) :
    Submodule ℂ (Matrix (Fin d) (Fin d) ℂ) where
  carrier := {Y | Y*T = T*Y}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change (a + b) * T = T * (a + b)
    change a * T = T * a at ha
    change b * T = T * b at hb
    rw [add_mul, mul_add, ha, hb]
  smul_mem' := by
    intro c a ha
    change (c • a) * T = T * (c • a)
    change a * T = T * a at ha
    rw [Matrix.smul_mul, Matrix.mul_smul, ha]

variable (v : State d) (a b : Fin 2) (hab : a ≠ b)

abbrev first := slice v a
abbrev second := slice v b
noncomputable abbrev ratio := second v b * (first v a)⁻¹

private lemma ratio_mul (ha : IsUnit (first v a).det) :
    ratio v a b * first v a = second v b :=
  (first v a).nonsing_inv_mul_cancel_right (second v b) ha

noncomputable def centralizerDirections :
    (ℂ × centralizer (ratio v a b)) →ₗ[ℂ] (Directions d → ℂ) :=
  let f : (ℂ × centralizer (ratio v a b)) →ₗ[ℂ]
      (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin d) (Fin d) ℂ ×
        Matrix (Fin d) (Fin d) ℂ) :=
    { toFun := fun ⟨c, Y⟩ =>
        (c • (1 : Matrix (Fin 2) (Fin 2) ℂ), Y.val,
          -((first v a)⁻¹ * Y.val * (first v a)) - c • (1 : Matrix (Fin d) (Fin d) ℂ))
      map_add' := by
        intro ⟨c, Y⟩ ⟨c', Y'⟩
        simp [add_smul, mul_add, add_mul]; abel
      map_smul' := by
        intro r ⟨c, Y⟩
        change ( (r * c) • (1 : Matrix (Fin 2) (Fin 2) ℂ), r • Y.val,
          -((first v a)⁻¹ * (r • Y.val) * (first v a)) -
            (r * c) • (1 : Matrix (Fin d) (Fin d) ℂ)) =
          (r • (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)), r • Y.val,
            r • (-((first v a)⁻¹ * Y.val * (first v a)) -
              c • (1 : Matrix (Fin d) (Fin d) ℂ)))
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_neg, smul_smul, smul_smul] }
  packDirections.comp f

theorem centralizerDirections_mem (hab : a ≠ b) (ha : IsUnit (first v a).det)
    (p : ℂ × centralizer (ratio v a b)) :
    centralizerDirections v a b p ∈
      LinearMap.ker (coefficients v).transpose.mulVecLin := by
  obtain ⟨c, Y⟩ := p
  have hY : Y.val * ratio v a b = ratio v a b * Y.val := Y.property
  let Z := -((first v a)⁻¹ * Y.val * (first v a)) - c • (1 : Matrix (Fin d) (Fin d) ℂ)
  have hA : first v a * Z = -(Y.val * first v a) - c • first v a := by
    simp only [Z, Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_one]
    rw [← Matrix.mul_assoc (first v a) ((first v a)⁻¹ * Y.val),
      (first v a).mul_nonsing_inv_cancel_left Y.val ha]
  have hB : second v b * Z = -(Y.val * second v b) - c • second v b := by
    rw [← ratio_mul v a b ha, Matrix.mul_assoc, hA, Matrix.mul_sub, Matrix.mul_neg,
      Matrix.mul_smul, ← Matrix.mul_assoc, ← hY, Matrix.mul_assoc]
  rw [LinearMap.mem_ker]
  funext p
  obtain ⟨i, j, k⟩ := p
  change ((coefficients v).transpose *ᵥ
    packDirections (c • (1 : Matrix (Fin 2) (Fin 2) ℂ),Y.val,Z)) (i,j,k) = 0
  rw [packDirections_apply]
  have hs : (∑ x, (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) i x * v (x, j, k)) =
      c * v (i, j, k) := by
    rw [Fintype.sum_eq_single i]
    · simp
    · intro x hx
      simp [Ne.symm hx]
  rw [hs, Matrix.add_apply]
  have hi : i = a ∨ i = b := by
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all
  rcases hi with hia | hib
  · rw [hia]
    change c * first v a j k + ((Y.val * first v a) j k + (first v a * Z) j k) = 0
    rw [hA]
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    abel
  · rw [hib]
    change c * second v b j k + ((Y.val * second v b) j k + (second v b * Z) j k) = 0
    rw [hB]
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    abel

theorem centralizerDirections_injective :
    Function.Injective (centralizerDirections v a b) := by
  intro ⟨c,Y⟩ ⟨c',Y'⟩ he
  have hc := congrFun he (.inl (a, a))
  have hc' : c = c' := by
    change (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) a a =
      (c' • (1 : Matrix (Fin 2) (Fin 2) ℂ)) a a at hc
    simpa using hc
  have hy : Y.val = Y'.val := by
    ext i j
    exact congrFun he (.inr (.inl (j, i)))
  exact Prod.ext hc' (Subtype.ext hy)

theorem tangent_kernel_ge_centralizer (hab : a ≠ b) (ha : IsUnit (first v a).det) :
    1 + Module.finrank ℂ (centralizer (ratio v a b)) ≤
    Module.finrank ℂ (LinearMap.ker (coefficients v).transpose.mulVecLin) := by
  let f := (centralizerDirections v a b).codRestrict _ (centralizerDirections_mem v a b hab ha)
  have hi : Function.Injective f := fun _ _ h =>
    centralizerDirections_injective v a b (congrArg Subtype.val h)
  simpa [Module.finrank_prod] using f.finrank_le_finrank_of_injective hi

end MecPencil
