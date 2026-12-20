import PencilKernel
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

open Matrix Finset

namespace MecPencil

variable {d : ℕ}

def krylov (T : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => (T ^ j.val *ᵥ (fun _ => 1)) i

theorem krylov_diagonal (a : Fin d → ℂ) : krylov (diagonal a) = vandermonde a := by
  ext i j
  change ((diagonal a)^j.val *ᵥ (fun _ => 1)) i = a i ^ j.val
  rw [diagonal_pow]
  simp [Matrix.mulVec, dotProduct, diagonal_apply]

def powerSum (T : Matrix (Fin d) (Fin d) ℂ) :
    (Fin d → ℂ) →ₗ[ℂ] centralizer T where
  toFun c := ⟨∑ j : Fin d, c j • T ^ j.val, by
    change (∑ j : Fin d, c j • T ^ j.val) * T = T * ∑ j : Fin d, c j • T ^ j.val
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
    exact sum_congr rfl fun j _ => congrArg (c j • ·) (Commute.refl T |>.pow_left j.val).eq⟩
  map_add' c c' := by
    apply Subtype.ext
    simp [add_smul, sum_add_distrib]
  map_smul' c x := by
    apply Subtype.ext
    simp [Finset.smul_sum, smul_smul]

theorem powerSum_apply_krylov (T : Matrix (Fin d) (Fin d) ℂ) (c : Fin d → ℂ) :
    (powerSum T c).val *ᵥ (fun _ => 1) = krylov T *ᵥ c := by
  ext i
  change ((∑ j : Fin d, c j • T ^ j.val) *ᵥ fun _ => 1) i = (krylov T *ᵥ c) i
  simp only [krylov, Matrix.mulVec, dotProduct, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, mul_one, sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem powerSum_injective (T : Matrix (Fin d) (Fin d) ℂ) (h : (krylov T).det ≠ 0) :
    Function.Injective (powerSum T) := by
  intro c c' he
  exact Matrix.mulVec_injective_of_det_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero h) (by
      rw [← powerSum_apply_krylov, ← powerSum_apply_krylov, he])

theorem centralizer_ge_of_krylov (T : Matrix (Fin d) (Fin d) ℂ) (h : (krylov T).det ≠ 0) :
    d ≤ Module.finrank ℂ (centralizer T) := by
  simpa using (powerSum T).finrank_le_finrank_of_injective (powerSum_injective T h)

end MecPencil
