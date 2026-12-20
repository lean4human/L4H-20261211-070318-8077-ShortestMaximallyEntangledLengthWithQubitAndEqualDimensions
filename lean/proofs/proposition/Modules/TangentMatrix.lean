import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.BigOperators

open Matrix

namespace MecPencil

abbrev Coordinates (d : ℕ) := Fin 2 × Fin d × Fin d
abbrev Directions (d : ℕ) := (Fin 2 × Fin 2) ⊕ ((Fin d × Fin d) ⊕ (Fin d × Fin d))
abbrev State (d : ℕ) := Coordinates d → ℂ

variable {d : ℕ}

/-- The coefficients of the three contraction families placed in one matrix. -/
def coefficients (v : State d) : Matrix (Directions d) (Coordinates d) ℂ :=
  fun a p => match a with
    | .inl (i, i') => if p.1 = i' then v (i, p.2.1, p.2.2) else 0
    | .inr (.inl (j, j')) => if p.2.1 = j' then v (p.1, j, p.2.2) else 0
    | .inr (.inr (k, k')) => if p.2.2 = k' then v (p.1, p.2.1, k) else 0

def joinDirections (X : Matrix (Fin 2) (Fin 2) ℂ) (Y Z : Matrix (Fin d) (Fin d) ℂ) :
    Directions d → ℂ :=
  fun a => match a with
    | .inl (i, i') => X i' i
    | .inr (.inl (j, j')) => Y j' j
    | .inr (.inr (k, k')) => Z k' k

theorem joinDirections_injective (X X' : Matrix (Fin 2) (Fin 2) ℂ)
    (Y Y' Z Z' : Matrix (Fin d) (Fin d) ℂ)
    (h : joinDirections X Y Z = joinDirections X' Y' Z') :
    X = X' ∧ Y = Y' ∧ Z = Z' := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    exact congrFun h (.inl (j, i))
  · ext i j
    exact congrFun h (.inr (.inl (j, i)))
  · ext i j
    exact congrFun h (.inr (.inr (j, i)))

def slice (v : State d) (i : Fin 2) : Matrix (Fin d) (Fin d) ℂ :=
  fun j k => v (i, j, k)

theorem tangent_apply (v : State d) (X : Matrix (Fin 2) (Fin 2) ℂ)
    (Y Z : Matrix (Fin d) (Fin d) ℂ) (i : Fin 2) (j k : Fin d) :
    ((coefficients v).transpose *ᵥ joinDirections X Y Z) (i, j, k) =
      (∑ a, X i a * v (a, j, k)) + ((Y * slice v i) + (slice v i * Z.transpose)) j k := by
  classical
  simp only [mulVec, dotProduct, transpose_apply, coefficients, joinDirections,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.add_apply, Matrix.mul_apply, slice]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ac_rfl

theorem contraction_apply_one (v z : State d) (i i' : Fin 2) :
    (coefficients v *ᵥ z) (.inl (i, i')) =
      ∑ j : Fin d, ∑ k : Fin d, v (i, j, k) * z (i', j, k) := by
  classical
  simp [mulVec, dotProduct, coefficients, Fintype.sum_prod_type, ite_mul]

theorem contraction_apply_two (v z : State d) (j j' : Fin d) :
    (coefficients v *ᵥ z) (.inr (.inl (j, j'))) =
      ∑ i : Fin 2, ∑ k : Fin d, v (i, j, k) * z (i, j', k) := by
  classical
  simp [mulVec, dotProduct, coefficients, Fintype.sum_prod_type, ite_mul]

theorem contraction_apply_three (v z : State d) (k k' : Fin d) :
    (coefficients v *ᵥ z) (.inr (.inr (k, k'))) =
      ∑ i : Fin 2, ∑ j : Fin d, v (i, j, k) * z (i, j, k') := by
  classical
  simp [mulVec, dotProduct, coefficients, Fintype.sum_prod_type, ite_mul]

theorem contraction_dimension (v : State d) :
    Module.finrank ℂ (LinearMap.ker (coefficients v).mulVecLin) +
      (coefficients v).transpose.rank = 2 * d * d := by
  rw [rank_transpose]
  rw [Nat.add_comm, rank, LinearMap.finrank_range_add_finrank_ker]
  simp [Fintype.card_prod, Nat.mul_assoc]

theorem tangent_dimension (v : State d) :
    (coefficients v).transpose.rank +
      Module.finrank ℂ (LinearMap.ker (coefficients v).transpose.mulVecLin) =
        4 + 2 * d * d := by
  rw [rank, LinearMap.finrank_range_add_finrank_ker]
  simp [Fintype.card_prod, Fintype.card_sum, two_mul, Nat.add_mul]

end MecPencil
