import Flattenings
import SparseRank

open Matrix

namespace MecPencil

variable {d : ℕ}

noncomputable abbrev jointDimension (v : State d) :=
  Module.finrank ℂ (LinearMap.ker (coefficients v).mulVecLin)

def IsMaximal (v : State d) : Prop :=
  ∀ w : State d,
    Module.finrank ℂ (LinearMap.ker (flatOne v)) ≤ Module.finrank ℂ (LinearMap.ker (flatOne w)) ∧
    Module.finrank ℂ (LinearMap.ker (flatTwo v)) ≤ Module.finrank ℂ (LinearMap.ker (flatTwo w)) ∧
    Module.finrank ℂ (LinearMap.ker (flatThree v)) ≤ Module.finrank ℂ (LinearMap.ker (flatThree w)) ∧
    jointDimension v ≤ jointDimension w

private theorem dimension_le (d : ℕ) : d ≤ 2*d*d := by
  by_cases h : d = 0
  · simp [h]
  · calc
      d = 1*d := by simp
      _ ≤ (2*d)*d := Nat.mul_le_mul_right d (by omega)

theorem min_joint_bound (v : State d) : d - 3 ≤ jointDimension v := by
  have hR := rank_le_generic v
  have hdim := contraction_dimension v
  rw [rank_transpose] at hdim
  change jointDimension v + _ = _ at hdim
  have hd := dimension_le d
  omega

theorem diagonal_maximal (hd : 2 ≤ d) : IsMaximal (diagonalWitness : State d) := by
  intro w
  refine ⟨?_, ?_, ?_, (diagonal_kernel_le hd).trans (min_joint_bound w)⟩
  · rw [diagonal_flat_one hd, finrank_bot]; exact Nat.zero_le _
  · rw [diagonal_flat_two, finrank_bot]; exact Nat.zero_le _
  · rw [diagonal_flat_three, finrank_bot]; exact Nat.zero_le _

theorem maximal_support_lower (hd : 2 ≤ d) (v : State d) (hv : IsMaximal v) :
    2*d-2 ≤ (support v).card := by
  have hmin := hv diagonalWitness
  have hflatDim : Module.finrank ℂ (LinearMap.ker (flatTwo v)) ≤
      Module.finrank ℂ (LinearMap.ker (flatTwo (diagonalWitness : State d))) := hmin.2.1
  rw [diagonal_flat_two, finrank_bot] at hflatDim
  have hflat : LinearMap.ker (flatTwo v) = ⊥ := by
    exact Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hflatDim)
  by_contra! hsmall
  have hrow := rows_nonempty v hflat
  obtain ⟨b,j,j',hne,hj,hj'⟩ := two_zero_rows_of_sparse v hrow (by omega)
  let a : Fin 2 := if b = 0 then 1 else 0
  have hab : a ≠ b := by
    fin_cases b <;> simp [a]
  have hR := rank_le_two_zero_rows v hab j j' hne hj hj'
  have hdim := contraction_dimension v
  rw [rank_transpose] at hdim
  change jointDimension v + _ = _ at hdim
  have hupper : jointDimension v ≤ d - 3 := hmin.2.2.2.trans (diagonal_kernel_le hd)
  have hdn := dimension_le d
  omega

theorem exact_length (hd : 2 ≤ d) :
    (∀ v : State d, IsMaximal v → 2 * d - 2 ≤ (support v).card) ∧
      ∃ v : State d, IsMaximal v ∧ (support v).card = 2 * d - 2 :=
  ⟨fun v hv => maximal_support_lower hd v hv, diagonalWitness, diagonal_maximal hd, diagonal_support hd⟩

end MecPencil
