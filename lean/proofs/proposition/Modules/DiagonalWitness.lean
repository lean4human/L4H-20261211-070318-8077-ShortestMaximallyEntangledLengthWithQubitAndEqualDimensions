import TangentMatrix
import SparseRows
import Mathlib.Tactic

open Matrix Finset

namespace MecPencil

variable {d : ℕ}

def firstColor (j : Fin d) : ℂ := if j.val = 1 then 0 else 1

def secondColor (j : Fin d) : ℂ :=
  if j.val = 1 then 1 else ((j.val - 1 : ℕ) : ℂ)

def color (i : Fin 2) (j : Fin d) : ℂ :=
  if i = 0 then firstColor j else secondColor j

def diagonalWitness : State d :=
  fun ⟨i,j,k⟩ => if j = k then color i j else 0

lemma firstColor_nonzero {j : Fin d} (hj : j.val ≠ 1) : firstColor j ≠ 0 := by
  simp [firstColor, hj]

lemma color_independent {j k : Fin d} (hjk : j ≠ k) :
    firstColor j * secondColor k - firstColor k * secondColor j ≠ 0 := by
  have hvals : j.val ≠ k.val := fun h => hjk (Fin.ext h)
  by_cases hj : j.val = 1
  · have hk : k.val ≠ 1 := by omega
    simp [firstColor, secondColor, hj, hk]
  by_cases hk : k.val = 1
  · simp [firstColor, secondColor, hj, hk]
  simp only [firstColor, secondColor, ite_eq_right hj, ite_eq_right hk, one_mul, sub_ne_zero]
  exact_mod_cast (show k.val - 1 ≠ j.val - 1 by omega)

private lemma equation_left (z : State d)
    (hz : z ∈ LinearMap.ker (coefficients diagonalWitness).mulVecLin)
    (j k : Fin d) :
    firstColor j * z (0,k,j) + secondColor j * z (1,k,j) = 0 := by
  have h := congrFun (LinearMap.mem_ker.mp hz) (.inr (.inl (j,k)))
  change (coefficients diagonalWitness *ᵥ z) _ = 0 at h
  rw [contraction_apply_two] at h
  simpa [diagonalWitness, ite_mul, Fin.sum_univ_two, color] using h

private lemma equation_right (z : State d)
    (hz : z ∈ LinearMap.ker (coefficients diagonalWitness).mulVecLin)
    (j k : Fin d) :
    firstColor j * z (0,j,k) + secondColor j * z (1,j,k) = 0 := by
  have h := congrFun (LinearMap.mem_ker.mp hz) (.inr (.inr (j,k)))
  change (coefficients diagonalWitness *ᵥ z) _ = 0 at h
  rw [contraction_apply_three] at h
  simpa [diagonalWitness, ite_mul, Fin.sum_univ_two, color, eq_comm] using h

theorem diagonal_kernel_offDiagonal (z : State d)
    (hz : z ∈ LinearMap.ker (coefficients diagonalWitness).mulVecLin)
    (i : Fin 2) {j k : Fin d} (hjk : j ≠ k) : z (i,j,k) = 0 := by
  have h1 := equation_right z hz j k
  have h2 := equation_left z hz k j
  have hdet := color_independent hjk
  fin_cases i
  · apply (mul_eq_zero.mp
      (show (firstColor j * secondColor k - firstColor k * secondColor j) * z (0,j,k) = 0 by
        linear_combination secondColor k * h1 - secondColor j * h2)).resolve_left hdet
  · apply (mul_eq_zero.mp
      (show (firstColor j * secondColor k - firstColor k * secondColor j) * z (1,j,k) = 0 by
        linear_combination firstColor j * h2 - firstColor k * h1)).resolve_left hdet

private lemma moment_eq_zero (z : State d)
    (hz : z ∈ LinearMap.ker (coefficients diagonalWitness).mulVecLin)
    (i i' : Fin 2) : ∑ j, color i j * z (i',j,j) = 0 := by
  have h := congrFun (LinearMap.mem_ker.mp hz) (.inl (i,i'))
  change (coefficients diagonalWitness *ᵥ z) _ = 0 at h
  rw [contraction_apply_one] at h
  simpa [diagonalWitness, ite_mul] using h

private lemma sum_eq_single_of_low {f : Fin d → ℂ} (j : Fin d)
    (h : ∀ k, k ≠ j → f k = 0) : ∑ k, f k = f j :=
  Fintype.sum_eq_single j h

private lemma all_coordinates_zero (z : State d)
    (hz : z ∈ LinearMap.ker (coefficients diagonalWitness).mulVecLin) (hd : 2 ≤ d)
    (htail : ∀ j : Fin d, 3 ≤ j.val → z (1,j,j) = 0) : z = 0 := by
  have hdg (j : Fin d) := equation_right z hz j j
  let a : Fin d := ⟨0, by omega⟩
  let b : Fin d := ⟨1, by omega⟩
  have ha0 : z (0,a,a) = 0 := by simpa [a, firstColor, secondColor] using hdg a
  have hb1 : z (1,b,b) = 0 := by simpa [b, firstColor, secondColor] using hdg b
  have htail0 (j : Fin d) (hj : 3 ≤ j.val) : z (0,j,j) = 0 := by
    simpa [htail j hj, firstColor, show j.val ≠ 1 by omega] using hdg j
  have hc1 (j : Fin d) (hj : j.val = 2) : z (1,j,j) = 0 := by
    have hm := moment_eq_zero z hz 1 1
    have hc : (∑ k, color 1 k * z (1,k,k)) = color 1 j * z (1,j,j) := by
      apply Fintype.sum_eq_single j
      intro k hk
      have hv : k.val ≠ 2 := fun h => hk (Fin.ext (h.trans hj.symm))
      by_cases h0 : k.val = 0
      · simp [color, secondColor, h0]
      by_cases h1 : k.val = 1
      · have he : k = b := Fin.ext h1
        simp [he, hb1]
      · simp [htail k (by omega)]
    rw [hc] at hm
    simpa [color, secondColor, hj] using hm
  have hc0 (j : Fin d) (hj : j.val = 2) : z (0,j,j) = 0 := by
    simpa [hc1 j hj, firstColor, hj] using hdg j
  have ha1 : z (1,a,a) = 0 := by
    have hm := moment_eq_zero z hz 0 1
    rw [sum_eq_single_of_low a (f := fun k => color 0 k * z (1,k,k))] at hm
    · simpa [a, color, firstColor] using hm
    · intro k hk
      have h0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
      by_cases h1 : k.val = 1
      · simp [color, firstColor, h1]
      by_cases h2 : k.val = 2
      · simp [hc1 k h2]
      · simp [htail k (by omega)]
  have hb0 : z (0,b,b) = 0 := by
    have hm := moment_eq_zero z hz 1 0
    rw [sum_eq_single_of_low b (f := fun k => color 1 k * z (0,k,k))] at hm
    · simpa [b, color, secondColor] using hm
    · intro k hk
      have h1 : k.val ≠ 1 := fun h => hk (Fin.ext h)
      by_cases h0 : k.val = 0
      · simp [color, secondColor, h0]
      by_cases h2 : k.val = 2
      · simp [hc0 k h2]
      · simp [htail0 k (by omega)]
  funext p
  obtain ⟨i,j,k⟩ := p
  change z (i,j,k) = 0
  by_cases hjk : j = k
  · subst k
    have hall : z (0,j,j) = 0 ∧ z (1,j,j) = 0 := by
      by_cases hj0 : j.val = 0
      · have he : j = a := Fin.ext hj0
        rw [he]
        exact ⟨ha0, ha1⟩
      by_cases hj1 : j.val = 1
      · have he : j = b := Fin.ext hj1
        rw [he]
        exact ⟨hb0, hb1⟩
      by_cases hj2 : j.val = 2
      · exact ⟨hc0 j hj2, hc1 j hj2⟩
      · exact ⟨htail0 j (by omega), htail j (by omega)⟩
    fin_cases i
    · exact hall.1
    · exact hall.2
  · exact diagonal_kernel_offDiagonal z hz i hjk

theorem diagonal_kernel_le (hd : 2 ≤ d) :
    Module.finrank ℂ (LinearMap.ker (coefficients diagonalWitness : Matrix (Directions d)
      (Coordinates d) ℂ).mulVecLin) ≤ d - 3 := by
  let K := LinearMap.ker (coefficients diagonalWitness : Matrix (Directions d)
    (Coordinates d) ℂ).mulVecLin
  let H := {j : Fin d // 3 ≤ j.val}
  let f : K →ₗ[ℂ] (H → ℂ) :=
    LinearMap.pi fun j => (LinearMap.proj (1,j.val,j.val)).comp K.subtype
  have hi : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    apply bot_unique
    intro z hz
    have he := LinearMap.mem_ker.mp hz
    have h0 : z.val = 0 := all_coordinates_zero z.val z.property hd fun j hj =>
      congrFun he ⟨j,hj⟩
    simpa using (show z = 0 from Subtype.ext h0)
  have hcard : Fintype.card H ≤ d - 3 := by
    let f' : H → Fin (d - 3) := fun j => ⟨j.val.val - 3, by have := j.val.isLt; have := j.property; omega⟩
    have h' : Function.Injective f' := by
      intro a b hab
      apply Subtype.ext
      apply Fin.ext
      have hab' := congrArg Fin.val hab
      have ha := a.property
      have hb := b.property
      dsimp [f'] at hab'
      omega
    simpa using Fintype.card_le_of_injective f' h'
  exact (f.finrank_le_finrank_of_injective hi).trans (by simpa using hcard)

end MecPencil
