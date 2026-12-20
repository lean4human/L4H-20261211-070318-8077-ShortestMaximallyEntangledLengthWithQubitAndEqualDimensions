import DiagonalWitness

open Matrix Finset

namespace MecPencil

variable {d : ℕ}

def flatOne (v : State d) : (Fin 2 → ℂ) →ₗ[ℂ] ((Fin d × Fin d) → ℂ) :=
  LinearMap.pi fun jk =>
    ∑ i : Fin 2, v (i, jk.1, jk.2) • LinearMap.proj i

def flatTwo (v : State d) : (Fin d → ℂ) →ₗ[ℂ] ((Fin 2 × Fin d) → ℂ) :=
  LinearMap.pi fun ik =>
    ∑ j : Fin d, v (ik.1, j, ik.2) • LinearMap.proj j

def flatThree (v : State d) : (Fin d → ℂ) →ₗ[ℂ] ((Fin 2 × Fin d) → ℂ) :=
  LinearMap.pi fun ij =>
    ∑ k : Fin d, v (ij.1, ij.2, k) • LinearMap.proj k

theorem diagonal_flat_one (hd : 2 ≤ d) :
    LinearMap.ker (flatOne (diagonalWitness : State d)) = ⊥ := by
  rw [LinearMap.ker_eq_bot]
  intro x y he
  let a : Fin d := ⟨0, by omega⟩
  let b : Fin d := ⟨1, by omega⟩
  have h0 := congrFun he (a,a)
  have h1 := congrFun he (b,b)
  have hx0 : x 0 = y 0 := by
    simpa [flatOne, Fin.sum_univ_two, diagonalWitness, color, firstColor, secondColor, a] using h0
  have hx1 : x 1 = y 1 := by
    simpa [flatOne, Fin.sum_univ_two, diagonalWitness, color, firstColor, secondColor, b] using h1
  funext i
  fin_cases i
  · exact hx0
  · exact hx1

theorem diagonal_flat_two : LinearMap.ker (flatTwo (diagonalWitness : State d)) = ⊥ := by
  rw [LinearMap.ker_eq_bot]
  intro x y he
  funext j
  by_cases hj : j.val = 1
  · have h := congrFun he (1,j)
    simpa [flatTwo, diagonalWitness, color, secondColor, hj, ite_mul] using h
  · have h := congrFun he (0,j)
    simpa [flatTwo, diagonalWitness, color, firstColor, hj, ite_mul] using h

theorem diagonal_flat_three : LinearMap.ker (flatThree (diagonalWitness : State d)) = ⊥ := by
  rw [LinearMap.ker_eq_bot]
  intro x y he
  funext j
  by_cases hj : j.val = 1
  · have h := congrFun he (1,j)
    simpa [flatThree, diagonalWitness, color, secondColor, hj, ite_mul, eq_comm] using h
  · have h := congrFun he (0,j)
    simpa [flatThree, diagonalWitness, color, firstColor, hj, ite_mul, eq_comm] using h

theorem rows_nonempty (v : State d) (h : LinearMap.ker (flatTwo v) = ⊥) :
    ∀ j : Fin d, ∃ i k, v (i,j,k) ≠ 0 := by
  intro j
  by_contra! hz
  have h0 : flatTwo v (Pi.single j 1) = 0 := by
    funext p
    simp [flatTwo, Pi.single_apply, mul_ite, hz]
  have hi := LinearMap.ker_eq_bot.mp h
  have heq : flatTwo v (Pi.single j 1) = flatTwo v 0 := h0.trans (map_zero _).symm
  have he := congrFun (hi heq) j
  simp at he

theorem diagonal_support (hd : 2 ≤ d) :
    (support (diagonalWitness : State d)).card = 2*d-2 := by
  classical
  let a : Fin d := ⟨0, by omega⟩
  let b : Fin d := ⟨1, by omega⟩
  let t : Finset (Fin 2 × Fin d) := univ \ {(1,a), (0,b)}
  have ht : t.card = 2*d-2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, card_pair]
    intro h
    exact (by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.fst h)
  let f : Fin 2 × Fin d → Fin 2 × Fin d × Fin d := fun p => (p.1,p.2,p.2)
  have hf : Function.Injective f := fun ⟨i,j⟩ ⟨i',j'⟩ h =>
    Prod.ext (congrArg (fun q : Fin 2 × Fin d × Fin d => q.1) h)
      (congrArg (fun q : Fin 2 × Fin d × Fin d => q.2.1) h)
  have hst : support diagonalWitness = t.image f := by
    ext ⟨i,j,k⟩
    simp only [support, mem_filter, mem_univ, true_and, mem_image, t, mem_sdiff, mem_insert,
      mem_singleton, diagonalWitness, ite_ne_right_iff]
    constructor
    · rintro ⟨rfl, h⟩
      refine ⟨(i,j),?_,rfl⟩
      rintro (he | he)
      · have h1 : i = 1 := congrArg Prod.fst he
        have h2 : j = a := congrArg Prod.snd he
        simp [h1, h2, a, color, secondColor] at h
      · have h1 : i = 0 := congrArg Prod.fst he
        have h2 : j = b := congrArg Prod.snd he
        simp [h1, h2, b, color, firstColor] at h
    · rintro ⟨⟨l,m⟩,hn,he⟩
      have hi : l = i := congrArg (fun q : Fin 2 × Fin d × Fin d => q.1) he
      have hj : m = j := congrArg (fun q : Fin 2 × Fin d × Fin d => q.2.1) he
      have hk : m = k := congrArg (fun q : Fin 2 × Fin d × Fin d => q.2.2) he
      subst l
      subst m
      refine ⟨hk,?_⟩
      fin_cases i
      · have hv : j.val ≠ 1 := fun h => hn (.inr (Prod.ext rfl (Fin.ext h)))
        simpa [color] using firstColor_nonzero hv
      · have hv : j.val ≠ 0 := fun h => hn (.inl (Prod.ext rfl (Fin.ext h)))
        by_cases h1 : j.val = 1
        · simp [color, secondColor, h1]
        · have h2 : j.val - 1 ≠ 0 := by omega
          simp [color, secondColor, h1, h2]
  rw [hst, card_image_of_injective _ hf, ht]

end MecPencil
