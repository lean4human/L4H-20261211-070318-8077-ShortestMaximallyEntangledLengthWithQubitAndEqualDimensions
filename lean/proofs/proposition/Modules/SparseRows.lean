import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Push

open Finset

namespace MecPencil

variable {d : ℕ}

noncomputable def support (v : Fin 2 × Fin d × Fin d → ℂ) :
    Finset (Fin 2 × Fin d × Fin d) :=
  univ.filter fun i => v i ≠ 0

theorem two_zero_rows_of_sparse (v : Fin 2 × Fin d × Fin d → ℂ)
    (hrows : ∀ j, ∃ i k, v (i, j, k) ≠ 0)
    (hsparse : (support v).card + 2 < 2 * d) :
    ∃ (i : Fin 2) (j j' : Fin d), j ≠ j' ∧
      (∀ k, v (i, j, k) = 0) ∧ (∀ k, v (i, j', k) = 0) := by
  classical
  let f : Fin 2 × Fin d × Fin d → Fin d := fun p => p.2.1
  let s := support v
  let row := fun j => s.filter fun p => f p = j
  let lone := univ.filter fun j => (row j).card = 1
  have hrow (j : Fin d) : 0 < (row j).card := by
    obtain ⟨i, k, h⟩ := hrows j
    exact card_pos.mpr ⟨(i, j, k), by simp [row, s, f, support, h]⟩
  have hcount : s.card = ∑ j, (row j).card :=
    card_eq_sum_card_fiberwise (t := univ) (fun _ _ => mem_univ _)
  have hsum : ∑ j, (if j ∈ lone then 1 else 2) ≤ ∑ j, (row j).card := by
    apply sum_le_sum
    intro j _
    have hp := hrow j
    by_cases hj : (row j).card = 1
    · simp [lone, hj]
    · simpa [lone, hj] using (show 2 ≤ (row j).card by omega)
  have hsumEq : (∑ j : Fin d, if j ∈ lone then 1 else 2) =
      lone.card + 2 * (univ \ lone).card := by
    rw [sum_ite]
    simp [sum_const, filter_notMem_eq_sdiff, Nat.mul_comm]
  have hcards : (univ \ lone).card + lone.card = d := by
    simpa using card_sdiff_add_card_eq_card (subset_univ lone)
  have hlone : 2 < lone.card := by
    rw [hsumEq, ← hcount] at hsum
    change s.card + 2 < 2 * d at hsparse
    omega
  have hchoose : ∀ j ∈ lone, ∃ i : Fin 2, ∀ k, v (i, j, k) = 0 := by
    intro j hj
    have hc : (row j).card = 1 := by simpa [lone] using hj
    obtain ⟨p, he⟩ := card_eq_one.mp hc
    use if p.1 = 0 then 1 else 0
    intro k
    by_contra! h
    have hm : ((if p.1 = 0 then 1 else 0 : Fin 2), j, k) ∈ row j := by
      simpa [row, s, f, support] using h
    rw [he, mem_singleton] at hm
    have hp := congrArg Prod.fst hm
    change (if p.1 = 0 then 1 else 0 : Fin 2) = p.1 at hp
    split_ifs at hp with h0 <;> simp_all
  let g : Fin d → Fin 2 := fun j =>
    if hj : j ∈ lone then Classical.choose (hchoose j hj) else 0
  have hg (j : Fin d) (hj : j ∈ lone) : ∀ k, v (g j, j, k) = 0 := by
    simpa [g, hj] using Classical.choose_spec (hchoose j hj)
  have hninj : ¬ Set.InjOn g lone := by
    intro hi
    have hc := card_le_card_of_injOn g (t := univ) (fun _ _ => mem_univ _) hi
    simp at hc
    omega
  change ¬ ∀ ⦃j⦄, j ∈ (lone : Set (Fin d)) → ∀ ⦃j'⦄,
    j' ∈ (lone : Set (Fin d)) → g j = g j' → j = j' at hninj
  push Not at hninj
  obtain ⟨j, hj, j', hj', he, hne⟩ := hninj
  exact ⟨g j, j, j', hne, hg j hj, he ▸ hg j' hj'⟩

end MecPencil
