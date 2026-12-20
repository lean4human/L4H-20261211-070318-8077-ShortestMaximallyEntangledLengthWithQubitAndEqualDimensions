import FinalPencil

open Matrix

namespace MecPencil

variable {d : ℕ}

def blockOne (v : State d) : State d →ₗ[ℂ] ((Fin 2 × Fin 2) → ℂ) :=
  LinearMap.pi fun ab => ∑ j : Fin d, ∑ k : Fin d,
    v (ab.1,j,k) • LinearMap.proj (ab.2,j,k)

def blockTwo (v : State d) : State d →ₗ[ℂ] ((Fin d × Fin d) → ℂ) :=
  LinearMap.pi fun ab => ∑ i : Fin 2, ∑ k : Fin d,
    v (i,ab.1,k) • LinearMap.proj (i,ab.2,k)

def blockThree (v : State d) : State d →ₗ[ℂ] ((Fin d × Fin d) → ℂ) :=
  LinearMap.pi fun ab => ∑ i : Fin 2, ∑ j : Fin d,
    v (i,j,ab.1) • LinearMap.proj (i,j,ab.2)

abbrev frozenJoint (v : State d) :=
  (blockOne v).prod ((blockTwo v).prod (blockThree v))

theorem frozenJoint_ker (v : State d) :
    LinearMap.ker (frozenJoint v) = LinearMap.ker (coefficients v).mulVecLin := by
  ext z
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun p => p.2.1) h
    have h3 := congrArg (fun p => p.2.2) h
    funext p
    change (coefficients v *ᵥ z) p = 0
    rcases p with ⟨i,i'⟩ | (⟨j,j'⟩ | ⟨k,k'⟩)
    · rw [contraction_apply_one]
      simpa [blockOne] using congrFun h1 (i,i')
    · rw [contraction_apply_two]
      simpa [blockTwo] using congrFun h2 (j,j')
    · rw [contraction_apply_three]
      simpa [blockThree] using congrFun h3 (k,k')
  · intro h
    apply Prod.ext
    · funext ⟨i,i'⟩
      have he := congrFun h (.inl (i,i'))
      change (coefficients v *ᵥ z) _ = 0 at he
      rw [contraction_apply_one] at he
      simpa [blockOne] using he
    · apply Prod.ext
      · funext ⟨j,j'⟩
        have he := congrFun h (.inr (.inl (j,j')))
        change (coefficients v *ᵥ z) _ = 0 at he
        rw [contraction_apply_two] at he
        simpa [blockTwo] using he
      · funext ⟨k,k'⟩
        have he := congrFun h (.inr (.inr (k,k')))
        change (coefficients v *ᵥ z) _ = 0 at he
        rw [contraction_apply_three] at he
        simpa [blockThree] using he

def FrozenMaximal (v : State d) : Prop :=
  ∀ w : State d,
    Module.finrank ℂ (LinearMap.ker (flatOne v)) ≤ Module.finrank ℂ (LinearMap.ker (flatOne w)) ∧
    Module.finrank ℂ (LinearMap.ker (flatTwo v)) ≤ Module.finrank ℂ (LinearMap.ker (flatTwo w)) ∧
    Module.finrank ℂ (LinearMap.ker (flatThree v)) ≤ Module.finrank ℂ (LinearMap.ker (flatThree w)) ∧
    Module.finrank ℂ (LinearMap.ker (frozenJoint v)) ≤
      Module.finrank ℂ (LinearMap.ker (frozenJoint w))

theorem frozenMaximal_iff (v : State d) : FrozenMaximal v ↔ IsMaximal v := by
  constructor
  · intro h w
    obtain ⟨h1,h2,h3,h4⟩ := h w
    rw [frozenJoint_ker, frozenJoint_ker] at h4
    exact ⟨h1,h2,h3,h4⟩
  · intro h w
    obtain ⟨h1,h2,h3,h4⟩ := h w
    refine ⟨h1,h2,h3,?_⟩
    rw [frozenJoint_ker, frozenJoint_ker]
    exact h4

theorem exact_frozen_length (hd : 2 ≤ d) :
    (∀ v : State d, FrozenMaximal v → 2 * d - 2 ≤ (support v).card) ∧
      ∃ v : State d, FrozenMaximal v ∧ (support v).card = 2 * d - 2 := by
  simpa only [frozenMaximal_iff] using exact_length hd

end MecPencil
