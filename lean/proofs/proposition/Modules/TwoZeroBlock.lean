import CyclicCentralizer
import Mathlib.Data.Matrix.Block

open Matrix

namespace MecPencil

variable {m : ℕ}

noncomputable def blockCommutant (C : Matrix (Fin m) (Fin m) ℂ)
    (D : Matrix (Fin m) (Fin 2) ℂ) :
    (centralizer C × Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℂ]
      Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) ℂ where
  toFun p := fromBlocks p.1.val (C⁻¹ * (p.1.val * D - D * p.2)) 0 p.2
  map_add' p q := by
    rcases p with ⟨P,Q⟩
    rcases q with ⟨P',Q'⟩
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, fromBlocks_add,
      add_zero]
    congr 2
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub,
      Matrix.mul_add, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_sub]
    abel
  map_smul' c p := by
    rcases p with ⟨P,Q⟩
    change fromBlocks (c • P.val) (C⁻¹ * ((c • P.val) * D - D * (c • Q))) 0 (c • Q) =
      c • fromBlocks P.val (C⁻¹ * (P.val * D - D * Q)) 0 Q
    rw [fromBlocks_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Matrix.mul_smul, smul_zero]

theorem blockCommutant_commutes (C : Matrix (Fin m) (Fin m) ℂ)
    (D : Matrix (Fin m) (Fin 2) ℂ) (hC : IsUnit C.det)
    (p : centralizer C × Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (blockCommutant C D p) (fromBlocks C D 0 0) := by
  obtain ⟨P,Q⟩ := p
  have hP : P.val * C = C * P.val := P.property
  change (fromBlocks P.val (C⁻¹ * (P.val * D - D * Q)) 0 Q) *
      (fromBlocks C D 0 0) = (fromBlocks C D 0 0) *
      (fromBlocks P.val (C⁻¹ * (P.val * D - D * Q)) 0 Q)
  simp [fromBlocks_multiply, hP, mul_nonsing_inv_cancel_left C _ hC]

theorem blockCommutant_injective (C : Matrix (Fin m) (Fin m) ℂ)
    (D : Matrix (Fin m) (Fin 2) ℂ) :
    Function.Injective (blockCommutant C D) := by
  intro ⟨P,Q⟩ ⟨P',Q'⟩ h
  change fromBlocks P.val _ _ Q = fromBlocks P'.val _ _ Q' at h
  exact Prod.ext (Subtype.ext (fromBlocks_inj.mp h).1) (fromBlocks_inj.mp h).2.2.2

theorem centralizer_ge_of_two_zero_block {d : ℕ}
    (e : Fin m ⊕ Fin 2 ≃ Fin d) (T : Matrix (Fin d) (Fin d) ℂ)
    (C : Matrix (Fin m) (Fin m) ℂ) (D : Matrix (Fin m) (Fin 2) ℂ)
    (hT : T.submatrix e e = fromBlocks C D 0 0)
    (hC : IsUnit C.det) (hK : (krylov C).det ≠ 0) :
    m + 4 ≤ Module.finrank ℂ (centralizer T) := by
  let re := reindexLinearEquiv ℂ ℂ e e
  let f := re.toLinearMap.comp (blockCommutant C D)
  have hf (p : centralizer C × Matrix (Fin 2) (Fin 2) ℂ) : f p ∈ centralizer T := by
    change f p * T = T * f p
    apply (reindexRingEquiv ℂ e.symm).injective
    have ht : reindexRingEquiv ℂ e.symm T = fromBlocks C D 0 0 := hT
    have hp : reindexRingEquiv ℂ e.symm (f p) = blockCommutant C D p := by
      change re.symm (re (blockCommutant C D p)) = blockCommutant C D p
      exact re.symm_apply_apply _
    rw [map_mul, map_mul, ht, hp]
    exact (blockCommutant_commutes C D hC p).eq
  let g := f.codRestrict (centralizer T) hf
  have hg : Function.Injective g := fun _ _ h =>
    blockCommutant_injective C D (re.injective (congrArg Subtype.val h))
  have hdim := g.finrank_le_finrank_of_injective hg
  have hc := centralizer_ge_of_krylov C hK
  have hdim' : Module.finrank ℂ (centralizer C) + 4 ≤
      Module.finrank ℂ (centralizer T) := by
    change Module.finrank ℂ (centralizer C × Matrix (Fin 2) (Fin 2) ℂ) ≤ _ at hdim
    rw [Module.finrank_prod] at hdim
    have hfour : Module.finrank ℂ (Matrix (Fin 2) (Fin 2) ℂ) = 4 := by
      change Module.finrank ℂ (Fin 2 → Fin 2 → ℂ) = 4
      rw [Module.finrank_pi_fintype]
      simp
    rwa [hfour] at hdim
  omega

end MecPencil
