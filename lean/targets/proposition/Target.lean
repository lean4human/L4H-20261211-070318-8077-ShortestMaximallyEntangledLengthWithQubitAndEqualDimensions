import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact ∀ d : ℕ, 2 ≤ d →
    let State := (Fin 2 × Fin d × Fin d) → ℂ
    let flat1 : State → ((Fin 2 → ℂ) →ₗ[ℂ] ((Fin d × Fin d) → ℂ)) := fun v =>
      LinearMap.pi fun (jk : Fin d × Fin d) =>
        Finset.univ.sum (fun i : Fin 2 =>
          v (i, jk.1, jk.2) •
            (LinearMap.proj i : (Fin 2 → ℂ) →ₗ[ℂ] ℂ))
    let flat2 : State → ((Fin d → ℂ) →ₗ[ℂ] ((Fin 2 × Fin d) → ℂ)) := fun v =>
      LinearMap.pi fun (ik : Fin 2 × Fin d) =>
        Finset.univ.sum (fun j : Fin d =>
          v (ik.1, j, ik.2) •
            (LinearMap.proj j : (Fin d → ℂ) →ₗ[ℂ] ℂ))
    let flat3 : State → ((Fin d → ℂ) →ₗ[ℂ] ((Fin 2 × Fin d) → ℂ)) := fun v =>
      LinearMap.pi fun (ij : Fin 2 × Fin d) =>
        Finset.univ.sum (fun k : Fin d =>
          v (ij.1, ij.2, k) •
            (LinearMap.proj k : (Fin d → ℂ) →ₗ[ℂ] ℂ))
    let block1 : State → (State →ₗ[ℂ] ((Fin 2 × Fin 2) → ℂ)) := fun v =>
      LinearMap.pi fun (ab : Fin 2 × Fin 2) =>
        Finset.univ.sum (fun j : Fin d =>
          Finset.univ.sum (fun k : Fin d =>
            v (ab.1, j, k) •
            (LinearMap.proj (ab.2, j, k) : State →ₗ[ℂ] ℂ)))
    let block2 : State → (State →ₗ[ℂ] ((Fin d × Fin d) → ℂ)) := fun v =>
      LinearMap.pi fun (ab : Fin d × Fin d) =>
        Finset.univ.sum (fun i : Fin 2 =>
          Finset.univ.sum (fun k : Fin d =>
            v (i, ab.1, k) •
            (LinearMap.proj (i, ab.2, k) : State →ₗ[ℂ] ℂ)))
    let block3 : State → (State →ₗ[ℂ] ((Fin d × Fin d) → ℂ)) := fun v =>
      LinearMap.pi fun (ab : Fin d × Fin d) =>
        Finset.univ.sum (fun i : Fin 2 =>
          Finset.univ.sum (fun j : Fin d =>
            v (i, j, ab.1) •
            (LinearMap.proj (i, j, ab.2) : State →ₗ[ℂ] ℂ)))
    let joint : State →
        (State →ₗ[ℂ]
          (((Fin 2 × Fin 2) → ℂ) ×
            (((Fin d × Fin d) → ℂ) × ((Fin d × Fin d) → ℂ)))) := fun v =>
      (block1 v).prod ((block2 v).prod (block3 v))
    let n1 : State → ℕ := fun v =>
      Module.finrank ℂ (LinearMap.ker (flat1 v))
    let n2 : State → ℕ := fun v =>
      Module.finrank ℂ (LinearMap.ker (flat2 v))
    let n3 : State → ℕ := fun v =>
      Module.finrank ℂ (LinearMap.ker (flat3 v))
    let n123 : State → ℕ := fun v =>
      Module.finrank ℂ (LinearMap.ker (joint v))
    let InMEC : State → Prop := fun v =>
      ∀ w : State,
        n1 v ≤ n1 w ∧
        n2 v ≤ n2 w ∧
        n3 v ≤ n3 w ∧
        n123 v ≤ n123 w
    let length : State → ℕ := fun v =>
      (Finset.univ.filter (fun p : Fin 2 × Fin d × Fin d => v p ≠ 0)).card
    (∀ v : State, InMEC v → 2 * d - 2 ≤ length v) ∧
      ∃ v : State, InMEC v ∧ length v = 2 * d - 2
