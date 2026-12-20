import TangentMatrix
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots

open Matrix Filter
open scoped Topology

namespace MecPencil

noncomputable def coefficientsLinear {d : ℕ} :
    State d →ₗ[ℂ] Matrix (Directions d) (Coordinates d) ℂ where
  toFun := coefficients
  map_add' v w := by
    ext a p
    rcases a with ⟨i, i'⟩ | (⟨j, j'⟩ | ⟨k, k'⟩) <;>
      simp only [coefficients, Matrix.add_apply] <;> split_ifs <;> simp
  map_smul' c v := by
    ext a p
    rcases a with ⟨i, i'⟩ | (⟨j, j'⟩ | ⟨k, k'⟩) <;>
      simp only [coefficients, Matrix.smul_apply] <;> split_ifs <;> simp

theorem isClosed_contraction_rank_le {d : ℕ} (r : ℕ) :
    IsClosed {v : State d | (coefficients v).rank ≤ r} := by
  let e : Matrix (Directions d) (Coordinates d) ℂ ≃ₗ[ℂ]
      ((Coordinates d → ℂ) →L[ℂ] (Directions d → ℂ)) :=
    Matrix.toLin'.trans LinearMap.toContinuousLinearMap
  have hCont : Continuous (e.toLinearMap.comp coefficientsLinear) :=
    LinearMap.continuous_of_finiteDimensional _
  have hOpen := (isOpen_setOfPred_nat_le_rank
    (𝕜 := ℂ) (E := Coordinates d → ℂ) (F := Directions d → ℂ) (r+1)).preimage hCont
  convert hOpen.isClosed_compl using 1
  ext v
  change (coefficients v).rank ≤ r ↔ ¬ (↑(r+1) : Cardinal) ≤
    (e (coefficients v) : (Coordinates d → ℂ) →ₗ[ℂ] (Directions d → ℂ)).rank
  rw [show (e (coefficients v) : (Coordinates d → ℂ) →ₗ[ℂ] (Directions d → ℂ)) =
    (coefficients v).mulVecLin from rfl]
  have hr : (↑(coefficients v).rank : Cardinal) = (coefficients v).mulVecLin.rank :=
    Module.finrank_eq_rank ℂ ((coefficients v).mulVecLin.range)
  rw [← hr]
  exact_mod_cast (show (coefficients v).rank ≤ r ↔ ¬ r + 1 ≤ (coefficients v).rank by omega)

theorem rank_le_of_polynomial_line {d : ℕ} (v w : State d) (r : ℕ)
    (p : Polynomial ℂ) (hp : p ≠ 0)
    (h : ∀ z : ℂ, p.eval z ≠ 0 → (coefficients (v + z • w)).rank ≤ r) :
    (coefficients v).rank ≤ r := by
  have hgood : ∀ᶠ z : ℂ in 𝓝[≠] 0, p.eval z ≠ 0 :=
    nhdsNE_le_cofinite _ (Polynomial.finite_setOfPred_isRoot hp).compl_mem_cofinite
  have hcont : Continuous (fun z : ℂ => v + z • w) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ht : Tendsto (fun z : ℂ => v + z • w) (𝓝[≠] 0) (𝓝 (v + (0 : ℂ) • w)) :=
    (hcont.continuousAt.tendsto (x := (0 : ℂ))).mono_left nhdsWithin_le_nhds
  have hm := (isClosed_contraction_rank_le r).mem_of_tendsto ht
    (hgood.mono fun z hz => h z hz)
  simpa using hm

theorem rank_le_of_polynomial_interpolation {d : ℕ} (v w : State d) (r : ℕ)
    (p : Polynomial ℂ) (hp : p ≠ 0)
    (h : ∀ z : ℂ, p.eval z ≠ 0 →
      (coefficients ((1-z) • v + z • w)).rank ≤ r) :
    (coefficients v).rank ≤ r := by
  apply rank_le_of_polynomial_line v (w-v) r p hp
  intro z hz
  have he : v + z • (w-v) = (1-z) • v + z • w := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  simpa only [he] using h z hz

end MecPencil
