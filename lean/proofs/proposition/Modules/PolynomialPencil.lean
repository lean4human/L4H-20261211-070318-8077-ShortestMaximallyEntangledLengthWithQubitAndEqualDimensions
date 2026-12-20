import CyclicCentralizer
import RankClosure
import Mathlib.LinearAlgebra.Matrix.Adjugate

open Matrix Polynomial

namespace MecPencil

variable {d : ℕ}

noncomputable def lineMatrix (A A' : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ[X] :=
  fun i j => (1-X) * C (A i j) + X * C (A' i j)

theorem eval_lineMatrix (A A' : Matrix (Fin d) (Fin d) ℂ) (z : ℂ) :
    (evalRingHom z).mapMatrix (lineMatrix A A') = (1-z) • A + z • A' := by
  ext i j
  change ((1-X) * C (A i j) + X * C (A' i j)).eval z =
    (1-z) * A i j + z * A' i j
  rw [eval_add, eval_mul, eval_mul, eval_sub, eval_one, eval_X, eval_C, eval_C]

noncomputable def polynomialRatio (A A' B B' : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ[X] :=
  lineMatrix B B' * (lineMatrix A A').adjugate

theorem eval_polynomialRatio (A A' B B' : Matrix (Fin d) (Fin d) ℂ) (z : ℂ) :
    (evalRingHom z).mapMatrix (polynomialRatio A A' B B') =
      ((1-z) • B + z • B') * ((1-z) • A + z • A').adjugate := by
  rw [polynomialRatio, map_mul, RingHom.map_adjugate, eval_lineMatrix, eval_lineMatrix]

noncomputable def polynomialKrylov (T : Matrix (Fin d) (Fin d) ℂ[X]) :
    Matrix (Fin d) (Fin d) ℂ[X] :=
  fun i j => (T ^ j.val *ᵥ (fun _ => 1)) i

theorem eval_polynomialKrylov (T : Matrix (Fin d) (Fin d) ℂ[X]) (z : ℂ) :
    (evalRingHom z).mapMatrix (polynomialKrylov T) = krylov ((evalRingHom z).mapMatrix T) := by
  ext i j
  change ((T ^ j.val *ᵥ (fun _ => 1)) i).eval z =
    (((evalRingHom z).mapMatrix T) ^ j.val *ᵥ (fun _ => 1)) i
  rw [← map_pow]
  simp only [mulVec, dotProduct, mul_one]
  exact map_sum (evalRingHom z) _ _

theorem centralizer_smul (T : Matrix (Fin d) (Fin d) ℂ) {c : ℂ} (hc : c ≠ 0) :
    centralizer (c • T) = centralizer T := by
  ext Y
  change Y * (c • T) = (c • T) * Y ↔ Y*T = T*Y
  rw [Matrix.mul_smul, Matrix.smul_mul]
  exact ⟨fun h => smul_right_injective _ hc h, congrArg (c • ·)⟩

theorem mul_adjugate_eq_det_smul (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.det ≠ 0) : B * A.adjugate = A.det • (B * A⁻¹) := by
  rw [Matrix.nonsing_inv_apply A (isUnit_iff_ne_zero.mpr hA)]
  simp [smul_smul, hA]

def sampleFirst (a : Fin 2) : State d :=
  fun ⟨i,j,k⟩ => if i = a then (1 : Matrix (Fin d) (Fin d) ℂ) j k
    else diagonal (fun l : Fin d => ((l.val+1 : ℕ) : ℂ)) j k

theorem slice_sampleFirst (a : Fin 2) :
    slice (sampleFirst (d := d) a) a = 1 := by
  ext j k
  simp [slice, sampleFirst]

theorem slice_sampleSecond {a b : Fin 2} (hab : a ≠ b) :
    slice (sampleFirst (d := d) a) b = diagonal (fun l : Fin d => ↑(l.val+1 : ℕ)) := by
  ext j k
  simp [slice, sampleFirst, Ne.symm hab]

theorem eval_det {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ[X]) (z : ℂ) :
    A.det.eval z = ((evalRingHom z).mapMatrix A).det :=
  (evalRingHom z).map_det A

theorem rank_le_generic (v : State d) :
    (coefficients v).rank ≤ 2*d*d + 3 - d := by
  let w : State d := sampleFirst 0
  let A := slice v 0
  let B := slice v 1
  let D := diagonal (fun i : Fin d => ((i.val+1 : ℕ) : ℂ))
  let P := polynomialRatio A 1 B D
  let p := (lineMatrix A 1).det * (polynomialKrylov P).det
  have hD : (krylov D).det ≠ 0 := by
    rw [krylov_diagonal, det_vandermonde_ne_zero_iff]
    intro i j hij
    apply Fin.ext
    change ((i.val+1 : ℕ) : ℂ) = ((j.val+1 : ℕ) : ℂ) at hij
    exact Nat.add_right_cancel (by exact_mod_cast hij)
  have hp : p ≠ 0 := by
    intro he
    have h := congrArg (eval (1 : ℂ)) he
    change ((lineMatrix A 1).det * (polynomialKrylov P).det).eval 1 = (0 : ℂ[X]).eval 1 at h
    simp only [eval_zero, eval_mul, eval_det, eval_lineMatrix,
      eval_polynomialKrylov, P, eval_polynomialRatio, sub_self, zero_smul, zero_add,
      one_smul, det_one, adjugate_one, mul_one, one_mul] at h
    exact hD h
  apply rank_le_of_polynomial_interpolation v w _ p hp
  intro z hz
  let u := (1-z) • v + z • w
  have huA : slice u 0 = (1-z) • A + z • 1 := by
    change (1-z) • A + z • slice w 0 = _
    rw [slice_sampleFirst]
  have huB : slice u 1 = (1-z) • B + z • D := by
    change (1-z) • B + z • slice w 1 = _
    rw [slice_sampleSecond (by decide : (0 : Fin 2) ≠ 1)]
  change ((lineMatrix A 1).det * (polynomialKrylov P).det).eval z ≠ 0 at hz
  simp only [eval_mul, eval_det, eval_lineMatrix, eval_polynomialKrylov,
    P, eval_polynomialRatio, ← huA, ← huB, mul_ne_zero_iff] at hz
  have hQ := centralizer_ge_of_krylov _ hz.2
  rw [mul_adjugate_eq_det_smul _ _ hz.1, centralizer_smul _ hz.1] at hQ
  change d ≤ Module.finrank ℂ (centralizer (ratio u 0 1)) at hQ
  have hK := tangent_kernel_ge_centralizer u 0 1 (by decide) (isUnit_iff_ne_zero.mpr hz.1)
  have hDim := tangent_dimension u
  rw [rank_transpose] at hDim
  change (coefficients u).rank ≤ _
  omega

end MecPencil
