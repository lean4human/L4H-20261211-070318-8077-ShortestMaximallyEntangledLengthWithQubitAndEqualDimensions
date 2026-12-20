import PolynomialPencil
import TwoZeroBlock

open Matrix Polynomial

namespace MecPencil

variable {d m : ℕ}

theorem exists_row_split (j j' : Fin d) (hne : j ≠ j') :
    ∃ e : Fin (d-2) ⊕ Fin 2 ≃ Fin d, e (.inr 0) = j ∧ e (.inr 1) = j' := by
  classical
  let f : Fin 2 → Fin d := ![j, j']
  have hf : Function.Injective f := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [f, Ne.symm hne]
  let g := Equiv.ofInjective f hf
  let P : Fin d → Prop := fun i => i ∈ Set.range f
  have hP : Fintype.card {i // P i} = 2 := by
    exact (Fintype.card_congr g.symm).trans (Fintype.card_fin 2)
  have hc : Fintype.card {i // ¬ P i} = d - 2 := by
    rw [Fintype.card_subtype_compl, hP, Fintype.card_fin]
  let e := ((Fintype.equivFinOfCardEq hc).symm.sumCongr g).trans
    ((Equiv.sumComm _ _).trans (Equiv.sumCompl P))
  exact ⟨e, rfl, rfl⟩

def topBlock (e : Fin m ⊕ Fin 2 ≃ Fin d) : Fin m → Fin d :=
  e ∘ Sum.inl

def sparseSample (e : Fin m ⊕ Fin 2 ≃ Fin d) (a : Fin 2) : State d :=
  fun ⟨i,j,k⟩ =>
    if i = a then (1 : Matrix (Fin d) (Fin d) ℂ) j k
    else ((fromBlocks (diagonal fun s : Fin m => ((s.val+1 : ℕ) : ℂ)) 0 0
      (0 : Matrix (Fin 2) (Fin 2) ℂ)).submatrix e.symm e.symm) j k

theorem slice_sparseSample_first (e : Fin m ⊕ Fin 2 ≃ Fin d) (a : Fin 2) :
    slice (sparseSample e a) a = 1 := by
  ext j k
  simp [slice, sparseSample]

theorem slice_sparseSample_second (e : Fin m ⊕ Fin 2 ≃ Fin d) {a b : Fin 2} (hab : a ≠ b) :
    slice (sparseSample e a) b =
      (fromBlocks (diagonal fun s : Fin m => ((s.val+1 : ℕ) : ℂ)) 0 0
        (0 : Matrix (Fin 2) (Fin 2) ℂ)).submatrix e.symm e.symm := by
  ext j k
  simp [slice, sparseSample, Ne.symm hab]

private theorem rows_zero_submatrix (e : Fin m ⊕ Fin 2 ≃ Fin d)
    (T : Matrix (Fin d) (Fin d) ℂ) (h : ∀ r k, T (e (.inr r)) k = 0) :
    T.submatrix e e = fromBlocks (T.submatrix (topBlock e) (topBlock e))
      (T.submatrix (topBlock e) (e ∘ Sum.inr)) 0 0 := by
  ext (i | i) (j | j) <;> simp [topBlock, h]

theorem rank_le_two_zero_rows {d : ℕ} (v : State d) {a b : Fin 2} (hab : a ≠ b)
    (j j' : Fin d) (hne : j ≠ j') (hj : ∀ k, v (b,j,k) = 0) (hj' : ∀ k, v (b,j',k) = 0) :
    (coefficients v).rank ≤ 2*d*d + 1 - d := by
  obtain ⟨e, he, he'⟩ := exists_row_split j j' hne
  let m := d-2
  let w := sparseSample e a
  let A := slice v a
  let B := slice v b
  let B' := slice w b
  let C' : Matrix (Fin m) (Fin m) ℂ := diagonal fun s => ((s.val+1 : ℕ) : ℂ)
  let P := (polynomialRatio A 1 B B').submatrix (topBlock e) (topBlock e)
  let p := (lineMatrix A 1).det * P.det * (polynomialKrylov P).det
  have hw : B'.submatrix (topBlock e) (topBlock e) = C' := by
    change (slice (sparseSample e a) b).submatrix (topBlock e) (topBlock e) = C'
    rw [slice_sparseSample_second e hab]
    ext i j
    simp [topBlock, C']
    rfl
  have hC : C'.det ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun x _ => by exact_mod_cast Nat.succ_ne_zero x.val
  have hK : (krylov C').det ≠ 0 := by
    rw [krylov_diagonal, det_vandermonde_ne_zero_iff]
    intro i j h
    change ((i.val+1 : ℕ) : ℂ) = ((j.val+1 : ℕ) : ℂ) at h
    exact Fin.ext (Nat.add_right_cancel (by exact_mod_cast h))
  have hpEval (z : ℂ) : (evalRingHom z).mapMatrix P =
      ((((1-z) • B + z • B') * ((1-z) • A + z • 1).adjugate)).submatrix
        (topBlock e) (topBlock e) := by
    rw [← eval_polynomialRatio]
    rfl
  have hp : p ≠ 0 := by
    intro h
    have h' := congrArg (eval (1 : ℂ)) h
    change ((lineMatrix A 1).det * P.det * (polynomialKrylov P).det).eval 1 =
      (0 : ℂ[X]).eval 1 at h'
    simp only [eval_zero, eval_mul, eval_det, eval_lineMatrix, eval_polynomialKrylov,
      hpEval, sub_self, zero_smul, zero_add, one_smul, det_one, adjugate_one,
      mul_one, one_mul, hw, mul_eq_zero] at h'
    exact h'.elim hC hK
  apply rank_le_of_polynomial_interpolation v w _ p hp
  intro z hz
  let u := (1-z) • v + z • w
  let T := slice u b * (slice u a).adjugate
  have huA : slice u a = (1-z) • A + z • 1 := by
    change (1-z) • A + z • slice w a = _
    rw [slice_sparseSample_first]
  have huB : slice u b = (1-z) • B + z • B' := rfl
  have hrow (r : Fin 2) (k : Fin d) : slice u b (e (.inr r)) k = 0 := by
    rw [huB, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply]
    have hB : B (e (.inr r)) k = 0 := by
      fin_cases r
      · change B (e (.inr 0)) k = 0
        rw [he]
        exact hj k
      · change B (e (.inr 1)) k = 0
        rw [he']
        exact hj' k
    have hB' : B' (e (.inr r)) k = 0 := by
      change slice (sparseSample e a) b _ _ = 0
      rw [slice_sparseSample_second e hab]
      simp only [submatrix_apply, Equiv.symm_apply_apply]
      cases e.symm k <;> rfl
    simp [hB, hB']
  have hT (r : Fin 2) (k : Fin d) : T (e (.inr r)) k = 0 := by
    simp [T, Matrix.mul_apply, hrow]
  change ((lineMatrix A 1).det * P.det * (polynomialKrylov P).det).eval z ≠ 0 at hz
  simp only [eval_mul, eval_det, eval_lineMatrix, eval_polynomialKrylov, hpEval,
    ← huA, ← huB, mul_ne_zero_iff] at hz
  have hcz := centralizer_ge_of_two_zero_block e T _ _ (rows_zero_submatrix e T hT)
    (isUnit_iff_ne_zero.mpr hz.1.2) hz.2
  change m+4 ≤ Module.finrank ℂ (centralizer (slice u b * (slice u a).adjugate)) at hcz
  rw [mul_adjugate_eq_det_smul _ _ hz.1.1, centralizer_smul _ hz.1.1] at hcz
  change m+4 ≤ Module.finrank ℂ (centralizer (ratio u a b)) at hcz
  have hker := tangent_kernel_ge_centralizer u a b hab (isUnit_iff_ne_zero.mpr hz.1.1)
  have hdim := tangent_dimension u
  rw [rank_transpose] at hdim
  change (coefficients u).rank ≤ _
  have hcard : 2 ≤ d := by
    have h := Fintype.card_congr e
    simp at h
    omega
  dsimp [m] at hcz
  omega

end MecPencil
