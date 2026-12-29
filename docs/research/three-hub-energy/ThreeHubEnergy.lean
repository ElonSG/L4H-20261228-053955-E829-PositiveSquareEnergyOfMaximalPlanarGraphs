import EnergyTarget
import Mathlib

open Matrix

namespace ThreeHubEnergy

private theorem square_objective_le (ev x : ℝ) (hx : 0 ≤ x) :
    2 * ev * x - x ^ 2 ≤ max ev 0 ^ 2 := by
  rcases le_total ev 0 with hev | hev
  · rw [max_eq_right hev]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hev hx, sq_nonneg x]
  · rw [max_eq_left hev]
    nlinarith [sq_nonneg (ev - x)]

theorem trace_objective_le_positive_energy {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) :
    2 * trace (A * K) - trace (K * K) ≤
      ∑ i, (max (hA.eigenvalues i) 0) ^ 2 := by
  let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  let B := Uᴴ * K * U
  have hB : B.PosSemidef := hK.conjTranspose_mul_mul_same U
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hD : A = U * diagonal hA.eigenvalues * Uᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp, Matrix.star_eq_conjTranspose, U] using
      hA.spectral_theorem
  have htrace : trace (A * K) = ∑ i, hA.eigenvalues i * B i i := by
    calc
      trace (A * K) = trace (U * (diagonal hA.eigenvalues * (Uᴴ * K))) := by
        conv_lhs => rw [hD]
        simp only [Matrix.mul_assoc]
      _ = trace (diagonal hA.eigenvalues * B) := by
        rw [trace_mul_comm]
        simp only [B, Matrix.mul_assoc]
      _ = _ := by simp [trace]
  have hsq : trace (K * K) = trace (B * B) := by
    symm
    rw [show B * B = Uᴴ * (K * (U * Uᴴ) * K) * U by
      simp only [B, Matrix.mul_assoc], hUU, Matrix.mul_one, trace_mul_cycle, hUU, Matrix.one_mul]
  have hdiag : ∑ i, B i i ^ 2 ≤ trace (B * B) := by
    unfold trace
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    have hs (j : Fin n) : B i j * B j i = B i j ^ 2 := by
      have hji := congrFun (congrFun hB.isHermitian.eq j) i
      rw [conjTranspose_apply, star_trivial] at hji
      rw [← hji, pow_two]
    simp only [hs]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (B i j)) (Finset.mem_univ i)
  calc
    _ ≤ 2 * (∑ i, hA.eigenvalues i * B i i) - ∑ i, B i i ^ 2 := by rw [htrace, hsq]; linarith
    _ = ∑ i, (2 * hA.eigenvalues i * B i i - B i i ^ 2) := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
      simp only [mul_assoc]
    _ ≤ _ := Finset.sum_le_sum fun i _ => square_objective_le _ _ (hB.diag_nonneg)

private def shifted {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) :=
  A + diagonal t

private def trial {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t w : Fin n → ℝ) :=
  shifted A t * diagonal w * (shifted A t)ᴴ

/-- A separate shift and nonnegative weight can be chosen for each vertex.
Equal shifts and weights recover the shifted-square trace certificate. -/
theorem weighted_trial_le_energy {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (t w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    2 * trace (G.adjMatrix ℝ * trial (G.adjMatrix ℝ) t w) -
        trace (trial (G.adjMatrix ℝ) t w * trial (G.adjMatrix ℝ) t w) ≤
      positiveSquareEnergy G := by
  let energy (dec : DecidableRel G.Adj) : ℝ :=
    letI : DecidableRel G.Adj := dec
    ∑ i, max ((G.isHermitian_adjMatrix ℝ).eigenvalues i) 0 ^ 2
  have hEnergy : energy (inferInstance : DecidableRel G.Adj) = positiveSquareEnergy G :=
    congrArg energy (Subsingleton.elim (inferInstance : DecidableRel G.Adj) (Classical.decRel G.Adj))
  rw [← hEnergy]
  exact trace_objective_le_positive_energy (G.isHermitian_adjMatrix ℝ)
    ((posSemidef_diagonal_iff.mpr hw).mul_mul_conjTranspose_same (shifted (G.adjMatrix ℝ) t))


/-- The one-shift certificate cannot reach the conjectured threshold for
the 59-vertex three-hub triangulation. -/
theorem scalar_objective_fails (t c : ℝ) :
    2 * c * (1014 + 684 * t) -
      c ^ 2 * (17826 + 4056 * t + 2052 * t ^ 2 + 59 * t ^ 4) < 177 := by
  let D := 17826 + 4056 * t + 2052 * t ^ 2 + 59 * t ^ 4
  let N := 1014 + 684 * t
  let S := t - 19 / 6
  have hD : 0 < D := by
    dsimp [D]
    nlinarith [sq_nonneg (t + 1), sq_nonneg (t ^ 2)]
  have hgap : 0 < 177 * D - N ^ 2 := by
    have hpoly : 1296 * (177 * D - N ^ 2) =
        13534128 * (t ^ 2 - (19 / 6) ^ 2) ^ 2 +
        135805464 * S ^ 2 - 7233768 * S + 10923627 := by
      dsimp [D, N, S]
      ring
    have hpositive : 0 < 135805464 * S ^ 2 - 7233768 * S + 10923627 := by
      nlinarith [sq_nonneg (S - 1), sq_nonneg S]
    have hfirst : 0 ≤ 13534128 * (t ^ 2 - (19 / 6) ^ 2) ^ 2 := by positivity
    linarith
  change 2 * c * N - c ^ 2 * D < 177
  apply (mul_lt_mul_iff_left₀ hD).mp
  nlinarith [sq_nonneg (c * D - N)]

/-- The weighted coefficient can be checked using the two integer traces
after scaling the trial matrix by 256. -/
theorem weighted_integer_arithmetic :
    (177 : ℝ) < 2 * (45354 / 256) - 11257705 / 256 ^ 2 := by norm_num


private def integerTrial {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (t w : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  let S := G.adjMatrix ℤ + diagonal t
  S * diagonal w * Sᵀ

theorem energy_bound_of_scaled_integer_trial {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (t w : Fin n → ℤ) (hw : ∀ i, 0 ≤ w i) {L : ℤ} (hL : 0 < L)
    (hcert : 3 * (n : ℤ) * L ^ 2 <
      2 * L * trace (G.adjMatrix ℤ * integerTrial G t w) -
        trace (integerTrial G t w * integerTrial G t w)) :
    3 * (n : ℝ) < positiveSquareEnergy G := by
  let A := G.adjMatrix ℝ
  let M := integerTrial G t w
  let c := (L : ℝ)⁻¹
  let K := trial A (fun i => (t i : ℝ)) (fun i => (w i : ℝ))
  let J := c • K
  have hc : 0 < c := inv_pos.mpr (by exact_mod_cast hL)
  have hK : K.PosSemidef :=
    (posSemidef_diagonal_iff.mpr fun i => by exact_mod_cast hw i).mul_mul_conjTranspose_same _
  have hJ : J.PosSemidef := hK.smul hc.le
  have hA : (G.adjMatrix ℤ).map (Int.castRingHom ℝ) = A := by
    ext i j
    simp only [A, Matrix.map_apply, SimpleGraph.adjMatrix_apply]
    split <;> norm_num
  have htd : (diagonal t).map (Int.castRingHom ℝ) = diagonal (fun i => (t i : ℝ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hwd : (diagonal w).map (Int.castRingHom ℝ) = diagonal (fun i => (w i : ℝ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hS : (G.adjMatrix ℤ + diagonal t).map (Int.castRingHom ℝ) =
      A + diagonal (fun i => (t i : ℝ)) := by
    rw [Matrix.map_add (Int.castRingHom ℝ) (map_add (Int.castRingHom ℝ)), hA, htd]
  have hmap : M.map (Int.castRingHom ℝ) = K := by
    unfold M K integerTrial trial shifted
    simp only [conjTranspose_eq_transpose_of_trivial, transpose_add, diagonal_transpose,
      SimpleGraph.transpose_adjMatrix]
    rw [Matrix.map_mul, Matrix.map_mul, hS, hwd]
    simp only [A, SimpleGraph.transpose_adjMatrix]
  have hu : ((trace (G.adjMatrix ℤ * M) : ℤ) : ℝ) = trace (A * K) := by
    change (Int.castRingHom ℝ) (trace (G.adjMatrix ℤ * M)) = _
    rw [AddMonoidHom.map_trace, Matrix.map_mul, hA, hmap]
  have hv : ((trace (M * M) : ℤ) : ℝ) = trace (K * K) := by
    change (Int.castRingHom ℝ) (trace (M * M)) = _
    rw [AddMonoidHom.map_trace, Matrix.map_mul, hmap]
  have hcertR : 3 * (n : ℝ) * (L : ℝ) ^ 2 <
      2 * (L : ℝ) * ((trace (G.adjMatrix ℤ * M) : ℤ) : ℝ) -
        ((trace (M * M) : ℤ) : ℝ) := by
    exact_mod_cast hcert
  have h0 : (L : ℝ) ≠ 0 := (show (0 : ℝ) < L by exact_mod_cast hL).ne'
  have hlt : 3 * (n : ℝ) < 2 * trace (A * J) - trace (J * J) := by
    dsimp only [J]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul,
      trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← hu, ← hv]
    dsimp [c]
    field_simp [h0]
    nlinarith [hcertR]
  exact hlt.trans_le (trace_objective_le_positive_energy (G.isHermitian_adjMatrix ℝ) hJ
    |>.trans_eq (by
      let energy (dec : DecidableRel G.Adj) : ℝ :=
        letI : DecidableRel G.Adj := dec
        ∑ i, max ((G.isHermitian_adjMatrix ℝ).eigenvalues i) 0 ^ 2
      exact congrArg energy (Subsingleton.elim (inferInstance : DecidableRel G.Adj)
        (Classical.decRel G.Adj))))

abbrev orderedEdge (q i j : ℕ) : Prop :=
  (i < 3 ∧ ((i < j ∧ j < 5) ∨ (5 ≤ j ∧ (i = (j - 5) / q ∨ i = ((j - 5) / q + 1) % 3)))) ∨
  (i = 3 ∧ 5 ≤ j ∧ (j - 5) % q = 0) ∨
  (5 ≤ i ∧ j = i + 1 ∧ (j - 5) % q ≠ 0)

/-- Start with the bipyramid over a triangle. In each face incident to
apex 3, stack a chain along its shared edge with the base triangle. -/
def threeHubGraph (q : ℕ) : SimpleGraph (Fin (3 * q + 5)) where
  Adj i j := i ≠ j ∧ (orderedEdge q i j ∨ orderedEdge q j i)
  symm := ⟨fun _ _ ⟨hne, he⟩ => ⟨hne.symm, he.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance threeHubGraphDecidable (q : ℕ) : DecidableRel (threeHubGraph q).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ (orderedEdge q i j ∨ orderedEdge q j i)))

private def shifts (i : Fin 59) : ℤ :=
  if i.val < 3 then 5 else if i.val < 5 then 4 else 3

private def weights (i : Fin 59) : ℤ :=
  if i.val < 3 then 13 else if i.val = 3 then 8 else if i.val = 4 then 0
  else if (i.val - 5) % 18 = 0 then 14 else if (i.val - 5) % 18 = 17 then 8 else 13


private theorem trace_integerTrial {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (t w : Fin n → ℤ) :
    trace (G.adjMatrix ℤ * integerTrial G t w) =
      ∑ i, w i * (((G.adjMatrix ℤ + diagonal t)ᵀ * G.adjMatrix ℤ) *
        (G.adjMatrix ℤ + diagonal t)) i i := by
  let A := G.adjMatrix ℤ
  let S := A + diagonal t
  let W := diagonal w
  let R := Sᵀ * A * S
  change trace (A * (S * W * Sᵀ)) = ∑ i, w i * R i i
  calc
    _ = trace ((A * S) * W * Sᵀ) := by simp only [Matrix.mul_assoc]
    _ = trace (W * R) := by
      rw [trace_mul_cycle, trace_mul_comm _ W]
      simp only [R, Matrix.mul_assoc]
    _ = _ := by simp only [W, trace, diag_apply, diagonal_mul]

private theorem trace_integerTrial_sq {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (t w : Fin n → ℤ) :
    trace (integerTrial G t w * integerTrial G t w) =
      ∑ i, ∑ j, w i * w j * (((G.adjMatrix ℤ + diagonal t)ᵀ *
        (G.adjMatrix ℤ + diagonal t)) i j) ^ 2 := by
  let S := G.adjMatrix ℤ + diagonal t
  let W := diagonal w
  let Q := Sᵀ * S
  change trace ((S * W * Sᵀ) * (S * W * Sᵀ)) = ∑ i, ∑ j, w i * w j * Q i j ^ 2
  have hs (i j : Fin n) : Q j i = Q i j := by
    have hq : Qᵀ = Q := by simp [Q, transpose_mul]
    exact congrFun (congrFun hq i) j
  calc
    _ = trace (S * (W * Q * W * Sᵀ)) := by simp only [Q, Matrix.mul_assoc]
    _ = trace ((W * Q * W * Sᵀ) * S) := trace_mul_comm _ _
    _ = trace ((W * Q) * (W * Q)) := by simp only [Q, Matrix.mul_assoc]
    _ = _ := by
      simp only [trace, diag_apply, Matrix.mul_apply (M := W * Q) (N := W * Q), W, diagonal_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hs i j]
      ring

/-- This is the numerical step of the three-chain bound after adding the
orthogonal compression estimates. -/
theorem three_chain_arithmetic {q : ℝ} (hq : 9 ≤ q) :
    3 * (3 * q + 5) <
      (2 * Real.sqrt q + 2 - q⁻¹) ^ 2 +
      2 * (Real.sqrt q + 1 / 2 - q⁻¹) ^ 2 + 3 * (q - 5) := by
  have hq0 : 0 < q := by linarith
  have hs : 3 ≤ Real.sqrt q := by
    have h := Real.sqrt_le_sqrt hq
    norm_num at h
    exact h
  have hi : q⁻¹ ≤ 1 / 9 := by
    simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 9) hq
  have hsym : 2 * Real.sqrt q + 17 / 9 ≤ 2 * Real.sqrt q + 2 - q⁻¹ := by linarith
  have hstd : Real.sqrt q + 7 / 18 ≤ Real.sqrt q + 1 / 2 - q⁻¹ := by linarith
  have hsymSq := pow_le_pow_left₀ (show 0 ≤ 2 * Real.sqrt q + 17 / 9 by linarith) hsym (2 : ℕ)
  have hstdSq := pow_le_pow_left₀ (show 0 ≤ Real.sqrt q + 7 / 18 by linarith) hstd (2 : ℕ)
  nlinarith [Real.sq_sqrt hq0.le]


set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
theorem three_hub_integer_trace :
    trace ((threeHubGraph 18).adjMatrix ℤ * integerTrial (threeHubGraph 18) shifts weights) =
      45354 := by
  rw [trace_integerTrial]
  decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
theorem three_hub_integer_trace_sq :
    trace (integerTrial (threeHubGraph 18) shifts weights *
      integerTrial (threeHubGraph 18) shifts weights) = 11257705 := by
  rw [trace_integerTrial_sq]
  decide +kernel

theorem three_hub_strict :
    177 < positiveSquareEnergy (threeHubGraph 18) := by
  have hw : ∀ i, 0 ≤ weights i := by
    intro i
    unfold weights
    split_ifs <;> norm_num
  have h := energy_bound_of_scaled_integer_trial (threeHubGraph 18) shifts weights hw
    (L := 256) (by norm_num) (by rw [three_hub_integer_trace, three_hub_integer_trace_sq]; norm_num)
  norm_num at h
  exact h

end ThreeHubEnergy
