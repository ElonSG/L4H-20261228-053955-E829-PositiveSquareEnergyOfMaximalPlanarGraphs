-- SPDX-License-Identifier: CC-BY-4.0
import EnergyTarget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace DegreeFiveEnergy

open Matrix

private theorem trace_pow_eq_spectral_moment {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (k : ℕ) :
    trace (A ^ k) = ∑ i, hA.eigenvalues i ^ k := by
  have h := congrArg (fun (M : Matrix (Fin n) (Fin n) ℝ) => M ^ k) hA.spectral_theorem
  rw [← map_pow, Unitary.conjStarAlgAut_apply] at h
  rw [h, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
  simp [Matrix.diagonal_pow, RCLike.ofReal_real_eq_id]

private theorem trace_adjacency_zero {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : trace (G.adjMatrix ℝ) = 0 := by
  simp [Matrix.trace, SimpleGraph.adjMatrix_apply]

private theorem scalarObjective (x z : ℝ) (hz : 0 ≤ z) :
    2*x*z-z^2 ≤ (max x 0)^2 := by
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hx hz, sq_nonneg z]
  · rw [max_eq_left hx]
    nlinarith [sq_nonneg (x-z)]

/-- The shifted-square certificate, interpreted against the frozen energy. -/
theorem shiftedMomentCertificate {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u c : ℝ) (hc : 0 ≤ c) :
    2*c*(trace ((G.adjMatrix ℝ)^3) + 2*u*trace ((G.adjMatrix ℝ)^2)) -
      c^2*(trace ((G.adjMatrix ℝ)^4) + 4*u*trace ((G.adjMatrix ℝ)^3) +
        6*u^2*trace ((G.adjMatrix ℝ)^2) + u^4*(n : ℝ)) ≤ positiveSquareEnergy G := by
  let energy (dec : DecidableRel G.Adj) : ℝ :=
    letI : DecidableRel G.Adj := dec
    ∑ i, max ((G.isHermitian_adjMatrix ℝ).eigenvalues i) 0 ^ 2
  have henergy : energy (inferInstance : DecidableRel G.Adj) = positiveSquareEnergy G :=
    congrArg energy (Subsingleton.elim (inferInstance : DecidableRel G.Adj) (Classical.decRel G.Adj))
  let a := (G.isHermitian_adjMatrix ℝ).eigenvalues
  have hzero : ∑ i, a i = 0 := by
    simpa [a, trace_adjacency_zero] using (trace_pow_eq_spectral_moment (G.isHermitian_adjMatrix ℝ) 1).symm
  rw [← henergy]
  change _ ≤ ∑ i, (max (a i) 0)^2
  rw [trace_pow_eq_spectral_moment (G.isHermitian_adjMatrix ℝ) 2,
      trace_pow_eq_spectral_moment (G.isHermitian_adjMatrix ℝ) 3,
      trace_pow_eq_spectral_moment (G.isHermitian_adjMatrix ℝ) 4]
  change 2*c*((∑ i, a i^3)+2*u*(∑ i,a i^2)) -
      c^2*((∑ i,a i^4)+4*u*(∑ i,a i^3)+6*u^2*(∑ i,a i^2)+u^4*(n:ℝ))
       ≤ ∑ i, (max (a i) 0)^2
  have hpoint : ∀ i, 2*a i*(c*(a i+u)^2)-(c*(a i+u)^2)^2 ≤ (max (a i) 0)^2 :=
    fun i => scalarObjective (a i) _ (mul_nonneg hc (sq_nonneg _))
  have hpoly (i : Fin n) :
      2*a i*(c*(a i+u)^2)-(c*(a i+u)^2)^2 =
        2*c*(a i^3) + (4*c*u-6*c^2*u^2)*(a i^2) +
          (2*c*u^2-4*c^2*u^3)*(a i) - (c^2*(a i^4)+4*c^2*u*(a i^3)+c^2*u^4) := by ring
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
  simp_rw [hpoly, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  simp only [hzero, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  convert hsum using 1; ring

private theorem trace_fourth_denominator_nonnegative {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : ℝ)
    (hthird : trace ((G.adjMatrix ℝ)^3) = 2 * trace ((G.adjMatrix ℝ)^2)) :
    0 ≤ trace ((G.adjMatrix ℝ)^4) + (8*u+6*u^2)*trace ((G.adjMatrix ℝ)^2) +
      u^4*(n : ℝ) := by
  let a := (G.isHermitian_adjMatrix ℝ).eigenvalues
  have hzero : ∑ i, a i = 0 := by
    simpa [a, trace_adjacency_zero] using (trace_pow_eq_spectral_moment (G.isHermitian_adjMatrix ℝ) 1).symm
  have hfour : (∑ i, (a i+u)^4) = trace ((G.adjMatrix ℝ)^4) +
      (8*u+6*u^2)*trace ((G.adjMatrix ℝ)^2) + u^4*(n : ℝ) := by
    have hint (i : Fin n) :
      (a i+u)^4 = a i^4 + 4*u*(a i^3) + 6*u^2*(a i^2) + 4*u^3*(a i) + u^4 := by ring
    rw [show (∑ i, (a i+u)^4) =
      ∑ i, (a i^4 + 4*u*(a i^3) + 6*u^2*(a i^2) + 4*u^3*(a i) + u^4) by
      exact Finset.sum_congr rfl (fun i _ => hint i)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hzero, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (∑ i, a i^2) = trace ((G.adjMatrix ℝ)^2) from
      (trace_pow_eq_spectral_moment (G.isHermitian_adjMatrix ℝ) 2).symm,
      show (∑ i, a i^3) = trace ((G.adjMatrix ℝ)^3) from
      (trace_pow_eq_spectral_moment (G.isHermitian_adjMatrix ℝ) 3).symm,
      show (∑ i, a i^4) = trace ((G.adjMatrix ℝ)^4) from
      (trace_pow_eq_spectral_moment (G.isHermitian_adjMatrix ℝ) 4).symm, hthird]
    ring
  rw [← hfour]
  exact Finset.sum_nonneg (fun i _ => by positivity)

/-- Convert an upper bound on the fourth trace into the strict frozen inequality. -/
theorem energy_of_fourth_trace {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 3 ≤ n) {u B : ℝ} (hu : 0 ≤ u)
    (hsecond : trace ((G.adjMatrix ℝ)^2) = 6*(n : ℝ)-12)
    (hthird : trace ((G.adjMatrix ℝ)^3) = 2*trace ((G.adjMatrix ℝ)^2))
    (hfourth : trace ((G.adjMatrix ℝ)^4) ≤ B)
    (hcert : ((2+2*u)*(6*(n:ℝ)-12))^2 >
      3*(n:ℝ)*(B+(8*u+6*u^2)*(6*(n:ℝ)-12)+u^4*(n:ℝ))) :
    3*(n:ℝ) < positiveSquareEnergy G := by
  let M := 6*(n:ℝ)-12
  let N := (2+2*u)*M
  let D := B+(8*u+6*u^2)*M+u^4*(n:ℝ)
  have hnr : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hN : 0 < N := mul_pos (by linarith) (by dsimp [M]; linarith)
  have hD₀ := trace_fourth_denominator_nonnegative G u hthird
  rw [hsecond] at hD₀
  have hD : 0 ≤ D := by dsimp [D, M]; linarith
  by_cases hd : D = 0
  · let c := (3*(n:ℝ)+1)/N
    have hc : 0 ≤ c := div_nonneg (by linarith) hN.le
    have henergy := shiftedMomentCertificate G u c hc
    rw [hthird, hsecond] at henergy
    have hmain : trace ((G.adjMatrix ℝ)^4) +
      (8*u+6*u^2)*M+u^4*(n:ℝ) ≤ 0 := by
      dsimp [D] at hd
      linarith
    have hmain' := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hmain
    have heq : c*N = 3*(n:ℝ)+1 := div_mul_cancel₀ _ hN.ne'
    dsimp [N, M] at heq hmain'
    nlinarith only [henergy, heq, hmain', hnr]
  · have hd' := lt_of_le_of_ne hD (Ne.symm hd)
    let c := N / D
    have hc : 0 ≤ c := div_nonneg hN.le hD
    have henergy := shiftedMomentCertificate G u c hc
    rw [hthird, hsecond] at henergy
    have hincr := mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hfourth)
    have hbound : 2*c*N-c^2*D ≤ positiveSquareEnergy G := by
      dsimp [N, M, D]
      nlinarith only [henergy, hincr]
    have hcalc : 2*c*N-c^2*D = N^2 / D := by
      dsimp only [c]
      field_simp
      ring
    rw [hcalc] at hbound
    exact ((lt_div_iff₀ hd').mpr hcert).trans_le hbound

theorem energy_of_threshold61 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 3 ≤ n) {B : ℝ} (hsecond : trace ((G.adjMatrix ℝ)^2) = 6*(n:ℝ)-12)
    (hthird : trace ((G.adjMatrix ℝ)^3) = 2*trace ((G.adjMatrix ℝ)^2))
    (hfourth : trace ((G.adjMatrix ℝ)^4) ≤ B)
    (hpoly : B*(160000*(n:ℝ)) < 35118959*(n:ℝ)^2-349872000*(n:ℝ)+503884800) :
    3*(n:ℝ) < positiveSquareEnergy G := by
  apply energy_of_fourth_trace G hn (by norm_num : (0:ℝ) ≤ 61/20) hsecond hthird hfourth
  let u : ℝ := 61/20
  let m : ℝ := 6*(n:ℝ)-12
  let gap : ℝ := ((2+2*u)*m)^2 - 3*(n:ℝ)*(B+(8*u+6*u^2)*m+u^4*(n:ℝ))
  have h : (160000/3)*gap =
      35118959*(n:ℝ)^2-349872000*(n:ℝ)+503884800-B*(160000*(n:ℝ)) := by
    dsimp [gap, u, m]
    ring
  have hpos : 0 < gap := by linarith only [h, hpoly]
  exact sub_pos.mp hpos

theorem energy_of_threshold25 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 3 ≤ n) {B : ℝ} (hsecond : trace ((G.adjMatrix ℝ)^2) = 6*(n:ℝ)-12)
    (hthird : trace ((G.adjMatrix ℝ)^3) = 2*trace ((G.adjMatrix ℝ)^2))
    (hfourth : trace ((G.adjMatrix ℝ)^4) ≤ B)
    (hpoly : B*(45056*(n:ℝ)) < 9904213*(n:ℝ)^2-102001152*(n:ℝ)+147197952) :
    3*(n:ℝ) < positiveSquareEnergy G := by
  apply energy_of_fourth_trace G hn (by norm_num : (0:ℝ) ≤ 25/8) hsecond hthird hfourth
  let u : ℝ := 25/8
  let m : ℝ := 6*(n:ℝ)-12
  let gap : ℝ := ((2+2*u)*m)^2 - 3*(n:ℝ)*(B+(8*u+6*u^2)*m+u^4*(n:ℝ))
  have h : (45056/3)*gap =
      9904213*(n:ℝ)^2-102001152*(n:ℝ)+147197952-B*(45056*(n:ℝ)) := by
    dsimp [gap, u, m]
    ring
  have hpos : 0 < gap := by linarith only [h, hpoly]
  exact sub_pos.mp hpos

#print axioms energy_of_threshold61
#print axioms energy_of_threshold25
#print axioms shiftedMomentCertificate
#print axioms energy_of_fourth_trace

end DegreeFiveEnergy
