import ThreeHubEnergy
import ThreeHubMoments

open Matrix ThreeHubEnergy

namespace ThreeHubEnergy

private abbrev A := (threeHubGraph 18).adjMatrix ℝ
private abbrev Z := (threeHubGraph 18).adjMatrix ℤ

private theorem Z_map : Z.map (Int.castRingHom ℝ) = A := by
  ext i j
  simp only [Matrix.map_apply, SimpleGraph.adjMatrix_apply]
  split <;> norm_num

private theorem real_moments :
    trace A = 0 ∧ trace (A * A) = 342 ∧ trace ((A * A) * A) = 1014 ∧
      trace ((A * A) * (A * A)) = 17826 := by
  have h2 : (Int.castRingHom ℝ) (trace (Z * Z)) = 342 := by
    have he : trace (Z * Z) = 342 := moments_three_hub.1
    rw [he]
    norm_num
  have h3 : (Int.castRingHom ℝ) (trace ((Z * Z) * Z)) = 1014 := by
    have he : trace ((Z * Z) * Z) = 1014 := moments_three_hub.2.1
    rw [he]
    norm_num
  have h4 : (Int.castRingHom ℝ) (trace ((Z * Z) * (Z * Z))) = 17826 := by
    have he : trace ((Z * Z) * (Z * Z)) = 17826 := moments_three_hub.2.2
    rw [he]
    norm_num
  simp only [AddMonoidHom.map_trace, Matrix.map_mul, Z_map] at h2 h3 h4
  exact ⟨by simp [trace], h2, h3, h4⟩

/-- No scalar shift and scalar multiplier attain the conjectured bound on
this same adjacency matrix. -/
theorem three_hub_scalar_trial_fails (t c : ℝ) :
    let S := A + t • (1 : Matrix (Fin 59) (Fin 59) ℝ)
    let K := c • (S * S)
    2 * trace (A * K) - trace (K * K) < 177 := by
  obtain ⟨hm1, hm2, hm3, hm4⟩ := real_moments
  have hm4a : trace (A * A * A * A) = 17826 := by simpa only [← Matrix.mul_assoc] using hm4
  dsimp only
  have htr1 : trace (A * (c • ((A + t • 1) * (A + t • 1)))) =
      c * (1014 + 684 * t) := by
    simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, trace_add, trace_smul, smul_eq_mul,
      ← Matrix.mul_assoc, hm1, hm2, hm3]
    ring
  have htr2 : trace
      ((c • ((A + t • 1) * (A + t • 1))) * (c • ((A + t • 1) * (A + t • 1)))) =
      c ^ 2 * (17826 + 4056 * t + 2052 * t ^ 2 + 59 * t ^ 4) := by
    simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, smul_smul, trace_add, trace_smul, smul_eq_mul,
      ← Matrix.mul_assoc, hm1, hm2, hm3, hm4a, trace_one, Fintype.card_fin]
    ring
  rw [htr1, htr2]
  convert scalar_objective_fails t c using 1
  ring

end ThreeHubEnergy
