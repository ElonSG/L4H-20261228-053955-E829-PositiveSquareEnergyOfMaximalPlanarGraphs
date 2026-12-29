import ThreeHubEnergy

open Matrix ThreeHubEnergy

private def A := (threeHubGraph 18).adjMatrix ℤ

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
theorem moments_three_hub :
    trace (A * A) = 342 ∧ trace ((A * A) * A) = 1014 ∧
      trace ((A * A) * (A * A)) = 17826 := by decide +kernel

theorem max_degree_three_hub :
    (threeHubGraph 18).degree 0 = 40 ∧ ∀ i, (threeHubGraph 18).degree i ≤ 40 := by decide
