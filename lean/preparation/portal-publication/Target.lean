import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.UnitInterval

def planeDrawing {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (p : Fin n → ℝ × ℝ) (c : Fin n → Fin n → unitInterval → ℝ × ℝ),
    Function.Injective p ∧
    (∀ i j, i < j → G.Adj i j →
      Continuous (c i j) ∧ Function.Injective (c i j) ∧
      c i j 0 = p i ∧ c i j 1 = p j ∧
      ∀ t, t ≠ 0 → t ≠ 1 → ∀ v, c i j t ≠ p v) ∧
    (∀ i j k l, i < j → k < l → G.Adj i j → G.Adj k l →
      ∀ s t, s ≠ 0 → s ≠ 1 → c i j s = c k l t → i = k ∧ j = l)

def edgeMaximalPlanar {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  planeDrawing G ∧ ¬ ∃ H : SimpleGraph (Fin n), G < H ∧ planeDrawing H

open scoped Classical in
noncomputable def positiveSquareEnergy {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  ∑ i : Fin n, (max ((G.isHermitian_adjMatrix ℝ).eigenvalues i) 0) ^ 2

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ), 10 ≤ n → ∀ G : SimpleGraph (Fin n),
    edgeMaximalPlanar G → 3 * (n : ℝ) ≤ positiveSquareEnergy G
