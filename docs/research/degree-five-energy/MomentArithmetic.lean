-- SPDX-License-Identifier: CC-BY-4.0
import EnergyTarget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace DegreeFiveEnergy

/-- Cap on the excess of any other codegree once a largest codegree is fixed. -/
def otherCap (d r : ℕ) : ℕ := min (r - 2) (d + 1 - (r + (r + 1) / 2))

def rowBound (d : ℕ) : ℕ :=
  3 * d ^ 2 - 2 * d +
    ((List.range (2 * d / 3 + 1)).filter (3 ≤ ·)).foldl
      (fun best r => max best ((r - 2) * r + (otherCap d r + 2) * (d - r))) 0

/-- (160000n) times the fourth-moment threshold at shift (61/20). -/
def threshold (n : ℕ) : ℕ :=
  35118959 * n ^ 2 + 503884800 - 349872000 * n

def passes (n B : ℕ) : Bool := 160000 * n * B < threshold n

theorem affineTable :
    ((List.range 33).all fun k =>
      32 * (rowBound (k + 5) - 74) ≤ 4539 * k) = true := by decide

theorem largeOrders {n : ℝ} (hn : 126 ≤ n) :
    (74 * n + (4539 / 32) * (n - 12)) * (160000 * n) <
      35118959 * n ^ 2 + 503884800 - 349872000 * n := by
  have hconst :
      35118959 * n ^ 2 + 503884800 - 349872000 * n -
        (74 * n + (4539 / 32) * (n - 12)) * (160000 * n) =
        583959 * (n - 126) ^ 2 + 69625668 * (n - 126) + 5785884 := by ring
  nlinarith [sq_nonneg (n - 126)]

theorem smallOrderTable :
    ((List.range 41).all fun i =>
      let n := i + 15
      (List.range (2 * (n - 2) / 3 - 4)).all fun k =>
        160000 * n * (74 * n * max 1 k + (rowBound (k + 5) - 74) * (n - 12)) <
          threshold n * max 1 k) = true := by decide

def exceptionalProfiles : List (ℕ × List ℕ) :=
  [(75, [37, 36]), (76, [37, 37]), (77, [37, 37, 6]), (108, [37, 37, 37])]

def degreeDeficit (k : ℕ) : ℕ :=
  4539 * k - 32 * (rowBound (k + 5) - 74)

theorem deficitBudget :
    ((List.range 70).all fun i => let n := i + 56
      160000 * n * (2368 * n + 4539 * (n-12) - 7200) < 32 * threshold n) = true := by decide

theorem deficitTable :
    ((List.range 33).all fun k =>
        [0,1,2,30,31,32].contains k || 7200 ≤ degreeDeficit k) = true := by decide

theorem multiplicityTable :
    ([(1,3),(2,2),(30,2),(31,3)].all fun (k,m) => 7200 ≤ m * degreeDeficit k) = true :=
  by decide

def candidateProfile (a b c d e : ℕ) : ℕ × List ℕ :=
  (12 + a + 2 * b + 30 * c + 31 * d + 32 * e,
    List.replicate e 37 ++ List.replicate d 36 ++ List.replicate c 35 ++
      List.replicate b 7 ++ List.replicate a 6)

def checkedProfiles : List (ℕ × List ℕ) :=
  (List.range 3).flatMap fun a => (List.range 2).flatMap fun b =>
    (List.range 2).flatMap fun c => (List.range 3).flatMap fun d =>
      (List.range 4).map (candidateProfile a b c d)

def unresolvedProfiles : List (ℕ × List ℕ) :=
  checkedProfiles.filter fun (n, degrees) =>
    (56 ≤ n ∧ n ≤ 125) && !passes n (74 * (n - degrees.length) + (degrees.map rowBound).sum)

theorem unresolvedProfilesExact :
    unresolvedProfiles = [(76, [37, 37]), (108, [37, 37, 37]),
      (75, [37, 36]), (77, [37, 37, 6])] := by decide

/-- Degree list for the vertices of degree above five, indexed to distinguish ties. -/
def refinedRow (degrees : List ℕ) (i : ℕ) : ℕ :=
  let d := degrees[i]!
  let candidates := (List.range (degrees.length + 1)).filter (· != i)
  let extraBound := candidates.foldl (fun best j =>
    let e := (degrees ++ [5])[j]!
    (List.range (2 * min d e / 3 + 1)).foldl (fun current r =>
      if r < 3 || (r > 3 && 2 * r + 3 * ((r+1)/2) > d+e+(degrees.length-2)) then current
      else
        let otherHigh := ((List.range degrees.length).filter (fun k => k != i && k != j))
        let correction := (otherHigh.map fun k =>
          let b := min (otherCap d r) (2 * degrees[k]! / 3 - 2)
          b * (b-1)).sum
        max current ((r-2)*r + 3*(d-r) + correction)) best) 0
  3*d^2 - 2*d + extraBound

def refinedProfileBound (n : ℕ) (degrees : List ℕ) : ℕ :=
  74*(n-degrees.length)+((List.range degrees.length).map (refinedRow degrees)).sum

theorem exceptionalBounds :
    (exceptionalProfiles.map fun (n, degrees) => refinedProfileBound n degrees) =
      [14070,14364,14550,21300] := by decide

theorem exceptionalTable :
    (exceptionalProfiles.all fun (n, degrees) =>
      passes n (refinedProfileBound n degrees)) = true := by decide

theorem chargedRowsTable :
    ((List.range 33).all fun i => let d := i + 6
      let base := 3*d^2-2*d
      let target := 11*74+1592*(d-5)
      (11*(base+18) ≤ target) &&
      (List.range (2*d/3+1)).all fun r =>
        r<3 ||
          11*(base+(r-2)*r+(otherCap d r+2)*(d-r)+18) ≤
            target+33*(2*r+3*((r+1)/2)-(d+38))) = true := by decide

theorem largeOrders38 {n : ℝ} (hn : 443 ≤ n) :
    (74*n+(1592/11)*(n-12)-36)*(45056*n) <
      9904213*n^2-102001152*n+147197952 := by
  have hconst :
      9904213*n^2-102001152*n+147197952-
        (74*n+(1592/11)*(n-12)-36)*(45056*n) =
        49237*(n-443)^2+21494830*(n-443)+6695629 := by ring
  nlinarith [sq_nonneg (n-443)]

#print axioms chargedRowsTable
#print axioms largeOrders38
#print axioms affineTable
#print axioms largeOrders
#print axioms smallOrderTable
#print axioms deficitBudget
#print axioms deficitTable
#print axioms multiplicityTable
#print axioms unresolvedProfilesExact
#print axioms exceptionalBounds
#print axioms exceptionalTable

end DegreeFiveEnergy
