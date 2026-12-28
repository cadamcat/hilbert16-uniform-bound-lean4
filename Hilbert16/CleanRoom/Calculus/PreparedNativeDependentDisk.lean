import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.CleanRoom.Calculus.PreparedDependentLogDisk
/-! # The prepared disks of actual dependent logarithms and gaps -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Metric Set Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Two dependent logarithms on the same determination give the
difference of their affine rows, with the background difference
read at the same complex point. Source: `02-flags.tex:409–424,495–505`. -/
theorem BandDetermination.dependentGap_eq_affine (D : BandDetermination P)
    {i j : Fin m} (iDependent : i ∉ range F.freeNode) (jDependent : j ∉ range F.freeNode)
    {z : ℂ} (hit : z ∈ D.domain) :
    D.logarithm i z - D.logarithm j z =
      (∑ l, ((F.coefficient i l - F.coefficient j l : ℝ) : ℂ) * Complex.exp (D.logarithm l z)) +
        (D.background z i - D.background z j) := by
  rw [D.dependency_identity z hit i iDependent, D.dependency_identity z hit j jDependent]
  simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
  ring

/-- On the reserved native disk the norm bound of the affine row
bounds the actual dependent logarithm.
Source: `02-flags.tex:409–424,508–518`. -/
theorem BandDetermination.dependentRow_bound_on_preparedDisk (D : BandDetermination P)
    {i c : Fin m} (child : LeadingChild F i c) {u C : ℝ} (Cnonnegative : 0 ≤ C)
    (valueLarge : 1 ≤ P.referenceLog i u) (past : P.start < u) (realHit : (u : ℂ) ∈ D.domain)
    (realBackground : ∀ l, D.background u l = (P.referenceBackground u l : ℂ))
    (ordering : ∀ l, c ≤ l → 1 ≤ P.referenceLog l u ∧ P.referenceLog l u ≤ P.referenceLog c u)
    (leadingValue : F.coefficient i c * P.scale c u / 4 ≤ P.referenceLog i u) (power : ℕ)
    (cutoff : 2 * (1 + C) * (1 + |Real.log (F.coefficient i c / 4)|) ^ (power + 1) ≤
      1 + Real.log (P.referenceLog i u))
    (analytic : ∀ l, c ≤ l → AnalyticOnNhd ℂ (D.logarithm l)
      (closedBall (u : ℂ) (1 / (1 + Real.log (P.referenceLog l u)) ^ power)))
    (laterBounds : ∀ l, c ≤ l → ∀ w ∈ closedBall (u : ℂ) (1 / (1 + Real.log (P.referenceLog l u)) ^ power),
      ‖D.logarithm l w‖ ≤ C * P.referenceLog l u)
    (room : closedBall (u : ℂ) (1 / (1 + Real.log (P.referenceLog i u)) ^ (power + 2)) ⊆ D.domain)
    (boundedBackground : ∀ z ∈ closedBall (u : ℂ) (1 / (1 + Real.log (P.referenceLog i u)) ^ (power + 2)),
      ‖D.background z i‖ ≤ P.referenceLog i u) :
    ∀ z ∈ closedBall (u : ℂ) (1 / (1 + Real.log (P.referenceLog i u)) ^ (power + 2)),
      ‖D.logarithm i z‖ ≤
        (1 + 4 * Real.exp 1 * (∑ l, |F.coefficient i l|) / F.coefficient i c) * P.referenceLog i u := by
  intro z hz
  rw [D.dependency_identity z (room hz) i child.1]
  exact BandDetermination.affineLog_bound_on_preparedDisk D (F.coefficient i) (fun w => D.background w i)
    c child.2.2.1 Cnonnegative valueLarge past realHit realBackground child.2.2.2 ordering leadingValue power
    cutoff analytic laterBounds boundedBackground z hz

/-- A signed dependent gap has its own prepared disk and norm bound.
The first nonzero coefficient is that of the signed difference.
Source: `02-flags.tex:409–424,495–518`. -/
theorem BandDetermination.dependentGap_bound_on_preparedDisk (D : BandDetermination P)
    {i j c : Fin m} (iDependent : i ∉ range F.freeNode) (jDependent : j ∉ range F.freeNode)
    {u C : ℝ} (Cnonnegative : 0 ≤ C)
    (past : P.start < u) (realHit : (u : ℂ) ∈ D.domain)
    (realBackground : ∀ l, D.background u l = (P.referenceBackground u l : ℂ))
    (ordering : ∀ l, c ≤ l → 1 ≤ P.referenceLog l u ∧ P.referenceLog l u ≤ P.referenceLog c u)
    (positive : 0 < F.coefficient i c - F.coefficient j c)
    (removed : ∀ l, l < c → F.coefficient i l - F.coefficient j l = 0)
    (power : ℕ)
    (analytic : ∀ l, c ≤ l → AnalyticOnNhd ℂ (D.logarithm l)
      (closedBall (u : ℂ) (1 / (1 + Real.log (P.referenceLog l u)) ^ power)))
    (laterBounds : ∀ l, c ≤ l → ∀ w ∈ closedBall (u : ℂ) (1 / (1 + Real.log (P.referenceLog l u)) ^ power),
      ‖D.logarithm l w‖ ≤ C * P.referenceLog l u) :
    let a := F.coefficient i c - F.coefficient j c
    let gap := P.referenceLog i u - P.referenceLog j u
    let E := closedBall (u : ℂ) (1 / (1 + Real.log gap) ^ (power + 2))
    1 ≤ gap → a * P.scale c u / 4 ≤ gap →
      2 * (1 + C) * (1 + |Real.log (a / 4)|) ^ (power + 1) ≤ 1 + Real.log gap →
      E ⊆ D.domain → (∀ z ∈ E, ‖D.background z i - D.background z j‖ ≤ gap) →
      ∀ z ∈ E,
        ‖D.logarithm i z - D.logarithm j z‖ ≤
          (1 + 4 * Real.exp 1 * (∑ l, |F.coefficient i l - F.coefficient j l|) / a) * gap := by
  intro a gap E gapLarge leading cutoff room boundedBackground z hz
  rw [BandDetermination.dependentGap_eq_affine D iDependent jDependent (room hz)]
  exact BandDetermination.affineLog_bound_on_preparedDisk D (fun l => F.coefficient i l - F.coefficient j l)
    (fun w => D.background w i - D.background w j) c positive Cnonnegative gapLarge past realHit realBackground
    removed ordering leading power cutoff analytic laterBounds boundedBackground z hz

#print axioms BandDetermination.dependentGap_eq_affine
#print axioms BandDetermination.dependentRow_bound_on_preparedDisk
#print axioms BandDetermination.dependentGap_bound_on_preparedDisk

end Hilbert16.CleanRoom
