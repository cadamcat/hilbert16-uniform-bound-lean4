import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.ReclockedSmallSlopeBoxes
import Hilbert16.ScalarSubdivision.ActualScalarDefinability
import Hilbert16.ScalarSubdivision.ActualSmallSlopeBoxes
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.ClockChangeAfterScaling
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchInnerField
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedCriticalRadius
import Hilbert16.ScalarSubdivision.PreparedInnerDomains
import Hilbert16.ScalarSubdivision.PreparedPureScales
import Hilbert16.ScalarSubdivision.PreparedSlopeData
import Hilbert16.ScalarSubdivision.PreparedStateScaling
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
import Hilbert16.ScalarSubdivision.StateScaling
/-! # Lower-order inner boxes on actual prepared physical cuts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn PreparedFamily parameterBase)

variable {d a m : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
  {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}

def criticalLeadingSlot_reg (n m : ℕ) : Fin (n + 2 + (5 + m)) :=
  Fin.castAdd (5 + m) ⟨n + 1, by omega⟩

namespace RegularCriticalBranch

theorem preparationData_leading_reg (C : RegularCriticalBranch P B n θ)
    (earlier : Fin m → Space (a + 1) → ℝ) (q : Space (a + 1)) :
    C.preparationData earlier (criticalLeadingSlot_reg n m) q = C.coefficient (n + 1) q := by
  simp only [preparationData, criticalLeadingSlot_reg, Fin.append_left]

theorem preparedLeading_definable_reg (C : RegularCriticalBranch P B n θ)
    (earlier : Fin m → Space (a + 1) → ℝ) {V : Set (Space (a + 1))}
    (hV : V ⊆ C.center.base) (hdef : GloballySubanalytic V) :
    GloballySubanalyticOn V (C.preparationData earlier (criticalLeadingSlot_reg n m)) := by
  apply globallySubanalyticOn_eqOn
    (globallySubanalyticOn_mono (C.coefficient_definable (n + 1)) hdef hV)
  intro q _
  exact (C.preparationData_leading_reg earlier q).symm

theorem preparedLeading_nonzero_reg (C : RegularCriticalBranch P B n θ)
    (earlier : Fin m → Space (a + 1) → ℝ) {V : Set (Space (a + 1))}
    (hV : V ⊆ C.center.base) :
    ∀ q ∈ V, C.preparationData earlier (criticalLeadingSlot_reg n m) q ≠ 0 := by
  intro q hq
  rw [C.preparationData_leading_reg earlier]
  exact C.coefficient_leading_ne_zero (hV hq)

def preparedInnerChild_reg (C : RegularCriticalBranch P B n θ)
    (earlier : Fin m → Space (a + 1) → ℝ) {V : Set (Space (a + 1))}
    (hV : V ⊆ C.center.base) (hdef : GloballySubanalytic V)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V (C.preparationData earlier))
    (hne : ∀ p ∈ parameterBase V, Q.coefficient (radiusIndex n m) p ≠ 0)
    (δ α H : ℝ) : ScalarIdentityPiece A :=
  preparedInnerPiece C.positiveCenterPiece hdef hopen Q (radiusIndex n m) hne
    (criticalLeadingSlot_reg n m) n (C.preparedLeading_definable_reg earlier hV hdef)
    (C.preparedLeading_nonzero_reg earlier hV) δ α H

/-- The prepared scale and exact new-clock slope test define an actual
open physical child carrying a lower-order uniform box. All constants
precede the cell, its preparation and the final restrictions.
Source: 09-subdivision.tex:461–510. -/
theorem exists_preparedSmallSlopeInnerBox_reg (C : RegularCriticalBranch P B n θ) (hn : 0 < n)
    {K H : ℝ} (hK : 1 ≤ K) (hH : 0 < H) :
    ∃ δ α : ℝ, 0 < δ ∧ 0 < α ∧
      ∀ (earlier : Fin m → Space (a + 1) → ℝ) (V : Set (Space (a + 1)))
        (hV : V ⊆ C.center.base) (hdef : GloballySubanalytic V)
        (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
        (Q : PreparedFamily V (C.preparationData earlier))
        (hne : ∀ p ∈ parameterBase V, Q.coefficient (radiusIndex n m) p ≠ 0),
        (∀ q ∈ V,
          K⁻¹ * PreparedFamily.pureRepresentative Q (radiusIndex n m) q ≤ C.radius q ∧
            C.radius q ≤ K * PreparedFamily.pureRepresentative Q (radiusIndex n m) q) →
        ∃ R : UniformBoxForm (C.preparedInnerChild_reg earlier hV hdef hopen Q hne δ α H),
          R.order = n ∧ R.radius = H := by
  obtain ⟨δ, α, hδ, hα, hbox⟩ := C.exists_reclockedSmallSlopeInnerBox_reg hn hK hH
  refine ⟨δ, α, hδ, hα, ?_⟩
  intro earlier V hV hdef hopen Q hne hcompare
  let s := C.preparedRadiusScale earlier Q
  let D := preparedInnerScalingDomain C.positiveCenterPiece hdef hopen Q (radiusIndex n m) hne
    (criticalLeadingSlot_reg n m) n (C.preparedLeading_definable_reg earlier hV hdef)
    (C.preparedLeading_nonzero_reg earlier hV) δ α H
  let E := preparedClockDomain C.positiveCenterPiece hdef hopen Q
  have hfun : (fun p τ => s (Fin.snoc p τ)) = PreparedFamily.clockScale Q (radiusIndex n m) := by
    funext p τ
    simp only [s, preparedRadiusScale, Fin.init_snoc, Fin.snoc_last]
  have hchoice := hbox s
  rw [hfun] at hchoice
  apply hchoice D Q.center Q.side Q.sideSign E (fun _ hx => hx.1)
  intro x hx
  let q := clockBasePoint P x
  have hq : q ∈ V := by
    simpa only [C.positiveCenterPiece_clockBasePoint] using hx.1.2
  have hsval : s q = preparedScaleValue C.positiveCenterPiece Q (radiusIndex n m) x := by
    simp only [s, q, preparedRadiusScale, preparedScaleValue, clockBasePoint_eq,
      C.positiveCenterPiece_coordinate, Fin.init_snoc, Fin.snoc_last]
  have hs : 0 < s q := by rw [hsval]; exact hx.2.1
  have hsδ : s q ≤ δ := by rw [hsval]; exact hx.2.2.1.le
  have hb := hcompare q hq
  rw [← C.preparedRadiusScale_eq earlier Q hq] at hb
  have hradius : 0 < C.radius q :=
    (mul_pos (inv_pos.mpr (zero_lt_one.trans_le hK)) hs).trans_le hb.1
  have hlead : preparedEulerLeading C.positiveCenterPiece Q (radiusIndex n m)
      (criticalLeadingSlot_reg n m) n x =
      ((q (Fin.last a) - Q.center (Fin.init q)) / q (Fin.last a)) * C.innerLeading q 1 (s q) := by
    simp only [preparedEulerLeading, C.preparationData_leading_reg earlier,
      C.positiveCenterPiece_clockBasePoint, ← hsval, innerLeading, one_mul]
    simp only [preparedEulerMultiplier, q, clockBasePoint_eq, C.positiveCenterPiece_coordinate,
      Fin.init_snoc, Fin.snoc_last]
    ring
  have hslope : |innerScalingSlope s q / C.innerLeading q 1 (s q)| ≤ α := by
    rw [C.preparedRadiusScale_slope_ratio earlier hV Q hne hq, ← hlead]
    exact hx.2.2.2.1.le
  exact ⟨hs, hsδ, hradius, hb, hslope, hx.2.2.2.2⟩

end RegularCriticalBranch

#print axioms RegularCriticalBranch.preparationData_leading_reg
#print axioms RegularCriticalBranch.preparedLeading_definable_reg
#print axioms RegularCriticalBranch.preparedLeading_nonzero_reg
#print axioms RegularCriticalBranch.preparedInnerChild_reg
#print axioms RegularCriticalBranch.exists_preparedSmallSlopeInnerBox_reg

end Hilbert16.ScalarSubdivision
