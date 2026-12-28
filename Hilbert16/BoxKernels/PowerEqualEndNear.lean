import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.GermChartGap
import Hilbert16.BoxKernels.LogPassage
import Hilbert16.BoxKernels.PowerEqualEndCover
import Hilbert16.BoxKernels.PowerTransferGap
/-!
# Equal-end thickening of a clock-power argument

Replacing the finish logarithm by the start logarithm moves a packed
clock-power argument by the absolute gap of those logarithms in the supremum
metric. A strictly smaller gap places the original argument in the thickening
of any set that contains the equal-end packing.
Source: 10-terminal.tex:180–195.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Metric

variable {r : ℕ}

/-- Clock-power argument with the finish logarithm replaced by the start
logarithm. The coefficient block, the amplitude, and the chart state stay
fixed. -/
def powerEqualEndProjection (q : Space (r + 4)) : Space (r + 4) :=
  Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
    (passageCoeff (Fin.init q)) (passageSlope (Fin.init q)))
    (passageStart (Fin.init q))) (passageStart (Fin.init q)))
    (q (Fin.last (r + 3)))

theorem powerEqualEndProjection_equal (q : Space (r + 4)) :
    passageFinish (Fin.init (powerEqualEndProjection q)) =
      passageStart (Fin.init (powerEqualEndProjection q)) := by
  simp [powerEqualEndProjection]

theorem passageStart_powerEqualEndProjection (q : Space (r + 4)) :
    passageStart (Fin.init (powerEqualEndProjection q)) =
      passageStart (Fin.init q) := by
  simp [powerEqualEndProjection]

/-- The supremum distance to the equal-end packing is the absolute gap of the
two endpoint logarithms. -/
theorem dist_powerEqualEndProjection (q : Space (r + 4)) :
    dist q (powerEqualEndProjection q) =
      |passageFinish (Fin.init q) - passageStart (Fin.init q)| := by
  let c : Space r := passageCoeff (Fin.init q)
  let b : ℝ := passageSlope (Fin.init q)
  let u : ℝ := passageStart (Fin.init q)
  let v : ℝ := passageFinish (Fin.init q)
  let z0 : ℝ := q (Fin.last (r + 3))
  let base : Space (r + 2) := Fin.snoc (Fin.snoc c b) u
  have hq : q = Fin.snoc (Fin.snoc base v) z0 := by
    simpa [base, c, b, u, v, z0] using powerArgument_eq_passage q
  have hz : powerEqualEndProjection q = Fin.snoc (Fin.snoc base u) z0 := by
    simp [powerEqualEndProjection, base, c, b, u, z0]
  by_cases hvu : v = u
  · have hsnoc : (Fin.snoc (Fin.snoc base v) z0 : Space (r + 4)) =
        Fin.snoc (Fin.snoc base u) z0 := by
      rw [hvu]
    have hsame : q = powerEqualEndProjection q := (hq.trans hsnoc).trans hz.symm
    rw [(congrArg (dist q) hsame).symm, dist_self]
    change 0 = |v - u|
    rw [hvu, sub_self, abs_zero]
  · have hpos : 0 < |v - u| := abs_pos.mpr (sub_ne_zero.mpr hvu)
    have hdist : dist q (powerEqualEndProjection q) =
        dist (Fin.snoc (Fin.snoc base v) z0) (Fin.snoc (Fin.snoc base u) z0) :=
      congrArg₂ dist hq hz
    rw [hdist, dist_pi_eq_iff hpos]
    refine ⟨?_, ?_⟩
    · refine ⟨(Fin.last (r + 2)).castSucc, ?_⟩
      rw [Real.dist_eq]
      have hv' : ((Fin.snoc (Fin.snoc base v) z0 : Space (r + 4))
          ((Fin.last (r + 2)).castSucc)) = v := by
        simp
      have hu' : ((Fin.snoc (Fin.snoc base u) z0 : Space (r + 4))
          ((Fin.last (r + 2)).castSucc)) = u := by
        simp
      rw [hv', hu']
    · intro i
      rw [Real.dist_eq]
      refine Fin.lastCases ?_ (fun i3 => ?_) i
      · simp
      · refine Fin.lastCases ?_ (fun _i2 => ?_) i3
        · simp
        · simp

/-- A clock-power argument whose equal-end packing lies in a set, and whose
endpoint logarithms differ by less than `δ`, lies in the `δ`-thickening. -/
theorem powerArgument_mem_equal_end_thickening (q : Space (r + 4))
    (equalEndSet : Set (Space (r + 4))) (δ : ℝ)
    (hmem : powerEqualEndProjection q ∈ equalEndSet)
    (hgap : |passageFinish (Fin.init q) - passageStart (Fin.init q)| < δ) :
    q ∈ thickening δ equalEndSet := by
  rw [mem_thickening_iff]
  refine ⟨powerEqualEndProjection q, hmem, ?_⟩
  rw [dist_powerEqualEndProjection]
  exact hgap

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem endpointPowerArgument_log_gap {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a) (y : Space 4) :
    |passageFinish (Fin.init (endpointPowerArgument N p y)) -
        passageStart (Fin.init (endpointPowerArgument N p y))| =
      |Real.log (endpointChartClock (P := P) p rightEndpoint y) -
        Real.log (endpointChartClock (P := P) p leftEndpoint y)| := by
  simp [endpointPowerArgument]

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.powerEqualEndProjection_equal
#print axioms Hilbert16.BoxKernels.passageStart_powerEqualEndProjection
#print axioms Hilbert16.BoxKernels.dist_powerEqualEndProjection
#print axioms Hilbert16.BoxKernels.powerArgument_mem_equal_end_thickening
#print axioms Hilbert16.BoxKernels.endpointPowerArgument_log_gap
