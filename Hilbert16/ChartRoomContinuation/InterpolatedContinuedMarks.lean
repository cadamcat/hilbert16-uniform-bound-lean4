import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.ContinuedChartMark
import Hilbert16.ChartRoomContinuation.InterpolatedMemberChartRange
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.LeftCompleteReferences
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
/-! # One continued mark for every interpolated chart room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
  Hilbert16.InversePackets.DatumEstimates

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
  {R : PacketRequest m n k b} {t : PacketTest F n b R}

/-- The actual interpolant's width-one strip gives the first inverse's
parameter bound even in the root band. Thus every selected point in any
band admits the one continued mark of the interpolated path.
Source: `02-flags.tex:288–364`, `04-calculus.tex:141–158,745–817`. -/
theorem InterpolatedMember.continuedMark_on_room (I : InterpolatedMember E t)
    (rules : FollowsFreeRules t.path) {sign : Bool} {j : Fin m} {z : ℂ}
    (inside : z ∈ (t.geometry.room sign j).domain) (logs : ChartLogRegion t.path j z) :
    t.input z ∈ flagLogDomain E (some t.path) ∧
      flagFreeLog (some t.path) (t.input z) = t.path.freeLog z := by
  obtain ⟨l, equal, formula⟩ := followsFreeRules_smallest_global t.path rules
  have index : pathSmallestFree t.path = l :=
    F.freeNode.injective ((freeNode_pathSmallestFree t.path).trans equal.symm)
  have hsmall : t.path.freeLog z (pathSmallestFree t.path) = Complex.exp z := by
    rw [index, formula]
  have angle : |z.im| < Real.pi / 2 := by
    have inFormula := t.geometry.domain_inside sign j inside
    rw [I.determination sign j] at inFormula
    have strip := inFormula.2.1
    rw [I.formula.domain, I.strip_width] at strip
    exact (show |z.im| < 1 from strip).trans (by linarith [Real.pi_gt_three])
  have smallest : |(Complex.exp z).im| < Real.pi := by
    by_cases root : j.val = 0
    · simpa only [hsmall] using logs.1 root (pathSmallestFree t.path)
    · exact (logs.2 root).2
  obtain ⟨freeDomain, value⟩ :=
    continuedFreeMark_at_chartInput t.path t.ordinary.value (t.geometry.path_domain sign j inside)
      hsmall angle smallest
  have range := (I.room_subset_chartFramePreimage sign j inside).2
  refine ⟨⟨freeDomain, ?_⟩, value⟩
  change complexOrdinaryPart (t.input z) ∈ E.domain
  rw [show complexOrdinaryPart (t.input z) = t.ordinary.value z from
    complexOrdinaryPart_chartInput t.path t.ordinary.value z]
  exact range

#print axioms InterpolatedMember.continuedMark_on_room

end Hilbert16.FramePolynomial.ChartRoomAssembly
