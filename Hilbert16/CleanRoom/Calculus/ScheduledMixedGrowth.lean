import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCoreGrown
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PositiveDecayAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivChainAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.PositiveFringeSymbolDemands
import Hilbert16.CleanRoom.Calculus.PositiveGrowthFixed
import Hilbert16.CleanRoom.Calculus.PositiveInsideSource
import Hilbert16.CleanRoom.Calculus.PositiveReadFixed
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.RetainedDerivativeChain
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.ScheduledChartInduction
import Hilbert16.CleanRoom.Calculus.ScheduledChartPaid
import Hilbert16.CleanRoom.Calculus.ScheduledEquationReads
import Hilbert16.CleanRoom.Calculus.ScheduledFreeSymbol
import Hilbert16.CleanRoom.Calculus.ScheduledFringeEdge
import Hilbert16.CleanRoom.Calculus.ScheduledInside
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledSymbolEstimates
import Hilbert16.CleanRoom.Calculus.ScheduledWordSelection
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The mixed growth bound when no dependent symbol sees an exceptional mark

Free symbols are bounded independently of the entering cost.
For a dependent symbol the estimate on a path without a preceding
mark has an additive constant in the exponent, common to all
members. The finite calculation chooses that exponent before
choosing the family.
Source: `03-separation.tex:149–172`,
`04-calculus.tex:356–402,561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus
  Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K}
  {near : ℕ → Set (ComplexSpace n)} {order : ℕ} {Y : Fin v → FrameAtom K}
  {hm : 0 < m} {D : PacketData C} {S : RoomComplexPathSupply C D}

set_option maxHeartbeats 3200000 in
theorem symbolGrowthOnRequests_of_freeBeforeMarks (h : FreeBeforeMarks F)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) (positive : C.tree.array.IsPositive) :
    SymbolGrowthOnRequests D S mark (retainedChain hm C D positive) := by
  intro L
  let Dc := retainedChain hm C D positive
  obtain ⟨G, asks, J, U, sideFloor, G0, openU, centreU, estimate⟩ :=
    scheduledSymbolEstimates D hm positive S L
  refine ⟨G, asks, J, U, sideFloor, G0, openU, centreU, ?_⟩
  intro room words c _ _ asked within pays len jet taylor inside side far _
  intro sign j i z band levels w slot l short read α _ known reached pr u hu
  have earlier : l < j := by
    have hl := (List.mem_filter.mp read).2
    simpa only [decide_eq_true_eq, Fin.val_castSucc, Fin.lt_iff_val_lt_val] using hl
  by_cases free : l ∈ range F.freeNode
  · refine ⟨1, Eventually.of_forall fun q => ?_⟩
    rw [one_mul]
    have Z0 := ((c.O.family.test (i q)).geometry.scale_re_positive le_rfl (band q).1.1).le
    exact (freeSymbol_after (retainedWordPacket hm C D w).2 slot free earlier sign pr.val.2
      _ _ u).trans (Real.one_le_exp (mul_nonneg G0 Z0))
  obtain ⟨controls, control⟩ : ∃ K : FamilyControls m, c.A.WithinWindowControls K := within
  have same (q : ℕ) : (c.O.family.test (i q)).path.enteringExceptional j = 1 := by
    have equal := (c.O.same_inputs (i q)).2.2.2.1
    have bound := h.noLoss (control.explicit (i q)) earlier free
    simpa only [FreePath.enteringExceptional, FreePath.exceptional, equal] using bound
  have bound := estimate room words c jet taylor inside side asked pays sign j i z
    (fun q => (band q).1) (fun q => ⟨(band q).2.1, (band q).2.2.1, levels q⟩)
    w slot l (short.trans_le len) read pr.val.2 (mem_fringeSymbolLabels Dc len reached known pr) u (hu.trans len)
  refine ⟨Real.exp G, bound.mono fun q hq => hq.1.trans ?_⟩
  rw [same, mul_add, mul_one, Real.exp_add, mul_comm (Real.exp G)]

theorem ScheduledSourcedChart.inside_of_freeBeforeMarks (H : ScheduledSourcedChart V near order Y)
    (close : UsesPaidContinuations K) (operands : DerivativeRule.PreparedOperands K)
    (hm : 0 < m) (h : FreeBeforeMarks F) (e : Fin v) : H.BoundedMember e :=
  H.inside close operands e hm fun positive => symbolGrowthOnRequests_of_freeBeforeMarks h _ positive

#print axioms symbolGrowthOnRequests_of_freeBeforeMarks
#print axioms ScheduledSourcedChart.inside_of_freeBeforeMarks

end Hilbert16.CleanRoom.Route
