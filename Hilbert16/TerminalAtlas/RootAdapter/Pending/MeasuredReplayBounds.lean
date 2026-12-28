import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.NumericalChartFrameControl
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartLeaf
import Hilbert16.CleanRoom.Calculus.DispersalChartLeaf
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledReadyChart
import Hilbert16.CleanRoom.Calculus.ScheduledSweptOwnExtension
import Hilbert16.CleanRoom.Calculus.ScheduledSweptOwnReply
import Hilbert16.CleanRoom.Calculus.ShrinkChartPlans
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawOwnMember
import Hilbert16.CleanRoom.WeightedCurves.SweptOwnPlans
import Hilbert16.CleanRoom.WeightedCurves.SweptPlanRealFunction
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.RawPackets.ChartDispersalPrimitiveIdentification
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.Pending.ChartDispersalPrimitiveIdentificationTrace
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SweptReplayIdentification
/-! # The finite source classes of an identified primitive -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers

open private PacketCore.traceFunction PacketFlagEvaluation.traceOriginal PacketEvaluation.traceFunction
  PacketLabelGrowth.traceFunction DifferentiatedPacketBounds.traceFunction SafeColumn.traceFunction
  PacketSourceIndex.traceOriginal traceCrossControl sourceMechanism_trace_indices
  from Hilbert16.RawPackets.Pending.ChartDispersalPrimitiveIdentificationTrace

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Z : FrameAtom C}
  {g : PacketRequest m n k b → ℝ}

/-- Identification by the same real function preserves the working
labels, word lengths and the actual source precision on every sweep.
Source: `04-calculus.tex:95–127,223–241`; `10-terminal.tex:1031–1043`. -/
theorem SweptOwnPlans.MeasuredItems.traceRealFunction {own : SweptOwnPlans V Z g}
    (measured : own.MeasuredItems) (f : Space (n + k) → ℂ)
    (same : EqOn f Z.core.realFunction Z.core.realDomain) : (own.traceRealFunction f same).MeasuredItems := by
  refine ⟨measured.1, ?_⟩
  intro labels depth
  obtain ⟨floor, positive, serve⟩ := measured.2 labels depth
  refine ⟨floor, positive, ?_⟩
  intro R limited bounded O J closed planned later fits box u ι A angular carried rates seed lifts δ positive
  let seeds := fun e i => PacketFlagEvaluation.traceOriginal Z.core f same (seed e i)
  let originalClosed : ClosedDemands Z.core J := ⟨closed.uses, closed.labels⟩
  obtain ⟨E, D, precision, lift, cutoff, cuts, back, grows, names, sources, cross, columns⟩ :=
    serve R limited bounded O J originalClosed planned later fits box A angular carried rates seeds lifts δ positive
  refine ⟨fun i => PacketEvaluation.traceFunction Z.core f same (E i), DifferentiatedPacketBounds.traceFunction Z.core f same D, precision, lift, cutoff, cuts, back,
    fun Q sub => PacketLabelGrowth.traceFunction Z.core f same (grows Q sub), names, ?_, traceCrossControl Z.core f same D cross, ?_⟩
  · intro src
    let original := PacketSourceIndex.traceOriginal Z.core f same src
    exact (sourceMechanism_trace_indices Z.core f same original.term.mechanism).2.trans (sources original)
  · intro i x start ready good
    exact SafeColumn.traceFunction Z.core f same (columns i x start ready good)

#print axioms SweptOwnPlans.MeasuredItems.traceRealFunction

end Hilbert16.CleanRoom.JointGrowth

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.RawPackets
open JointGrowth

variable {a m n k : ℕ} {kernel : ScalarKernel a} {model : PrimitiveCertificate kernel}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {input : PrimitiveFlagMap model D} {word : List (Fin a)} {E : FlagChartExtension D}
  {array : PairedArray m n b} {X : ChartDispersal input word array E}

/-- The fixed primitive is available on each smaller chart of its
own plan trace. Precision is measured on its finite working items.
Source: `04-calculus.tex:34–77,95–127,1107–1144`. -/
def MeasuredReplayBounds (X : ChartDispersal input word array E) : Prop :=
  ∀ {E' : FlagChartExtension D} {V : Set (Space k)} {Q : ChartFramePacket input word E' V},
    ChartFrameCohortPlanTrace X Q →
    ∀ {C : PacketCore (FlagLift F) F n b} (chart : ServedChart C) (Z : FrameAtom C),
      Z.core = Q.core → ∃ g : PacketRequest m n k b → ℝ,
        (∀ P Q, P.SameGrowthShape Q → g P = g Q) ∧ ∃ own : SweptOwnPlans chart Z g, own.MeasuredItems

theorem MeasuredReplayBounds.of_ready (leaf : DispersalLeaf X) (measured : MeasuredReadyPlans E X.core X.plan) :
    MeasuredReplayBounds X := by
  intro E' V Q trace C chart Z same
  have plans := JointGrowth.ChartFrameCohortPlanTrace.chartPlans trace leaf.plans
  exact ⟨_, Q.growthBound_sameShape, (measured.onTrace trace).own plans chart Z same⟩

end Hilbert16.CleanRoom.Refinement

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.RawPackets
open JointGrowth

open private PacketCore.traceFunction traceCoreEq
  from Hilbert16.RawPackets.Pending.ChartDispersalPrimitiveIdentificationTrace

variable {a m n k : ℕ} {K₀ K₁ : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model₀ : PrimitiveCertificate K₀} {model₁ : PrimitiveCertificate K₁} {D : RealFlagCoordinates F n b}
  {input₀ : PrimitiveFlagMap model₀ D} {word₀ : List (Fin a)} {array : PairedArray m n b} {E : FlagChartExtension D}
  {X : ChartDispersal input₀ word₀ array E} {C : PacketCore (FlagLift F) F n b}

open private sameAtom from Hilbert16.TerminalAtlas.RootAdapter.Pending.SweptReplayIdentification

/-- The selected smaller chart of an identified primitive uses the
finite replies of the original chart on the same core data. -/
theorem MeasuredReplayBounds.reidentify (bounds : MeasuredReplayBounds X) (traces : ChartFramedWithCohortPlanTrace X)
    (input₁ : PrimitiveFlagMap model₁ D) (word₁ : List (Fin a))
    (agreement : PrimitiveJetAgreement input₀ word₀ input₁ word₁) :
    MeasuredReplayBounds (X.reidentifyPrimitive input₁ word₁ agreement) := by
  let copy := X.reidentifyPrimitiveData input₁ word₁ agreement
  let value := fun x => (independentJet word₁ K₁.transfer (input₁.arguments x) : ℂ)
  intro E' W Q trace C chart Z same
  have opened : IsOpen W := trace.free ▸ trace.shrink.free_open
  have within : W ⊆ X.freeDomain := by
    rw [← copy.freeDomain, ← trace.free]
    exact trace.shrink.free_subset
  have tail := trace.shrink.free_reference
  rw [trace.free] at tail
  obtain ⟨Q₀, _, _, _, _, ⟨trace₀⟩⟩ := traces E' trace.shrink.inside W opened within tail
  have sameReal : EqOn value Q₀.core.realFunction Q₀.core.realDomain := by
    intro x hx
    exact (congrArg Complex.ofReal (agreement x (Q₀.chart_domain hx))).trans
      ((Q₀.actual_jet x hx).symm.trans (Q₀.core.realFunction_identity x hx))
  have sameShrink : EqOn value (trace₀.shrink.jet.toCore X.nodes_pos).realFunction
      (trace₀.shrink.jet.toCore X.nodes_pos).realDomain := by
    rw [← trace₀.core]
    exact sameReal
  have core : Q.core = PacketCore.traceFunction Q₀.core value sameReal :=
    trace.core.trans ((copy.restriction_core trace₀.shrink trace.shrink (trace.free.trans trace₀.free.symm)).trans
      (traceCoreEq trace₀.core value sameReal sameShrink).symm)
  let Z₀ : FrameAtom C :=
    { core := Q₀.core
      backgroundAtlas_frame := by
        have h := Z.backgroundAtlas_frame
        rw [same, core] at h
        exact h
      background_frame := by
        have h := Z.background_frame
        rw [same, core] at h
        exact h
      logarithm_frame := by
        have h := Z.logarithm_frame
        rw [same, core] at h
        exact h
      realLift_frame := by
        have h := Z.realLift_frame
        rw [same, core] at h
        exact h
      freeDomain_frame := by
        have h := Z.freeDomain_frame
        rw [same, core] at h
        exact h }
  have traced : FrameAtom.traceRealFunction Z₀ value sameReal = Z := sameAtom (same.trans core).symm
  obtain ⟨g, shape, own, measured⟩ := bounds trace₀ chart Z₀ rfl
  refine ⟨g, shape, ?_⟩
  rw [← traced]
  exact ⟨own.traceRealFunction value sameReal, measured.traceRealFunction value sameReal⟩

#print axioms MeasuredReplayBounds.reidentify

end Hilbert16.CleanRoom.Refinement
