import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.ShrinkChartBounds
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PrimitiveTraceRecord
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SelectedWeightedOwnPlans
import Hilbert16.CleanRoom.WeightedCurves.SweptListedLaw
/-! # The finite-plan evidence of a native replay

The selected trace can restrict the ordinary and free rooms before
reading the replay's own plans and good windows. The evidence applies
to the same coefficient array and native dispersal throughout.
Source: `04-calculus.tex:95–127,223–241,1107–1137`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.MixedLayers Hilbert16.RawPackets
open Hilbert16.PacketCalculus JointGrowth

variable {a m n k : ℕ} {kernel : ScalarKernel a} {model : PrimitiveCertificate kernel}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {input : PrimitiveFlagMap model D} {word : List (Fin a)} {E : FlagChartExtension D}
  {array : PairedArray m n b} {X : ChartDispersal input word array E}

/-- The selected packet of the native replay supplies short-window
bounds in any smaller chart at its own requests. -/
structure SweptReplayBounds (X : ChartDispersal input word array E) : Prop where
  pruned : ZeroPrefixPruned X.core
  own : ∀ {E' : FlagChartExtension D} {V : Set (Space k)} {Q : ChartFramePacket input word E' V},
    ChartFrameCohortPlanTrace X Q →
    ∀ {C : PacketCore (FlagLift F) F n b} (chart : ServedChart C) (Z : FrameAtom C),
      Z.core = Q.core → ∃ g : PacketRequest m n k b → ℝ,
        (∀ P Q, P.SameGrowthShape Q → g P = g Q) ∧ Nonempty (SweptOwnPlans chart Z g)

/-- Ready bounds on the native trace are safe on every smaller window. -/
theorem SweptReplayBounds.of_ready (leaf : DispersalLeaf X) (pruned : ZeroPrefixPruned X.core) : SweptReplayBounds X := by
  refine ⟨pruned, fun {E'} {V} {Q} trace _ chart Z same => ?_⟩
  have plans := JointGrowth.ChartFrameCohortPlanTrace.chartPlans trace leaf.plans
  have bounds := JointGrowth.ChartFrameCohortPlanTrace.plannedChartBounds trace leaf.bounds
  exact ⟨_, Q.growthBound_sameShape,
    (plans.ownPlans bounds chart Z same).map fun own => own.withoutSweeps⟩

/-- The native swept bounds of a weighted replay belong to the same
trace before and after the common chart is selected. -/
theorem SweptReplayBounds.of_weighted {spec : MixedSpec} {cert : MixedCertificate kernel spec}
    {G : PrimitiveFlagMap (.mixed spec cert) D} (W : MixedWeightedChart word G) (sweeps : W.ColumnSweeps) :
    SweptReplayBounds (W.dispersal W.array rfl) := by
  refine ⟨zeroPrefixPruned_of_supportPacketTree _ W.monoid_finite rfl, fun {E'} {V} {Q} trace _ chart Z same => ?_⟩
  exact ⟨_, Q.growthBound_sameShape, selectedWeightedOwnPlans chart Z same trace sweeps⟩

end Hilbert16.CleanRoom.Refinement
