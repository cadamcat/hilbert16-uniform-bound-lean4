import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RetestRooms
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartFrame
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Plan
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedFrameBackgrounds
/-! # Unused seams on a restricted chart plan

The working request comes from the original fitted plan, and lifting a
restricted evaluation keeps its main raw domains and marks. The
restricted chart's frame supplies the background seams.
Source: `04-calculus.tex:90–158,1107–1137`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers.ChartDispersal

open Hilbert16.Blueprint Hilbert16.CleanRoom Hilbert16.CleanRoom.Refinement

variable {a m m₀ n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E E' : FlagChartExtension C}

/-- The actual restricted evaluation inherits unused seams from the
original fitted plan at its admitted samples. -/
theorem unused_of_restrictPlan (X : ChartDispersal A word array E)
    (S : X.toFlagRawJet.ChartShrink E') (node : Fin m₀ ↪o Fin m)
    (unused : ∀ (R : PacketRequest m n k b) {T : PacketTest F n b (X.plan R).working}
      (Ev : PacketEvaluation X.core T), Unused node Ev)
    (R : PacketRequest m n k b) {T : PacketTest F n b (X.restrictPlan S R).working}
    (Ev : PacketEvaluation (S.jet.toCore X.nodes_pos) T) : Unused node Ev := by
  have frame : RootFrame C (S.jet.toCore X.nodes_pos) :=
    ⟨rfl, E', flagChartRegular E', HEq.rfl, HEq.rfl, fun _ _ => HEq.rfl⟩
  apply Unused.of_frame_and_raw node frame Ev
  intro t used inserted z admitted parent child
  exact (unused (E'.fitChartRequest R) (S.toOld X.nodes_pos Ev) t used inserted z admitted).1 parent child

#print axioms unused_of_restrictPlan

end Hilbert16.OneRateLayers.ChartDispersal
