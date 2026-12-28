import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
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
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
/-! # Controlled estimates of primitive chart families -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.LocalElimination.PrimitiveSource

open Blueprint OneRateLayers InversePackets.DatumEstimates

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)}

/-- The selected primitive responds to each finite request on controlled
families in its retained determinations. The input ordinary box fits the
finitely many requested argument domains. Its positive slack, real-jet
bounds and high-order complex Taylor comparisons are those of the actual
family, and are preserved on the narrowed forward rooms. The response
carries differentiated bounds including simultaneous safe columns and
entering collars, consistent cutoff jets and numerical cutoff losses.
At primitive depth the ordinary inputs and free logarithms are holomorphic;
a later composition uses its own differentiated input defects.
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77,95–127`;
`08-mixed.tex:1428–1438`. -/
def PrimitiveControlledFamilyEstimates {E : FlagChartExtension C} {V : Set (Space k)}
    (P : ChartFramePacket A word E V) : Prop :=
  ∃ D : PacketData P.core, ∀ R : PacketRequest m n k b,
    ∃ J : PacketRequest m n k b, R.Refines (D.plan J).working ∧
      ∀ (ι : Type) (tests : ControlledPacketTests F b (D.plan J).working ι)
        (seed : ∀ i, PacketFlagEvaluation P.core (tests.test i)),
        tests.Covers (D.plan J).comparisons →
        OrdinaryRoomFits P.core (PacketRequest.empty (D.plan J).working.ordinary)
          (D.plan J).working →
        (∀ i, initialChartRetainedTestRoom E (tests.test i)) →
        OrdinaryTaylorControl tests (D.plan J).working.taylorOrder →
        ∃ response : FlagPacketResponse tests seed,
          (∀ i, initialChartRetainedTestRoom E (response.family.test i)) ∧
          Nonempty (OrdinaryTaylorControl response.family (D.plan J).working.taylorOrder) ∧
          (∀ i, (response.family.test i).ordinary = (tests.test i).ordinary) ∧
          (∀ i sign j, AnalyticOnNhd ℂ (response.family.test i).input
            ((response.family.test i).geometry.room sign j).domain) ∧
          PlannedCuts (D.plan J) response

/-- The selected primitive array has its own controlled-family estimates
on its admitted flag and actual independent arguments. Source:
`04-calculus.tex:46–77,110–127`; `08-mixed.tex:1428–1438`. -/
def PrimitiveArrayControlledFamilyEstimates (A : PrimitiveFlagMap model C)
    (word : List (Fin a)) (array : PairedArray m n b) : Prop :=
  ∃ (E : FlagChartExtension C) (V : Set (Space k)) (P : ChartFramePacket A word E V),
    P.core.tree.array = array ∧ PrimitiveControlledFamilyEstimates P

end Hilbert16.LocalElimination.PrimitiveSource
