import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Paths
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagCalculus.ReindexedTests
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.Continuation
import Hilbert16.PacketDesign.Bridge
/-!
# Selected chart paths

Along a free path `P` with an ordinary function `f` the band logarithms of a
flag chart are the triangular logarithms with free logarithms `P.freeLog` and
backgrounds `E.background ∘ f`. No branch is chosen for the dependent nodes,
so every band uses the same determination. A selected chart path retains,
for every later finite request, path estimates of its order sufficiently far
out, controlled chart backgrounds of its Taylor order, and ordinary tests of
its jet order with the same ordinary function, which returns to the germ on a
thin strip.

Source: `02-flags.tex:288–407`; `03-separation.tex:91–112`;
`04-calculus.tex:34–77,90–158`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- Chart determinations of equal ordinary functions on equal regions agree. -/
theorem chartDetermination_congr (E : FlagChartExtension C) (P : FreePath F)
    {f g : ℂ → ComplexSpace n} (h : f = g) {U V : Set ℂ} (hUV : U = V) (hU : IsOpen U)
    (hV : IsOpen V) (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g V) :
    chartDetermination E P f U hU hf = chartDetermination E P g V hV hg := by
  subst h; subst hUV; rfl

/-- A retained chart path for an ordinary function is one for every equal function. -/
theorem ChartPathContext.congr {E : FlagChartExtension C} {P : FreePath F}
    {f g : ℂ → ComplexSpace n} (h : f = g) (Cx : ChartPathContext E P f) :
    ∃ Cx' : ChartPathContext E P g, Cx'.region = Cx.region := by
  subst h; exact ⟨Cx, rfl⟩

/-- A selected chart test: its evaluation lifts are the band lifts of its path,
its join margins are at most one half, and its band determinations are the
chart determination of a retained chart path. -/
def SuppliedTest {R : PacketRequest m n k b} (E : FlagChartExtension C)
    (t : PacketTest F n b R) (lift : Bool → Fin m → FlagLift F) : Prop :=
  lift = (fun _ j => flagBandLift t.path j) ∧
    (∀ j, t.geometry.epsilon j ≤ 1 / 2) ∧
    ∃ Cx : ChartPathContext E t.path t.ordinary.value, ∀ sign j,
      t.geometry.determination sign j =
        chartDetermination E t.path t.ordinary.value Cx.region Cx.region_open Cx.analytic

/-- A selected chart state: a chart background evaluation of a selected chart test. -/
def SuppliedState (X : ChartDispersal A word array E) (s : PacketPathState X.core) : Prop :=
  ChartBackgroundEvaluation X.toFlagRawJet X.nodes_pos (s.evaluation ()) ∧
    SuppliedTest E (s.family.test ()) (s.evaluation ()).lift

/-- The selected state of one member of a family with bounds. -/
def chartMemberState {Tag : Type} {Cr : PacketCore Tag F n b} {W : PacketRequest m n k b}
    (T : ControlledPacketTests F b W ℕ) (Ev : ∀ q, PacketEvaluation Cr (T.test q))
    (B : DifferentiatedPacketBounds T Ev) (q : ℕ) : PacketPathState Cr where
  request := W
  family := T.reindex (fun _ : Unit => q)
  evaluation := fun _ => Ev q
  bounds := B.onSubfamily (fun _ : Unit => q)

end Hilbert16.OneRateLayers.PathSupply
