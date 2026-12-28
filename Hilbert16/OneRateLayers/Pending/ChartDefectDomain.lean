import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketSourceCoverage
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAtlas.Pending.InitialChartData.SourceDefects
/-! # Local vanishing at a covered point -/

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The path derivative uses a neighborhood in both the room and
the open domain of the representative. Only membership at the source
point is needed to choose this neighborhood.
Source: 03-separation.tex:174–205 and 04-calculus.tex:95–127. -/
theorem analyticDefect_on_domain {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {Tag : Type} {g : LiftedFunction Tag (n + k)} {U : Set ℂ} (V : LiftedEvaluation g U T.input)
    (analytic : ∀ r, AnalyticOnNhd ℂ (g.value r) (g.domain r)) (opened : IsOpen U)
    (sign : Bool) (j : Fin m) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain)
    (admitted : z ∈ U) (w : List (ComplexDerivativeSlot (n + k))) (d : DefectDirection (n + k)) :
    liftedDefect V w d z = 0 :=
  Hilbert16.TerminalAtlas.InitialChartData.holomorphicLifted_defect_zero V analytic
    _ ((T.geometry.room sign j).isOpen_domain.inter opened) Set.inter_subset_right
    (fun y hy => Hilbert16.TerminalAtlas.InitialChartData.band_input_analytic T sign j y hy.1)
    w d ⟨hz, admitted⟩

end Hilbert16.OneRateLayers
