import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.LitGraph
import Hilbert16.TerminalAnnuli.LitStage
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.ShortFit
/-!
# Chart products and slot ties over a general letter base

A letter base of dimension `p + 4` whose parameter block contains the
literal parameters of a chart presentation at the positions `ι`. Each
endpoint chart is pulled back along the linear map reading those positions
and the endpoint plane point; the first stage ties four new coordinates to
four chart slots of the two charts, each either plainly or by a logarithm.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)

/-- Four tied slots of the two endpoint charts, each with a plain (`none`) or
logarithmic (`some c`, `c ≠ 0`) tie. -/
structure TieSpec (i j : Fin L0.count) where
  slot : Fin 4 → Fin (L0.aux i + L0.aux j)
  kind : Fin 4 → Option ℝ
  kind_ok : ∀ t, StageOK (kind t)

variable (i j : Fin L0.count) (T : TieSpec L0 i j) {p : ℕ} (ι : Fin L0.paramCount → Fin p)

/-- The literal parameter block as a linear map. -/
def tgParam : Space p →L[ℝ] Space L0.paramCount :=
  ContinuousLinearMap.pi (fun s => ContinuousLinearMap.proj (ι s))

/-- Letter base point to left chart input. -/
def tgChL : Space (p + 4) →L[ℝ] Space (L0.paramCount + 2) :=
  pairL ((tgParam L0 ι).comp (blk1 p 4)) (leftPlaneL.comp (blk2 p 4))

/-- Letter base point to right chart input. -/
def tgChR : Space (p + 4) →L[ℝ] Space (L0.paramCount + 2) :=
  pairL ((tgParam L0 ι).comp (blk1 p 4)) (rightPlaneL.comp (blk2 p 4))

/-- The pulled-back product of the two endpoint charts. -/
def tgChartsProd : RegularGraph (p + 4) ((L0.aux i) + (L0.aux j)) :=
  RegularGraph.prod
    (RegularGraph.pullback (L0.chart i).graph (tgChL L0 ι))
    (RegularGraph.pullback (L0.chart j).graph (tgChR L0 ι))

/-- The tied chart slot value. -/
def tgTie (t : Fin 4) (u : Space ((p + 4) + (L0.aux i + L0.aux j))) : ℝ :=
  blk2 _ _ u (T.slot t)

theorem tgTie_analytic (t : Fin 4) :
    AnalyticOnNhd ℝ (tgTie L0 i j T (p := p) t) univ := fun u _ =>
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (L0.aux i + L0.aux j) => ℝ)
    (T.slot t)).comp (blk2 _ _)).analyticAt u

/-- The first stage: the four slot ties. -/
def tgStage1 : RegularGraph (p + 4) ((L0.aux i + L0.aux j) + 4) :=
  RegularGraph.stage (tgChartsProd L0 i j ι) T.kind T.kind_ok isOpen_univ (tgTie_analytic L0 i j T)

section Branch

variable (x : Space (p + 4))

/-- Left chart block of the product branch. -/
def tgBI : Space (L0.aux i) := (L0.chart i).graph.branch (tgChL L0 ι x)

/-- Right chart block of the product branch. -/
def tgBJ : Space (L0.aux j) := (L0.chart j).graph.branch (tgChR L0 ι x)

/-- The four logarithmic tie values. -/
def tgLgv : Space 4 := fun t =>
  stageInv (T.kind t)
    (tgTie L0 i j T t (Fin.append x (Fin.append (tgBI L0 i ι x) (tgBJ L0 j ι x))))

theorem tgChartsProd_branch :
    (tgChartsProd L0 i j ι).branch x = Fin.append (tgBI L0 i ι x) (tgBJ L0 j ι x) := rfl

theorem tgStage1_branch :
    (tgStage1 L0 i j T ι).branch x =
      Fin.append (Fin.append (tgBI L0 i ι x) (tgBJ L0 j ι x)) (tgLgv L0 i j T ι x) := rfl

theorem tgTie_val (u : Space (L0.aux i)) (v : Space (L0.aux j)) (t : Fin 4) :
    tgTie L0 i j T t (Fin.append x (Fin.append u v)) = Fin.append u v (T.slot t) := by
  simp [tgTie]

end Branch


end Hilbert16.BoxKernels
