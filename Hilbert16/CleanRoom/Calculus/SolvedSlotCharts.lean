import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedMembersOfGraph
/-! # The served chart of the solved first slot

A served chart reads its core only through the backgrounds, the logarithms and, on the real room of the core, the real
lift. The solved slot of an old scalar and its plain pulled slot have the same, so every served chart of the plain slot
is one of the solved slot, with the same chart, marks, order and power; its service with one neighbourhood and its rooms
below one ceiling are those of the plain slot. So the solved list of a listed old list asks, of the solved chart, only a
served chart of the plain first slot, its service with one neighbourhood and its rooms below one ceiling.
Source: `04-calculus.tex:34–77,95–127,210–241,663–694,905–1004`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth

section Transfer

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C D : PacketCore T F n b}

/-- A served chart of a core is one of every core with its backgrounds and logarithms and, on its real room, its real
lift. Source: `04-calculus.tex:46–77,95–127,223–241`. -/
def ServedChart.ofFrame (V : ServedChart C) (background : D.background = C.background)
    (logarithm : D.logarithm = C.logarithm) (inside : D.realDomain ⊆ C.realDomain)
    (lift : ∀ x ∈ D.realDomain, D.realLift x = C.realLift x) : ServedChart D where
  chart := V.chart
  background := V.background.trans background.symm
  logarithm := V.logarithm.trans logarithm.symm
  lift x here := (V.lift x (inside here)).trans (lift x here).symm
  level := V.level
  level_nonneg := V.level_nonneg
  region := V.region
  slow := V.slow
  served := V.served
  mark := V.mark
  order := V.order
  power := V.power
  room := V.room
  serves_at_power := V.serves_at_power
  first_mark := V.first_mark

variable (V : ServedChart C) (background : D.background = C.background) (logarithm : D.logarithm = C.logarithm)
  (inside : D.realDomain ⊆ C.realDomain) (lift : ∀ x ∈ D.realDomain, D.realLift x = C.realLift x)

end Transfer

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}

variable {W : WideChart S.context} {Xw : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  (H : SheetGraph Xw L weight)

end Hilbert16.CleanRoom.Series
