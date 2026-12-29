import Hilbert16.CleanRoom.WidthSlots
import Hilbert16.CleanRoom.ScaleLogJets
import Hilbert16.EliminationCharts.FullReplayJets
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.BoundedSums
import Hilbert16.CleanRoom.SolveRegular
import Hilbert16.CleanRoom.GraphPartials
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.FlagLogBound
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.HistoryDatumSwap
/-! The added dependent rows through a whole history. The added ordinary block comes first and no step moves it, so a row
that depends on it alone stays the same function, read along the regimes of each chart.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:593–605`. -/
noncomputable section
namespace Hilbert16.CleanRoom
open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
variable {T Tag : Type} {m₀ n₀ k₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The background of node `i` is `f` of the first `e` ordinary inputs, eventually along every regime. -/
def RowAlong (K : PacketCore Tag F n b) (e : ℕ) (f : Space e → ℝ) (i : Fin m) : Prop :=
  ∃ h : e ≤ n, ∀ W : PacketRegimeWitness K, ∀ᶠ a in atTop,
    K.realBackgroundFunction (W.point a) i = f fun j => W.point a (Fin.castAdd k (Fin.castLE h j))

/-- The row of node `i`, read at an endpoint. -/
def EndRow (E : Endpoint source) (e : ℕ) (f : Space e → ℝ) (i : ℕ) : Prop :=
  ∀ l : Fin E.m, l.val = i → l ∉ range E.F.freeNode → RowAlong E.field.core e f l

end Hilbert16.CleanRoom
