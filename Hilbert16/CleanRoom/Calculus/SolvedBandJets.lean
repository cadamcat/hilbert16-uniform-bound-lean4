import Hilbert16.CleanRoom.Calculus.PulledTagValue
import Hilbert16.CleanRoom.Calculus.SheetFamily
import Hilbert16.CleanRoom.Calculus.BranchJets
import Hilbert16.CleanRoom.Calculus.GapJets
import Hilbert16.CleanRoom.Calculus.SheetClauses
/-! # The vertical jets of the solved determinations at the band points of a family

The backgrounds of the chart pulled back along the band sheets of the graph of recorded sheets are the backgrounds of
the solved chart. At the mark of a member, their values along the test of the member are the background of a
determination of its path. At every far upward point of a usable band of a family which the graph serves, this
determination is defined, and its vertical jets follow the Taylor polynomial of the real reference of the member,
with one bound for all points.
Source: `04-calculus.tex:46–77,95–127,663–709,795–869,927–1004`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}
variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

/-- The backgrounds of the solved chart: those of the chart pulled back along the band sheets of the graph. -/
def solvedBackgrounds (G : SheetGraph X L weight) (sign : Bool) (j l : Fin m) : LiftedFunction G.graph.Lift (n + k) :=
  (G.graph.atDepth sign j.castSucc).pullback G.graph.erase (W.chart.background sign j l)

/-- The logarithms of the solved chart: those of the chart pulled back along the band sheets of the graph. -/
def solvedLogarithms (G : SheetGraph X L weight) (sign : Bool) (j l : Fin m) : LiftedFunction G.graph.Lift (n + k) :=
  (G.graph.atDepth sign j.castSucc).pullback G.graph.erase (W.chart.logarithm sign j l)

/-- The solved determination of a band along a test: the values of the solved backgrounds at the mark of the path. -/
def solvedDetermination (G : SheetGraph X L weight) {Q : PacketRequest m n k b} (T : PacketTest F n b Q)
    (sign : Bool) (j : Fin m) : BandDetermination T.path :=
  tagDetermination T (solvedBackgrounds G sign j) (pathMark G.old S.context.firstBand T.path.freeLog sign j)

theorem realTaylor_congr_nhds {f₁ f₂ : ℝ → ℂ} {t : ℝ} (h : f₁ =ᶠ[𝓝 t] f₂) (N : ℕ) :
    realTaylor N f₁ t = realTaylor N f₂ t := by
  funext v
  unfold realTaylor
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Hilbert16.OneRateLayers.PathSupply.realJet_congr_nhds h e]

theorem branchTaylor_vertical {Q : PacketRequest m n k b} (branch : Space (n + k) → Space q) (T : PacketTest F n b Q)
    (N : ℕ) (t w : ℝ) (l : Fin q) :
    branchTaylor branch T N ((t : ℂ) + Complex.I * (w : ℂ)) l =
      realTaylor N (fun s => (branch (packetRealSourcePath T s) l : ℂ)) t w := by
  simp [branchTaylor, packetRealSourcePath]

theorem vertical_line_eq (z : ℂ) : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
  rw [mul_comm]
  exact Complex.re_add_im z

namespace SheetGraph

variable (G : SheetGraph X L weight)

theorem chartTarget_weaken {oldFree : Set (Space k)} {Q : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b Q ι} {far far' : RateThreshold m} {i : ι} {z : ℂ}
    (h : ChartTarget oldFree A far i z) (sub : ∀ e ∈ far'.comparisons, e ∈ far.comparisons) :
    ChartTarget oldFree A far' i z :=
  ⟨⟨h.1.1, h.1.2.1, fun e he => h.1.2.2 e (sub e he)⟩, h.2.1, h.2.2⟩

end SheetGraph

end Hilbert16.CleanRoom
