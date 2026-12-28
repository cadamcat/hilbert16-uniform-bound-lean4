import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RootRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BoundedRows
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.GraphTailSlot
import Hilbert16.CleanRoom.Calculus.PreparedNativeContour
import Hilbert16.CleanRoom.Calculus.PreparedNumericalSlack
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SlowCharts
import Hilbert16.CleanRoom.Calculus.SolvedBandJets
import Hilbert16.CleanRoom.Calculus.SolvedMember
import Hilbert16.CleanRoom.Calculus.SolvedPhase
import Hilbert16.CleanRoom.Calculus.SolvedRequests
import Hilbert16.CleanRoom.Calculus.SolvedThresholds
import Hilbert16.CleanRoom.Calculus.StripVerticalJets
import Hilbert16.CleanRoom.Calculus.TrialGrowth
import Hilbert16.CleanRoom.Calculus.TrialProvisional
import Hilbert16.CleanRoom.Calculus.WideBranchRays
import Hilbert16.CleanRoom.Calculus.WideReads
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
/-! # The slow backgrounds of a pulled slot

A pulled slot of the graph has slow backgrounds: they are those of the wide square at the wide branch, read over the far
region of the square.
Source: `04-calculus.tex:46–77,663–694,795–855,943–967`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {T₀ : Type} {n₀ : ℕ} {b₀ : Space n₀} {C₀ : PacketCore T₀ F n₀ b₀}
variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- Two scalars with one frame read the same real background at a point of both rooms where their lifts agree. -/
private theorem realBackgroundFunction_eq_at {Tag' : Type} {C D : PacketCore Tag' F (n + q) (Fin.append b u)}
    (background : D.background = C.background) (band : D.firstBand = C.firstBand) {x : Space ((n + q) + k)}
    (lift : D.realLift x = C.realLift x) (hC : x ∈ C.realDomain) (hD : x ∈ D.realDomain) :
    D.realBackgroundFunction x = C.realBackgroundFunction x := by
  funext i
  obtain ⟨s, hs⟩ : ∃ s : RepresentativeAt (C.background true C.firstBand i) (C.realLift x)
      (fun j => (x j : ℂ)), s.value = (D.realBackground x hD i).value := by
    rw [← background, ← band, ← lift]
    exact ⟨D.realBackground x hD i, rfl⟩
  have heq : s.value = (C.realBackground x hC i).value :=
    (C.background true C.firstBand i).overlap s.representative
      (C.realBackground x hC i).representative
      (s.same_lift.trans (C.realBackground x hC i).same_lift.symm)
      ⟨s.contains, (C.realBackground x hC i).contains⟩
  exact congrArg Complex.re ((D.realBackground_identity x hD i).symm.trans
    (hs.symm.trans (heq.trans (C.realBackground_identity x hC i))))

/-- A pulled slot of the graph has slow backgrounds: they are those of the wide square at the wide branch, read over
the far region of the square. Source: `04-calculus.tex:46–77,663–694,795–855,943–967`. -/
theorem slot_slow (anchors : PacketRegimeWitness C₀) {Qz : RealPacketField Tag F (n + q) (Fin.append b u)}
    {Z : PacketCore G.graph.Lift F n b} (slot : Stage.PulledSlot G.graph Qz Z) : SlowBackgrounds Z := by
  have slowSquare : SlowBackgrounds X.square.context := by
    rw [X.context]
    exact W.slow.recut X.inside
  have actualSource (y : Space (n + k)) (hy : y ∈ Z.realDomain) : y ∈ G.actual.problem.sourceDomain :=
    G.graph.source_room y (slot.room hy).1 (slot.room hy).2
  have far (y : Space (n + k)) (hy : y ∈ Z.realDomain) : y ∈ productSet G.box (farFree F G.level) := by
    have h := actualSource y hy
    rw [G.source] at h
    exact ⟨h.1, h.2.2⟩
  have wideSource (y : Space (n + k)) (hy : y ∈ Z.realDomain) : y ∈ G.room.problem.sourceDomain :=
    G.wide_source (far y hy)
  refine CoreSquare.slowBackgrounds_of_branch X.square (X.reads.points anchors) slowSquare anchors G.room G.wide Z
    wideSource (fun v hv => ?_) fun x hx => ?_
  · have hy : Fin.append b v ∈ Z.realDomain := (Z.real_domain_product _).mpr
      ⟨by simpa only [Fin.append_left] using Z.ordinary_contains, by simpa only [Fin.append_right] using hv⟩
    have src := wideSource _ hy
    have h := ((X.square.context.real_domain_product _).mp
      (G.room.context_room _ src _ (G.room.root_room G.wide src))).2
    simpa only [realOrdinaryGraphInput, packetFreeInput, Fin.append_right] using h
  · have src := actualSource x hx
    rw [Stage.PulledSlot.realBackground slot hx, G.same x src]
    have inSquare := G.room.context_room x (wideSource x hx) (G.wide.value x) (G.room.root_room G.wide (wideSource x hx))
    have inContext : realOrdinaryGraphInput x (G.wide.value x) ∈ S.context.realDomain := by
      have h := G.actual.context_room x src (G.branch.value x) (G.actual.root_room G.branch src)
      rwa [G.same x src] at h
    have inWide : realOrdinaryGraphInput x (G.wide.value x) ∈ W.chart.realDomain := by
      rw [X.context] at inSquare
      exact X.inside.2.2.2 inSquare
    have same : X.square.context.realBackgroundFunction = W.chart.realBackgroundFunction := by
      rw [X.context]
      rfl
    rw [same]
    exact (realBackgroundFunction_eq_at W.background
      (Fin.ext (W.chart.firstBand_zero.trans S.context.firstBand_zero.symm)) (W.lift _ inContext) inContext
      inWide).symm

end SheetGraph

#print axioms SheetGraph.slot_slow

end Hilbert16.CleanRoom
