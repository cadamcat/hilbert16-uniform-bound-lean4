import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ChartFrameServed
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.RealNeighbourhoods
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomTrials
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideReads
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
/-! # Bounded backgrounds of the wide solved frame -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}

/-- Restrict the ordinary and free inputs of a chart with the same marked
background functions. The bounded strip witnesses and numerical estimates
are unchanged on the common input.
Source: `04-calculus.tex:46–77,95–109,223–241,1089–1137`. -/
theorem JointGrowth.WindowBackgroundsIn.of_frame {C D : PacketCore Tag F n b}
    {near : Set (ComplexSpace n)} {J : ℕ} (old : JointGrowth.WindowBackgroundsIn C near J)
    (room : RealNeighbourhood C near) (background : D.background = C.background)
    (lift : D.realLift = C.realLift) (inside : D.realDomain ⊆ C.realDomain) :
    ∃ U : Set (ComplexSpace n), RealNeighbourhood D U ∧ JointGrowth.WindowBackgroundsIn D U J := by
  have own := realPart_neighbourhood D.ordinaryDomain_open D.ordinary_contains
  let U := near ∩ {z : ComplexSpace n | (fun j => (z j).re) ∈ D.ordinaryDomain}
  have localRoom : RealNeighbourhood D U :=
    ⟨room.opened.inter own.1, ⟨room.contains, own.2.1⟩, fun x hx => own.2.2 x hx.2⟩
  have freeInside : D.freeDomain ⊆ C.freeDomain := by
    intro x hx
    have oldInput := inside ((D.real_domain_product (Fin.append b x)).mpr
      ⟨by simpa only [Fin.append_left] using D.ordinary_contains,
        by simpa only [Fin.append_right] using hx⟩)
    simpa only [Fin.append_right] using ((C.real_domain_product (Fin.append b x)).mp oldInput).2
  obtain ⟨jets, bounds⟩ := old
  refine ⟨U, localRoom, jets, fun A jet taylor tuned O box compact fit range slow => ?_⟩
  obtain ⟨K, H, K0, common, read⟩ :=
    bounds A jet taylor tuned O box compact (fit.trans inter_subset_left) range slow
  refine ⟨K, H, K0, common, fun i lower t before cut start ray ready l a low => ?_⟩
  have germ : (fun s : ℝ => D.realBackgroundFunction (freePathInput (A.test i).path (O.reference i) s) l) =ᶠ[𝓝 t]
      fun s => C.realBackgroundFunction (freePathInput (A.test i).path (O.reference i) s) l := by
    filter_upwards [eventually_gt_nhds before] with s past
    exact congrFun (realBackground_of_frame background lift inside (freePathInput_mem localRoom fit range ray i past)) l
  rw [germ.iteratedDeriv_eq a]
  exact read i lower t before cut start (fun s hs => freeInside (ray s hs)) ready l a low

namespace SheetGraph

variable {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ} (G : SheetGraph X L weight)
  {T₀ : Type} {n₀ : ℕ} {b₀ : Space n₀} {C₀ : PacketCore T₀ F n₀ b₀}

/-- A solved slot in any sheet room inherits bounded real background jets
at the requested order from the original frame and the wide branch.
Source: `04-calculus.tex:46–77,663–694,795–855,943–967`. -/
theorem roomSlot_windowBackgrounds (anchors : PacketRegimeWitness C₀)
    {σ : G.SheetRoom} {Z : PacketCore G.graph.Lift F n b} (slot : G.RoomSlot σ Z)
    {near : Set (ComplexSpace (n + q))} (room : RealNeighbourhood W.chart near) (J : ℕ)
    (old : JointGrowth.WindowBackgroundsIn W.chart near J) :
    ∃ U : Set (ComplexSpace n), RealNeighbourhood Z U ∧ JointGrowth.WindowBackgroundsIn Z U J := by
  obtain ⟨U, nearU, bounds⟩ := old.of_frame (D := recut W.chart _ _ X.inside) room rfl rfl X.inside.2.2.2
  have squareRoom : RealNeighbourhood X.square.context U := by
    rw [X.context]
    exact nearU
  have squareBounds : JointGrowth.WindowBackgroundsIn X.square.context U J := by
    rw [X.context]
    exact bounds
  have source : Z.realDomain ⊆ G.room.problem.sourceDomain := fun y hy => σ.source (slot.room hy)
  have freeInside : Z.freeDomain ⊆ X.square.context.freeDomain := by
    intro p hp
    have hy : Fin.append b p ∈ Z.realDomain :=
      (Z.real_domain_product _).mpr ⟨by simpa only [Fin.append_left] using Z.ordinary_contains,
        by simpa only [Fin.append_right] using hp⟩
    have src := source hy
    have input := G.room.context_room (Fin.append b p) src _ (G.room.root_room G.wide src)
    simpa only [realOrdinaryGraphInput, packetFreeInput, Fin.append_right] using
      ((X.square.context.real_domain_product _).mp input).2
  refine CoreSquare.windowBackgrounds_of_branch X.square (X.reads.points anchors) squareRoom anchors G.room G.wide
    Z source freeInside (fun x hx => ?_) J squareBounds
  rw [slot.background x hx, X.context]
  rfl

/-- At each requested order the wide chart of the solved slots has bounded
real background jets in an ordinary neighbourhood.
Source: `04-calculus.tex:46–77,663–694,795–855,943–967`. -/
theorem wideChartCore_windowBackgrounds (anchors : PacketRegimeWitness C₀)
    {near : Set (ComplexSpace (n + q))} (room : RealNeighbourhood W.chart near) (J : ℕ)
    (old : JointGrowth.WindowBackgroundsIn W.chart near J) :
    ∃ U : Set (ComplexSpace n), RealNeighbourhood G.wideChartCore U ∧
      JointGrowth.WindowBackgroundsIn G.wideChartCore U J :=
  G.roomSlot_windowBackgrounds anchors G.wideChartCore_roomSlot room J old

end SheetGraph

#print axioms JointGrowth.WindowBackgroundsIn.of_frame
#print axioms SheetGraph.roomSlot_windowBackgrounds
#print axioms SheetGraph.wideChartCore_windowBackgrounds

end Hilbert16.CleanRoom
