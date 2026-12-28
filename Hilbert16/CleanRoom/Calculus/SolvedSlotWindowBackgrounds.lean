import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.RealNeighbourhoods
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomSlotWindowBackgrounds
import Hilbert16.CleanRoom.Calculus.RoomTrials
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # Bounded window backgrounds on the actual solved slot -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint JointGrowth
open scoped Topology

/-- The window estimates pass to a smaller frame on the same real backgrounds.
The reference paths and original anchor windows are unchanged. -/
theorem JointGrowth.WindowBackgroundsIn.of_subroom
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C D : PacketCore Tag F n b} {near near' : Set (ComplexSpace n)} {J : ℕ}
    (bounds : WindowBackgroundsIn C near J) (room : RealNeighbourhood D near') (inside : near' ⊆ near)
    (freeInside : D.freeDomain ⊆ C.freeDomain)
    (backgrounds : ∀ x ∈ D.realDomain, D.realBackgroundFunction x = C.realBackgroundFunction x) :
    WindowBackgroundsIn D near' J := by
  obtain ⟨jets, paid⟩ := bounds
  refine ⟨jets, ?_⟩
  intro n₁ b₁ R ι A jet taylor tuned O box compact fit range slow
  obtain ⟨M, far, positive, common, read⟩ := paid A jet taylor tuned O box compact (fit.trans inside) range slow
  refine ⟨M, far, positive, common, ?_⟩
  intro i lower t before cut start ray ready l a low
  have germ : (fun s : ℝ => D.realBackgroundFunction (freePathInput (A.test i).path (O.reference i) s) l) =ᶠ[𝓝 t]
      fun s => C.realBackgroundFunction (freePathInput (A.test i).path (O.reference i) s) l := by
    filter_upwards [eventually_gt_nhds before] with s past
    rw [backgrounds _ (freePathInput_mem room fit range ray i past)]
  rw [germ.iteratedDeriv_eq a]
  exact read i lower t before cut start (fun s past => freeInside (ray s past)) ready l a low

section Branch

variable {Tag Lift T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q} {b₀ : Space n₀}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}

variable {S : RealSquarePacketSystem P} {W : WideChart S.context} {X : WideSquare S W}
  {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- The chosen slot inherits the old bounded background estimates on its
actual solved branch, with a neighbourhood for each requested order.
Source: `04-calculus.tex:46–77,223–241,663–694,795–855,943–967`. -/
theorem SheetGraph.roomSlot_windowBackgrounds_of_open (G : SheetGraph X L weight)
    (anchors : PacketRegimeWitness C₀) (σ : G.SheetRoom) {Z : PacketCore G.graph.Lift F n b}
    (slot : G.RoomSlot σ Z) {J : ℕ} {oldNear : Set (ComplexSpace (n + q))}
    (opened : IsOpen oldNear) (germ : complexify (Fin.append b u) ∈ oldNear)
    (old : WindowBackgroundsIn W.chart oldNear J) :
    ∃ near : Set (ComplexSpace n), RealNeighbourhood Z near ∧ WindowBackgroundsIn Z near J := by
  have own := realPart_neighbourhood W.chart.ordinaryDomain_open W.chart.ordinary_contains
  let near := oldNear ∩ {z : ComplexSpace (n + q) | (fun j => (z j).re) ∈ W.chart.ordinaryDomain}
  have room : RealNeighbourhood W.chart near :=
    ⟨opened.inter own.1, ⟨germ, own.2.1⟩, fun x hx => own.2.2 x hx.2⟩
  exact G.roomSlot_windowBackgrounds anchors slot room J
    (old.of_subroom room inter_subset_left Subset.rfl (fun _ _ => rfl))

end Branch

#print axioms JointGrowth.WindowBackgroundsIn.of_subroom
#print axioms SheetGraph.roomSlot_windowBackgrounds_of_open

end Hilbert16.CleanRoom
