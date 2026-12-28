import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.ProductRestriction.ProductRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteNarrow
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
/-! # A matched restriction of the prepared charts -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- All recorded slots have the same real domain. A product cut of
the first slot restricts every occurrence simultaneously.
Source: `04-calculus.tex:223–241,623–652`. -/
theorem JointGrowth.LaterWordsDraft.PreparedCut.of_scheduled_head
    {d : ℕ} {Y : Fin (d + 1) → RealPacketField T F n b} {B : PacketRegimeWitness (Y 0).core}
    {U : Set (Space n)} {W : Set (Space k)} (ready : ScheduledPreparedRawReady Y)
    (head : Inside (Y 0).core U W) (points : ∀ a, B.point a ∈ productSet U W) :
    PreparedCut Y B U W :=
  ⟨fun i => ⟨head.1, head.2.1, head.2.2.1, fun _ hx =>
    (ready.2.2.2 i).symm.subset (head.2.2.2 hx)⟩, points⟩

def ScheduledPreparedEndpoint.narrowTo (E : ScheduledPreparedEndpoint source)
    (U : Set (Space E.n)) (W : Set (Space E.k)) (cut : PreparedCut E.slots E.anchors U W) :
    ScheduledPreparedEndpoint source :=
  (E.chain.narrow U W E.chain.rawReady cut).endpoint

namespace ScheduledPreparedRetention

variable {E D : ScheduledPreparedEndpoint source} (p : ScheduledPreparedRetention E D)
  {U : Set (Space E.n)} {W : Set (Space E.k)} {U' : Set (Space D.n)} {W' : Set (Space D.k)}
  (oldCut : PreparedCut E.slots E.anchors U W) (newCut : PreparedCut D.slots D.anchors U' W')

/-- Narrowing both rooms keeps the original insertion and selected
field names. Source: `04-calculus.tex:1107–1137`. -/
def narrow : ScheduledPreparedRetention (E.narrowTo U W oldCut) (D.narrowTo U' W' newCut) where
  node := p.node
  free := p.free
  ordinary := p.ordinary
  slot := p.slot
  zero := p.zero
  base := p.base
  original := p.original
  originalFree := p.originalFree
  freeNode := p.freeNode
  dependent := p.dependent
  coefficients := p.coefficients
  unused := p.unused

/-- On the smaller selected room, projection reads the same original
inputs, scales and scalar values. The actual signed arrays are carried
through the two literal cuts.
Source: `04-calculus.tex:223–241,1107–1137`; `05-elimination.tex:35–58,254–269`. -/
theorem sameStage_narrow {sub : ℕ → ℕ} {compare : Fin (E.d + 1) → Prop}
    (same : p.SameStage sub compare)
    (ordinary : MapsTo (fun t => t ∘ p.ordinary) U' U)
    (free : MapsTo (fun x => x ∘ p.free) W' W) :
    (p.narrow oldCut newCut).SameStage sub compare := by
  obtain ⟨clock, points, indices, room, arrays⟩ := same
  obtain ⟨r, hr, room⟩ := room
  have inside := newCut.inside 0
  obtain ⟨ρ, hρ, ordinaryBall⟩ := Metric.isOpen_iff.mp inside.1 D.b inside.2.1
  refine ⟨clock, points, indices, ⟨min r ρ, lt_min hr hρ, ?_⟩, arrays⟩
  filter_upwards [room] with a access
  obtain ⟨ε, hε, checked⟩ := access
  have anchor := (newCut.points a).2
  obtain ⟨δ, hδ, freeBall⟩ := Metric.isOpen_iff.mp inside.2.2.1
    (D.field.freeInput (D.anchors.point a)) anchor
  refine ⟨min ε δ, lt_min hε hδ, ?_⟩
  intro x ox fx
  have xU : D.field.ordinaryInput x ∈ U' := ordinaryBall (mem_ball.mpr (lt_min_iff.mp ox).2)
  have xW : D.field.freeInput x ∈ W' := freeBall (mem_ball.mpr (lt_min_iff.mp fx).2)
  have xnew : x ∈ productSet U' W' := ⟨xU, xW⟩
  have xold : p.project x ∈ productSet U W := by
    refine ⟨?_, ?_⟩
    · change (fun j => p.project x (Fin.castAdd E.k j)) ∈ U
      rw [show (fun j => p.project x (Fin.castAdd E.k j)) = D.field.ordinaryInput x ∘ p.ordinary from
        funext fun _ => Fin.append_left _ _ _]
      exact ordinary xU
    · change (fun j => p.project x (Fin.natAdd E.n j)) ∈ W
      rw [show (fun j => p.project x (Fin.natAdd E.n j)) = D.field.freeInput x ∘ p.free from
        funext fun _ => Fin.append_right _ _ _]
      exact free xW
  obtain ⟨_, _, input, scale, slots⟩ := checked x (lt_min_iff.mp ox).1 (lt_min_iff.mp fx).1
  refine ⟨xnew, xold, input, ?_, ?_⟩
  · intro j
    have old := oldCut.scheduledProduct E.chain.rawReady 0
    have new := newCut.scheduledProduct D.chain.rawReady 0
    exact (congrFun (new.scale x xnew) (p.node j)).trans
      ((scale j).trans (congrFun (old.scale (p.project x) xold) j).symm)
  · intro j
    have old := oldCut.scheduledProduct E.chain.rawReady j
    have new := newCut.scheduledProduct D.chain.rawReady (p.slot j)
    exact (new.value x xnew).trans ((slots j).trans (old.value (p.project x) xold).symm)

/-- The refined cut is obtained by intersecting the actual target
room with the preimages of the selected old product.
Source: `04-calculus.tex:34–42,73–77,1107–1137`;
`05-elimination.tex:43–48,256–262`. -/
theorem exists_narrow_retest {sub : ℕ → ℕ} {compare : Fin (E.d + 1) → Prop}
    (same : p.SameStage sub compare)
    (passive : p.Passive) (hit : ∀ a, p.project (D.anchors.point a) = E.anchors.point (sub a)) :
    ∃ (V : Set (Space D.n)) (S : Set (Space D.k))
      (cut : PreparedCut D.slots D.anchors V S),
      MapsTo (fun t => t ∘ p.ordinary) V U ∧ MapsTo (fun x => x ∘ p.free) S W ∧
        (p.narrow oldCut cut).SameStage sub compare ∧ p.sameInsertion (p.narrow oldCut cut) := by
  let ord : Space D.n →L[ℝ] Space E.n := coordinateSelector p.ordinary
  let fr : Space D.k →L[ℝ] Space E.k := coordinateSelector p.free
  let V := D.field.core.ordinaryDomain ∩ ord ⁻¹' U
  let S := D.field.core.freeDomain ∩ fr ⁻¹' W
  have head : Inside D.field.core V S := by
    have old := oldCut.inside 0
    refine ⟨D.field.core.ordinaryDomain_open.inter (old.1.preimage ord.continuous), ?_,
      D.field.core.freeDomain_open.inter (old.2.2.1.preimage fr.continuous), ?_⟩
    · refine ⟨D.field.core.ordinary_contains, ?_⟩
      change ord D.b ∈ U
      rw [show ord D.b = E.b from funext p.base]
      exact old.2.1
    · intro x hx
      exact (D.field.core.real_domain_product x).mpr ⟨hx.1.1, hx.2.1⟩
  have points (a : ℕ) : D.anchors.point a ∈ productSet V S := by
    have active := (D.field.core.real_domain_product _).mp (D.anchors.admissible a)
    have retained := oldCut.points (sub a)
    rw [← hit a] at retained
    exact ⟨⟨active.1, (show ord (D.field.ordinaryInput (D.anchors.point a)) ∈ U by
      convert retained.1 using 1
      funext i
      exact (Fin.append_left _ _ i).symm)⟩,
      ⟨active.2, (show fr (D.field.freeInput (D.anchors.point a)) ∈ W by
        convert retained.2 using 1
        funext i
        exact (Fin.append_right _ _ i).symm)⟩⟩
  let cut := PreparedCut.of_scheduled_head D.chain.rawReady head points
  have ordinary : MapsTo (fun t => t ∘ p.ordinary) V U := fun _ h => h.2
  have free : MapsTo (fun x => x ∘ p.free) S W := fun _ h => h.2
  exact ⟨V, S, cut, ordinary, free, p.sameStage_narrow oldCut cut same ordinary free,
    ⟨HEq.rfl, HEq.rfl, passive, rfl⟩⟩

#print axioms sameStage_narrow
#print axioms exists_narrow_retest

end ScheduledPreparedRetention

end Hilbert16.CleanRoom
