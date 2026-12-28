import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActiveBoundaries
import Hilbert16.CleanRoom.BoundaryForward
import Hilbert16.CleanRoom.BoundaryPlacement
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CompletedRoom
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.GeneratorRoom
import Hilbert16.CleanRoom.HitRoom
import Hilbert16.CleanRoom.InitialBall
import Hilbert16.CleanRoom.InitialStretch
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixBuild
import Hilbert16.CleanRoom.PrefixFromHits
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
/-! # Conditioning every order on one completed chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} {D : PrefixData I} {ρ : ℕ → ℝ} {oldOrder : ℕ}
  {L : Layout C e r}

/-- A completed controlled chart has every higher-order power
estimate on that very chart. The final inverse Jacobian loss and a
source radius are already paid, and the same transported rooms
supply the higher-order forward and trial estimates. -/
theorem Layout.Controlled.allOrders
    (h : L.Controlled D ρ oldOrder none)
    (jets : ∀ X : Endpoint source, NearBackgroundJets X.field X.anchors.point)
    (decay : Tendsto (C.hitScale ρ) atTop (𝓝 0))
    (units : ∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1) :
    ∀ order : ℕ, ∃ D' : PrefixData I, L.Controlled D' ρ order none := by
  intro order
  obtain ⟨hit,old,records,extra,bounds⟩ := h
  obtain ⟨agree,full,initial,done,inside⟩ := old
  let oldP := D.powers D.shape.length
  let pw := oldP.availableSource + 1
  have large : oldP.availableSource ≤ pw := Nat.le_succ _
  have pwpos : 1 ≤ pw := Nat.succ_pos _
  have fixed : ∀ᶠ a in atTop, ∀ i,
      C.atStart (E.anchors.point a) (Fin.natAdd I.n (C.retention.free i)) =
        X.anchors.point (C.index a) (Fin.natAdd X.n i) :=
    Eventually.of_forall (hit.fixed_inputs)
  have center : ∀ᶠ a in atTop, L.assemble a (L.anchor a) = E.anchors.point a :=
    fixed.mono L.assemble_anchor_of_free
  have room := L.cut_room bounds center units large
  have jac : L.JacobianBound id L.anchor (C.hitScale ρ) oldP.inverseJacobian := by
    obtain ⟨_,_,_,K,_,_,_,hK,near⟩ := bounds
    exact ⟨K,hK,near.mono fun _ h => ⟨h.2.2.2.1,h.2.2.2.2.1⟩⟩
  obtain ⟨p,size,_,condition⟩ := Layout.uniform_condition order pw oldP.inverseJacobian
  have freshBounds : L.Bounds (C.hitScale ρ) order p none :=
    condition L id L.anchor (C.hitScale ρ) E.anchors.point center
      (Tracks.self tendsto_id E.anchors.ordinary_converges) decay units room jac
  let D' : PrefixData I := {D with powers := fun _ => p}
  have generators : C.GeneratorsAt E ρ D' := by
    have g := (done C.changes.length le_rfl).2
    rw [C.stage_last] at g
    exact g
  have completed (j : ℕ) (hj : j ≤ C.changes.length) : C.Completed j ρ order D' := by
    obtain ⟨e',r',M,recs,exos,_⟩ := (C.completed_iff_layout j fixed).mp (done j hj).1
    refine (C.completed_iff_layout j fixed).mpr ⟨e',r',M,recs,exos,?_⟩
    exact C.boundary_forward M fixed units (L.room_at_boundary bounds center units large j)
      (by change pw ≤ p.availableSource; rw [size])
  have first : C.HitRoom I C.earlier ρ (D'.powers 0).availableSource := by
    have read := (completed 0 (Nat.zero_le _)).room
    rw [C.stage_zero,show C.structuralIndex 0 = 0 by simp [Segment.structuralIndex]] at read
    obtain ⟨_,_,h⟩ := read
    exact h
  have gen := C.generatorRoom_of_hits jets decay (units.mono fun _ h => h.1)
    (by change 1 ≤ p.availableSource; rw [size]; exact pwpos) generators first order
  refine ⟨D',hit,PrefixInvariant.of_completed units agree full gen generators completed,records,extra,?_⟩
  exact freshBounds

#print axioms Layout.Controlled.allOrders

end Hilbert16.CleanRoom
