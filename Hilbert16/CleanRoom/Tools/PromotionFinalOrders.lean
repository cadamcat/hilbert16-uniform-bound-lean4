import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActiveBoundaries
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundaryForward
import Hilbert16.CleanRoom.BoundaryPlacement
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CompletedRoom
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.GeneratorRoom
import Hilbert16.CleanRoom.HitRoom
import Hilbert16.CleanRoom.InitialBall
import Hilbert16.CleanRoom.InitialStretch
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixBuild
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.PromotionFinalProfile
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
/-! # All orders on the completed corrected promotion

The corrected lift supplies an actual square inverse and the complete
prefix invariant. Choose the record order of its terminal profile,
while retaining the same square coordinates. The available room and
inverse Jacobian bound then supply every requested order on this
single layout. Source: `05-elimination.tex:627–635,649–673,847–864`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} (M : Layout C 0 r)

/-- The order of the terminal records is read from the completed
profile. The corrected square does not depend on that order, so its
inverse and available room pay all the estimates for this layout. -/
theorem all_orders_from_corrected {D : PrefixData I} {ρ : ℕ → ℝ} {oldOrder : ℕ}
    (regular : M.Regular) (old : PrefixInvariant C D ρ oldOrder)
    (bounds : M.Bounds (C.hitScale ρ) oldOrder (D.powers D.shape.length) none)
    (jets : ∀ X : Endpoint source, NearBackgroundJets X.field X.anchors.point)
    (decay : Tendsto (C.hitScale ρ) atTop (𝓝 0))
    (units : ∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1) :
    ∃ L : Layout C 0 r, L.Regular ∧ ∀ order : ℕ, ∃ D' : PrefixData I, L.Controlled D' ρ order none := by
  obtain ⟨L,perm,records,extra⟩ := M.terminal_profile_layout old
  have sameAnchor : L.anchor = M.anchor := by
    funext a i
    change E.anchors.point a (L.perm (Fin.castAdd X.k i)) = _
    rw [perm]
    rfl
  have sameSquare : L.square = M.square := by
    have sameAssemble : L.assemble = M.assemble := by
      funext a z i
      change Fin.append z (X.field.freeInput (X.anchors.point (C.index a))) (L.perm.symm i) = _
      rw [perm]
      rfl
    funext a z
    change Fin.append (X.field.ordinaryInput (C.input (L.assemble a z))) (unknownBlock z) = _
    rw [sameAssemble]
    rfl
  have reg : L.Regular := ⟨regular.1,regular.2.1,regular.2.2.1,regular.2.2.2.1,by
    rw [sameSquare,sameAnchor]; exact regular.2.2.2.2⟩
  refine ⟨L,reg,fun order => ?_⟩
  obtain ⟨agree,full,initial,done,inside⟩ := old
  let oldP := D.powers D.shape.length
  let pw := oldP.availableSource + 1
  have large : oldP.availableSource ≤ pw := Nat.le_succ _
  have pwpos : 1 ≤ pw := Nat.succ_pos _
  have fixed : ∀ᶠ a in atTop, ∀ i,
      C.atStart (E.anchors.point a) (Fin.natAdd I.n (C.retention.free i)) =
        X.anchors.point (C.index a) (Fin.natAdd X.n i) :=
    Eventually.of_forall regular.1.fixed_inputs
  have center : ∀ᶠ a in atTop, M.assemble a (M.anchor a) = E.anchors.point a :=
    fixed.mono M.assemble_anchor_of_free
  have centerL : ∀ᶠ a in atTop, L.assemble a (L.anchor a) = E.anchors.point a :=
    fixed.mono L.assemble_anchor_of_free
  have room := M.cut_room bounds center units large
  have jac : L.JacobianBound id L.anchor (C.hitScale ρ) oldP.inverseJacobian := by
    rw [JacobianBound,sameSquare,sameAnchor]
    obtain ⟨_,_,_,K,_,_,_,hK,near⟩ := bounds
    exact ⟨K,hK,near.mono fun _ h => ⟨h.2.2.2.1,h.2.2.2.2.1⟩⟩
  obtain ⟨p,size,_,condition⟩ := Layout.uniform_condition order pw oldP.inverseJacobian
  have freshBounds : L.Bounds (C.hitScale ρ) order p none :=
    condition L id L.anchor (C.hitScale ρ) E.anchors.point centerL
      (Tracks.self tendsto_id E.anchors.ordinary_converges) decay units room jac
  let D' : PrefixData I := {D with powers := fun _ => p}
  have generators : C.GeneratorsAt E ρ D' := by
    have g := (done C.changes.length le_rfl).2
    rw [C.stage_last] at g
    exact g
  have completed (j : ℕ) (hj : j ≤ C.changes.length) : C.Completed j ρ order D' := by
    obtain ⟨e',r',N,recs,exos,_⟩ := (C.completed_iff_layout j fixed).mp (done j hj).1
    refine (C.completed_iff_layout j fixed).mpr ⟨e',r',N,recs,exos,?_⟩
    exact C.boundary_forward N fixed units (M.room_at_boundary bounds center units large j)
      (by change pw ≤ p.availableSource; rw [size])
  have first : C.HitRoom I C.earlier ρ (D'.powers 0).availableSource := by
    have read := (completed 0 (Nat.zero_le _)).room
    rw [C.stage_zero,show C.structuralIndex 0 = 0 by simp [Segment.structuralIndex]] at read
    obtain ⟨_,_,h⟩ := read
    exact h
  have gen := C.generatorRoom_of_hits jets decay (units.mono fun _ h => h.1)
    (by change 1 ≤ p.availableSource; rw [size]; exact pwpos) generators first order
  exact ⟨D',regular.1,PrefixInvariant.of_completed units agree full gen generators completed,records,extra,freshBounds⟩

#print axioms all_orders_from_corrected

end Hilbert16.CleanRoom.Layout
