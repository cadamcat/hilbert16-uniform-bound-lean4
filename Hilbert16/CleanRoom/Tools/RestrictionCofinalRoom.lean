import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.RealRestriction
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-! # A common product room for an eventual regime identity -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} (E : Endpoint source)

/-- An identity valid eventually on every admitted regime can be made
valid on the entire product room of an actual selected and narrowed
chart. The selection is only a tail, and the new room contains its
actual reference points. -/
theorem cofinal_product_room (test : Space (E.n+E.k) → Prop)
    (holds : ∀ W : PacketRegimeWitness E.field.core, ∀ᶠ a in atTop, test (W.point a)) :
    ∃ (N : ℕ) (U : Set (Space E.n)) (V : Set (Space E.k))
      (cut : Stage.cuttable E.slots U V),
      (∀ a, E.anchors.point (a+N) ∈ productSet U V) ∧
      ∀ x ∈ productSet U V, test x := by
  obtain ⟨r,hr,box⟩ := ordinary_free_box E.anchors test holds 1
  let U := E.field.core.ordinaryDomain ∩ ball E.b r
  have openU : IsOpen U := E.field.core.ordinaryDomain_open.inter isOpen_ball
  have base : E.b ∈ U := ⟨E.field.core.ordinary_contains,mem_ball_self hr⟩
  have ord := E.anchors.ordinary_converges.eventually (openU.mem_nhds base)
  obtain ⟨N,tail⟩ := eventually_atTop.mp (box.and ord)
  let V := E.field.core.freeDomain ∩ ⋃ a : ℕ, ball (E.field.freeInput (E.anchors.point (a+N))) 1
  have openV : IsOpen V := E.field.core.freeDomain_open.inter (isOpen_iUnion fun _ => isOpen_ball)
  have inside : Inside E.field.core U V := ⟨openU,base,openV,fun x hx =>
    (E.field.core.real_domain_product _).mpr ⟨hx.1.1,hx.2.1⟩⟩
  have points (a : ℕ) : E.anchors.point (a+N) ∈ productSet U V := by
    refine ⟨(tail _ (Nat.le_add_left _ _)).2, ((E.field.core.real_domain_product _).mp
      (E.anchors.admissible _)).2, ?_⟩
    exact mem_iUnion.mpr ⟨a,mem_ball_self one_pos⟩
  let strict : StrictMono (fun a : ℕ => a+N) := fun _ _ hab => Nat.add_lt_add_right hab _
  let selected := E.selectAnchors (fun a => a+N) strict
  have cut : Stage.cuttable E.slots U V := selected.history.restrictions U V inside points
  refine ⟨N,U,V,cut,points,?_⟩
  intro x hx
  obtain ⟨a,near⟩ := mem_iUnion.mp hx.2.2
  apply (tail _ (Nat.le_add_left _ _)).1 x (inside.2.2.2 hx)
  · intro j
    exact (dist_le_pi_dist (E.field.ordinaryInput x) E.b j).trans_lt (mem_ball.mp hx.1.2)
  · intro j
    have d := (dist_le_pi_dist (E.field.freeInput x) (E.field.freeInput (E.anchors.point (a+N))) j).trans_lt (mem_ball.mp near)
    rw [Real.dist_eq] at d
    exact d.le

#print axioms cofinal_product_room

end Hilbert16.CleanRoom.Endpoint
