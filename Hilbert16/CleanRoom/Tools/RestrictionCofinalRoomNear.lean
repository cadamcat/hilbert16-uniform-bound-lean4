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
theorem cofinal_product_room_near (test : Space (E.n+E.k) → Prop)
    (holds : ∀ W : PacketRegimeWitness E.field.core, ∀ᶠ a in atTop, test (W.point a)) :
    ∃ (N : ℕ) (U : Set (Space E.n)) (V : Set (Space E.k))
      (cut : Stage.cuttable E.slots U V),
      (∀ a, E.anchors.point (a+N) ∈ productSet U V) ∧
      (∀ x ∈ productSet U V, test x) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ a in atTop, ∀ x ∈ E.field.core.realDomain,
        dist x (E.anchors.point (a+N)) < ε → x ∈ productSet U V := by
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
  refine ⟨N,U,V,cut,points,?_,?_⟩
  · intro x hx
    obtain ⟨a,near⟩ := mem_iUnion.mp hx.2.2
    apply (tail _ (Nat.le_add_left _ _)).1 x (inside.2.2.2 hx)
    · intro j
      exact (dist_le_pi_dist (E.field.ordinaryInput x) E.b j).trans_lt (mem_ball.mp hx.1.2)
    · intro j
      have d := (dist_le_pi_dist (E.field.freeInput x) (E.field.freeInput (E.anchors.point (a+N))) j).trans_lt (mem_ball.mp near)
      rw [Real.dist_eq] at d
      exact d.le
  · let ε := min (r/2) 1
    have hε : 0 < ε := lt_min (half_pos hr) one_pos
    refine ⟨ε,hε,?_⟩
    have near := (E.anchors.ordinary_converges.comp
      ((strict.tendsto_atTop))).eventually (ball_mem_nhds _ (half_pos hr))
    filter_upwards [near] with a ha x hx hd
    have hOrd : dist (E.field.ordinaryInput x) (E.field.ordinaryInput (E.anchors.point (a+N))) ≤
        dist x (E.anchors.point (a+N)) := by
      apply (dist_pi_le_iff dist_nonneg).mpr
      intro j
      exact dist_le_pi_dist _ _ (Fin.castAdd E.k j)
    have hFree : dist (E.field.freeInput x) (E.field.freeInput (E.anchors.point (a+N))) ≤
        dist x (E.anchors.point (a+N)) := by
      apply (dist_pi_le_iff dist_nonneg).mpr
      intro j
      exact dist_le_pi_dist _ _ (Fin.natAdd E.n j)
    obtain ⟨ho,hf⟩ := (E.field.core.real_domain_product _).mp hx
    refine ⟨⟨ho,?_⟩,⟨hf,?_⟩⟩
    · apply mem_ball.mpr
      have h := dist_triangle (E.field.ordinaryInput x) (E.field.ordinaryInput (E.anchors.point (a+N))) E.b
      have one := hOrd.trans_lt (hd.trans_le (min_le_left _ _))
      change dist (E.field.ordinaryInput (E.anchors.point (a+N))) E.b < r/2 at ha
      change dist (E.field.ordinaryInput x) E.b < r
      linarith
    · exact mem_iUnion.mpr ⟨a,mem_ball.mpr (hFree.trans_lt (hd.trans_le (min_le_right _ _)))⟩

#print axioms cofinal_product_room_near

end Hilbert16.CleanRoom.Endpoint
