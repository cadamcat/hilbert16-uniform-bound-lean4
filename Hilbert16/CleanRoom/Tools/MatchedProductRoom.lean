import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.CallSites
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.RealRestriction
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.RestrictionCofinalRoom
import Hilbert16.CleanRoom.Tools.RestrictionTailRoom
/-! # The common product room with retained free inputs fixed

A comparison on every admitted regime becomes an identity on a
selected product room. Intersect the free room with the retained
admission requirement. Power-sized balls that hold the retained free
coordinates fixed are still available after this cut.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:495–506,636–649`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected room gives the comparison throughout its product
and preserves the preassigned power room on slices respecting the
retained free admissibility. -/
theorem matched_product_room (E : Endpoint source) (test : Space (E.n+E.k) → Prop)
    (W₀ : Set (Space E.k)) (openW₀ : IsOpen W₀)
    (anchors : ∀ᶠ a in atTop, E.field.freeInput (E.anchors.point a) ∈ W₀)
    (holds : ∀ W : PacketRegimeWitness E.field.core, ∀ᶠ a in atTop,
      E.field.freeInput (W.point a) ∈ W₀ → test (W.point a)) :
    ∃ (N : ℕ) (U : Set (Space E.n)) (V : Set (Space E.k))
      (cut : Stage.cuttable E.slots U V),
      (∀ a, E.anchors.point (a+N) ∈ productSet U V) ∧
      (∀ x ∈ productSet U V, test x) ∧
      ∀ {k' : ℕ} (f : Fin k' → Fin E.k) (ρ : ℕ → ℝ) (pw : ℕ),
        (∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1) →
        (∀ᶠ a in atTop, ∀ x ∈ frozenSlice f E.anchors.point a, E.field.freeInput x ∈ W₀) →
        RoomIn E.anchors.point ρ pw (frozenSlice f E.anchors.point) E.field.core.realDomain →
        RoomIn E.anchors.point ρ pw (frozenSlice f E.anchors.point) (productSet U V) := by
  obtain ⟨r,hr,box⟩ := ordinary_free_box E.anchors
    (fun x => E.field.freeInput x ∈ W₀ → test x) holds 1
  let U := E.field.core.ordinaryDomain ∩ ball E.b r
  have openU : IsOpen U := E.field.core.ordinaryDomain_open.inter isOpen_ball
  have base : E.b ∈ U := ⟨E.field.core.ordinary_contains,mem_ball_self hr⟩
  have ord := E.anchors.ordinary_converges.eventually (openU.mem_nhds base)
  obtain ⟨N,tail⟩ := eventually_atTop.mp (box.and (ord.and anchors))
  let V := (E.field.core.freeDomain ∩ W₀) ∩ ⋃ a : ℕ, ball (E.field.freeInput (E.anchors.point (a+N))) 1
  have openV : IsOpen V := (E.field.core.freeDomain_open.inter openW₀).inter (isOpen_iUnion fun _ => isOpen_ball)
  have inside : Inside E.field.core U V := ⟨openU,base,openV,fun x hx =>
    (E.field.core.real_domain_product _).mpr ⟨hx.1.1,hx.2.1.1⟩⟩
  have points (a : ℕ) : E.anchors.point (a+N) ∈ productSet U V := by
    refine ⟨(tail _ (Nat.le_add_left _ _)).2.1,
      ⟨((E.field.core.real_domain_product _).mp (E.anchors.admissible _)).2,
        (tail _ (Nat.le_add_left _ _)).2.2⟩,?_⟩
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
    · exact hx.2.1.2
  · intro k' f ρ pw unit admitted room
    obtain ⟨c,hc,old⟩ := room
    let c' := min c (min 1 (r/2))
    have hc' : 0 < c' := lt_min hc (lt_min one_pos (by linarith))
    refine ⟨c',hc',?_⟩
    filter_upwards [unit,admitted,old,eventually_ge_atTop N,
      E.anchors.ordinary_converges.eventually (ball_mem_nhds _ (show 0 < r/2 by linarith))] with a un free room ha ord
    intro x hx
    have bound : ρ a ^ pw ≤ 1 := pow_le_one₀ un.1 un.2
    have hnonneg : 0 ≤ ρ a ^ pw := pow_nonneg un.1 _
    have small : dist x (E.anchors.point a) < c' * ρ a ^ pw := hx.1
    have oldInside := room ⟨small.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hnonneg),hx.2⟩
    obtain ⟨op,fr⟩ := (E.field.core.real_domain_product _).mp oldInside
    have ordClose : dist (E.field.ordinaryInput x) (E.field.ordinaryInput (E.anchors.point a)) ≤ dist x (E.anchors.point a) := by
      rw [dist_eq_norm,dist_eq_norm]
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro j
      exact norm_le_pi_norm (x - E.anchors.point a) (Fin.castAdd E.k j)
    have freeClose : dist (E.field.freeInput x) (E.field.freeInput (E.anchors.point a)) ≤ dist x (E.anchors.point a) := by
      rw [dist_eq_norm,dist_eq_norm]
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro j
      exact norm_le_pi_norm (x - E.anchors.point a) (Fin.natAdd E.n j)
    have shrunk : dist x (E.anchors.point a) < c' := small.trans_le (mul_le_of_le_one_right hc'.le bound)
    have ordBound : dist x (E.anchors.point a) < r/2 := shrunk.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have freeBound : dist x (E.anchors.point a) < 1 := shrunk.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have idx : a-N+N = a := Nat.sub_add_cancel ha
    refine ⟨⟨op,mem_ball.mpr ((dist_triangle (E.field.ordinaryInput x) (E.field.ordinaryInput (E.anchors.point a)) E.b).trans_lt ?_)⟩,⟨fr,free x hx.2⟩,?_⟩
    · have hord := mem_ball.mp ord
      have h := ordClose.trans_lt ordBound
      change dist (E.field.ordinaryInput (E.anchors.point a)) E.b < r / 2 at hord
      linarith
    · apply mem_iUnion.mpr
      refine ⟨a-N,?_⟩
      rw [idx]
      exact mem_ball.mpr (freeClose.trans_lt freeBound)

#print axioms matched_product_room

end Hilbert16.CleanRoom.Endpoint
