import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.ReadingNeighborhood
import Hilbert16.CleanRoom.Room
/-! # A product room for an exact retained reading

Take a single ordinary ball and a union of free neighborhoods.
On a slice fixing the old free coordinates, a fixed radius about
each late anchor still fits into this restriction of the real room.
The radius on the other slices may vary with the anchor.
Source: `04-calculus.tex:223–241,1107–1137`, `05-elimination.tex:383–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k f : ℕ} {F : FlagSignature m k} {b : Space n}
  {K : PacketCore T F n b} (A : PacketRegimeWitness K)

/-- The product room with the radius of the readings given: the ordinary ball has
radius two thirds of it, and the free room contains every free point of the free
domain about which the test holds on the ordinary ball. -/
theorem product_reading_room_at (free : Fin f → Fin k) (test : Space (n + k) → Prop)
    (c : ℝ) (hc : 0 < c) (tail : ∀ᶠ t in atTop, ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ K.realDomain, dist x (A.point t) < c →
      (∀ j, dist (packetFreeInput x (free j)) (packetFreeInput (A.point t) (free j)) < ε) →
      test x) :
    ∃ (U : Set (Space n)) (W : Set (Space k)) (δ : ℝ),
      Inside K U W ∧ (∀ x ∈ productSet U W, test x) ∧ 0 < δ ∧
      (∀ᶠ t in atTop, ∀ x ∈ K.realDomain, dist x (A.point t) < δ →
        x ∈ frozenSlice free A.point t → x ∈ productSet U W) ∧
      δ = c / 3 ∧ (∀ y ∈ U, y ∈ K.ordinaryDomain ∧ dist y b < 2 * δ) ∧
      ∀ v ∈ K.freeDomain, (∀ᶠ v' in 𝓝 v, ∀ x : Space (n + k), packetOrdinaryInput x ∈ U →
        packetFreeInput x = v' → test x) → v ∈ W := by
  let δ := c / 3
  have pos : 0 < δ := by unfold δ; positivity
  let U := K.ordinaryDomain ∩ ball b (2 * δ)
  let good := {v : Space k | v ∈ K.freeDomain ∧
    ∀ x : Space (n + k), packetOrdinaryInput x ∈ U → packetFreeInput x = v → test x}
  have sub : productSet U (interior good) ⊆ K.realDomain := by
    intro x hx
    exact (K.real_domain_product x).mpr ⟨hx.1.1, (interior_subset hx.2).1⟩
  have charW : ∀ v ∈ K.freeDomain, (∀ᶠ v' in 𝓝 v, ∀ x : Space (n + k), packetOrdinaryInput x ∈ U →
      packetFreeInput x = v' → test x) → v ∈ interior good := by
    intro v hv near
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [K.freeDomain_open.mem_nhds hv, near] with v' h₁ h₂
    exact ⟨h₁, h₂⟩
  refine ⟨U, interior good, δ,
    ⟨K.ordinaryDomain_open.inter isOpen_ball,
      ⟨K.ordinary_contains, mem_ball_self (by positivity)⟩, isOpen_interior, sub⟩,
    fun x hx => (interior_subset hx.2).2 x hx.1 rfl, pos, ?_, rfl, fun y hy => ⟨hy.1, mem_ball.mp hy.2⟩, charW⟩
  have ord : ∀ᶠ t in atTop, dist (packetOrdinaryInput (A.point t)) b < δ :=
    A.ordinary_converges.eventually (ball_mem_nhds _ pos)
  filter_upwards [tail, ord] with t hi ho x hx near fixed
  obtain ⟨ε, hε, applyAt⟩ := hi
  have dom := (K.real_domain_product x).mp hx
  have le : dist (packetOrdinaryInput x) (packetOrdinaryInput (A.point t)) ≤ dist x (A.point t) :=
    (dist_pi_le_iff dist_nonneg).mpr fun i => dist_le_pi_dist _ _ (Fin.castAdd k i)
  have le' : dist (packetFreeInput x) (packetFreeInput (A.point t)) ≤ dist x (A.point t) :=
    (dist_pi_le_iff dist_nonneg).mpr fun i => dist_le_pi_dist _ _ (Fin.natAdd n i)
  refine ⟨⟨dom.1, mem_ball.mpr ((dist_triangle _ (packetOrdinaryInput (A.point t)) _).trans_lt ?_)⟩, ?_⟩
  · rw [two_mul]
    exact add_lt_add (le.trans_lt near) ho
  change packetFreeInput x ∈ interior good
  rw [mem_interior_iff_mem_nhds]
  have close : ∀ᶠ v in 𝓝 (packetFreeInput x), ∀ j,
      dist (v (free j)) (packetFreeInput (A.point t) (free j)) < ε := by
    filter_upwards [ball_mem_nhds _ hε] with v hv j
    rw [show packetFreeInput (A.point t) (free j) = packetFreeInput x (free j) from (fixed j).symm]
    exact (dist_le_pi_dist _ _ _).trans_lt (mem_ball.mp hv)
  have small : dist (packetFreeInput x) (packetFreeInput (A.point t)) < c :=
    (le'.trans_lt near).trans (by unfold δ; linarith)
  filter_upwards [K.freeDomain_open.mem_nhds dom.2, close,
    isOpen_ball.mem_nhds (mem_ball.mpr small)] with v hv he hs
  refine ⟨hv, fun y hy eq => ?_⟩
  have mem : y ∈ K.realDomain := (K.real_domain_product y).mpr ⟨hy.1, show packetFreeInput y ∈ K.freeDomain by rwa [eq]⟩
  apply applyAt y mem
  · have h1 : dist (packetOrdinaryInput y) (packetOrdinaryInput (A.point t)) < c := by
      refine (dist_triangle _ b _).trans_lt ?_
      rw [dist_comm b]
      exact (add_lt_add (mem_ball.mp hy.2) ho).trans_eq (by unfold δ; ring)
    rw [dist_pi_lt_iff hc]
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact (dist_pi_lt_iff hc).mp h1 j
    · exact (dist_pi_lt_iff hc).mp (show dist (packetFreeInput y)
        (packetFreeInput (A.point t)) < c by rw [eq]; exact mem_ball.mp hs) j
  · rw [eq]
    exact he

theorem product_reading_room (free : Fin f → Fin k) (test : Space (n + k) → Prop)
    (room : ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in atTop, ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ K.realDomain, dist x (A.point t) < c →
      (∀ j, dist (packetFreeInput x (free j)) (packetFreeInput (A.point t) (free j)) < ε) →
      test x) :
    ∃ (U : Set (Space n)) (W : Set (Space k)) (δ : ℝ),
      Inside K U W ∧ (∀ x ∈ productSet U W, test x) ∧ 0 < δ ∧
      ∀ᶠ t in atTop, ∀ x ∈ K.realDomain, dist x (A.point t) < δ →
        x ∈ frozenSlice free A.point t → x ∈ productSet U W := by
  obtain ⟨c, hc, tail⟩ := room
  obtain ⟨U, W, δ, inside, reads, pos, cut, _⟩ := product_reading_room_at A free test c hc tail
  exact ⟨U, W, δ, inside, reads, pos, cut⟩

#print axioms product_reading_room_at
#print axioms product_reading_room

end Hilbert16.CleanRoom
