import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestedReadings
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.ReadsAcross
import Hilbert16.CleanRoom.Tools.SameStageReads
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.Tools.SlicesOfCuts
import Hilbert16.CleanRoom.UnusedFree
/-! # Retained readings across the original free inputs from the slices

When the free rooms of the old and the new chart hold the slice boxes of one
radius about their anchors, a retest in the same stage reads the old chart
across every free input outside the original ones. The closed slice box of
half the radius is compact, so an open free room which holds the slice box
holds every point within half the radius whose original free inputs are near
those of the anchor, for one nearness at each anchor. About a late anchor of the
new chart, the box of points with the ordinary inputs near the ordinary limit,
the new free inputs at the anchor, the retained ones within half the radius
and the original ones within that nearness is convex, lies in the new real
domain, and is carried into the old real domain. The readings hold on it by
the identity theorem, and at the other values of the new free inputs since the
unused slots do not depend on them.
Source: `04-calculus.tex:1112–1114,1121–1135`, `05-elimination.tex:84–98,256–262,624–626`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- An open set which holds the slice box of a radius about a point holds, for
one nearness, every point within half the radius whose fixed coordinates are
near those of the point. -/
theorem sliceBox_tube {k₀ k : ℕ} {free : Fin k₀ → Fin k} {O : Set (Space k)} (hO : IsOpen O)
    {y : Space k} {R : ℝ} (hR : 0 < R) (h : sliceBox free y R ⊆ O) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : Space k, dist v y < R / 2 →
      (∀ i, dist (v (free i)) (y (free i)) < δ) → v ∈ O := by
  classical
  have closed : IsClosed {v : Space k | ∀ i, v (free i) = y (free i)} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun i => isClosed_eq (continuous_apply _) continuous_const
  have hK : IsCompact (closedBall y (R / 2) ∩ {v : Space k | ∀ i, v (free i) = y (free i)}) :=
    (isCompact_closedBall y (R / 2)).inter_right closed
  have sub : closedBall y (R / 2) ∩ {v : Space k | ∀ i, v (free i) = y (free i)} ⊆ O :=
    fun v hv => h ⟨(mem_closedBall.mp hv.1).trans_lt (half_lt_self hR), hv.2⟩
  obtain ⟨δ, hδ, thick⟩ := hK.exists_thickening_subset_open hO sub
  refine ⟨δ, hδ, fun v hv near => thick ?_⟩
  let u : Space k := fun l => if l ∈ range free then y l else v l
  have hu : u ∈ closedBall y (R / 2) ∩ {v : Space k | ∀ i, v (free i) = y (free i)} := by
    refine ⟨mem_closedBall.mpr ((dist_pi_le_iff (half_pos hR).le).mpr fun l => ?_), ?_⟩
    · by_cases hl : l ∈ range free
      · simp only [u, if_pos hl, dist_self]
        exact (half_pos hR).le
      · simp only [u, if_neg hl]
        exact (dist_le_pi_dist v y l).trans hv.le
    · rw [mem_setOf_eq]
      intro i
      simp only [u, if_pos (show free i ∈ range free from ⟨i, rfl⟩)]
  rw [mem_thickening_iff]
  refine ⟨u, hu, (dist_pi_lt_iff hδ).mpr fun l => ?_⟩
  by_cases hl : l ∈ range free
  · obtain ⟨i, rfl⟩ := hl
    simp only [u, if_pos (show free i ∈ range free from ⟨i, rfl⟩)]
    exact near i
  · simp only [u, if_neg hl, dist_self]
    exact hδ

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I : Endpoint source}

namespace Retention

/-- A retest whose two charts hold the slices about their anchors reads the old
chart across the free inputs outside the original ones, at every width bounded
by one. -/
theorem Starts.readsAcross_root {p : Retention X I} {s : ℕ → ℕ} (start : p.Starts s)
    (slicesX : ∃ R : ℝ, 0 < R ∧ ∀ᶠ a in atTop,
      sliceBox X.oldFree (X.field.freeInput (X.anchors.point a)) R ⊆ X.field.core.freeDomain)
    (slicesI : ∃ R : ℝ, 0 < R ∧ ∀ᶠ a in atTop,
      sliceBox I.oldFree (I.field.freeInput (I.anchors.point a)) R ⊆ I.field.core.freeDomain)
    {w : ℕ → ℝ} (bound : ∀ᶠ a in atTop, 0 ≤ w a ∧ w a ≤ 1) (π : ℕ) :
    p.ReadsAcross X.oldFree w π := by
  classical
  rcases start with ⟨rfl, ep, _⟩ | rest
  · obtain rfl := eq_of_heq ep
    refine ⟨1, 1, one_pos, one_pos, Eventually.of_forall fun _ => ⟨1, one_pos, ?_⟩⟩
    intro x hx _ _ _
    rw [reads, identity_project]
    exact ⟨hx, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨hs, proj, _, _, _⟩ := rest.1.1
  obtain ⟨RX, hRX, sX⟩ := slicesX
  obtain ⟨RI, hRI, sI⟩ := slicesI
  have hR : 0 < min RX RI := lt_min hRX hRI
  obtain ⟨ρI, hρI, ballI⟩ := Metric.mem_nhds_iff.mp
    (I.field.core.ordinaryDomain_open.mem_nhds I.field.core.ordinary_contains)
  obtain ⟨ρX, hρX, ballX⟩ := Metric.mem_nhds_iff.mp
    (X.field.core.ordinaryDomain_open.mem_nhds X.field.core.ordinary_contains)
  have hρ : 0 < min ρI ρX := lt_min hρI hρX
  have ordP : ∀ y : Space (I.n + I.k),
      X.field.ordinaryInput (p.project y) = fun i => I.field.ordinaryInput y (p.ordinary i) :=
    fun y => funext fun i => by simp only [RealPacketField.ordinaryInput, project, Fin.append_left]
  have freeP : ∀ y : Space (I.n + I.k),
      X.field.freeInput (p.project y) = fun j => I.field.freeInput y (p.free j) :=
    fun y => funext fun j => by simp only [RealPacketField.freeInput, project, Fin.append_right]
  refine ⟨min ρI ρX, min RX RI / 2, hρ, half_pos hR, ?_⟩
  filter_upwards [rest.1.1.reads_on, proj, sI, hs.tendsto_atTop.eventually sX, bound,
    I.anchors.ordinary_converges.eventually (ball_mem_nhds _ hρ)] with a hread hproj hsI hsX hw hord
  obtain ⟨δI, hδI, tubeI⟩ := sliceBox_tube I.field.core.freeDomain_open hR
    ((sliceBox_mono (min_le_right _ _)).trans hsI)
  obtain ⟨δX, hδX, tubeX⟩ := sliceBox_tube X.field.core.freeDomain_open hR
    ((sliceBox_mono (min_le_left _ _)).trans hsX)
  have hδ : 0 < min δI δX := lt_min hδI hδX
  let S : Set (Space (I.n + I.k)) := {y | dist (I.field.ordinaryInput y) I.b < min ρI ρX ∧
    (∀ l, l ∉ range p.free → I.field.freeInput y l = I.field.freeInput (I.anchors.point a) l) ∧
    (∀ j, dist (I.field.freeInput y (p.free j))
      (I.field.freeInput (I.anchors.point a) (p.free j)) < min RX RI / 2) ∧
    ∀ i, dist (I.field.freeInput y (p.free (X.oldFree i)))
      (I.field.freeInput (I.anchors.point a) (p.free (X.oldFree i))) < min δI δX}
  have conv : Convex ℝ S := by
    intro u hu v hv c d hc hd hcd
    refine ⟨?_, fun l hl => ?_, fun j => ?_, fun i => ?_⟩
    · exact mem_ball.mp (convex_ball _ _ (mem_ball.mpr hu.1) (mem_ball.mpr hv.1) hc hd hcd)
    · change c * I.field.freeInput u l + d * I.field.freeInput v l = _
      rw [hu.2.1 l hl, hv.2.1 l hl, ← add_mul, hcd, one_mul]
    · exact mem_ball.mp (convex_ball _ _ (mem_ball.mpr (hu.2.2.1 j)) (mem_ball.mpr (hv.2.2.1 j)) hc hd hcd)
    · exact mem_ball.mp (convex_ball _ _ (mem_ball.mpr (hu.2.2.2 i)) (mem_ball.mpr (hv.2.2.2 i)) hc hd hcd)
  have mem₀ : I.anchors.point a ∈ S :=
    ⟨mem_ball.mp hord, fun _ _ => rfl, fun _ => (dist_self _).trans_lt (half_pos hR),
      fun _ => (dist_self _).trans_lt hδ⟩
  have inI : S ⊆ I.field.core.realDomain := by
    intro y hy
    apply (I.field.core.real_domain_product _).mpr
    refine ⟨ballI (mem_ball.mpr (hy.1.trans_le (min_le_left _ _))), tubeI (I.field.freeInput y) ?_ ?_⟩
    · rw [dist_pi_lt_iff (half_pos hR)]
      intro l
      by_cases hl : l ∈ range p.free
      · obtain ⟨j, rfl⟩ := hl
        exact hy.2.2.1 j
      · rw [hy.2.1 l hl, dist_self]
        exact half_pos hR
    · intro i
      rw [← p.oldFree i]
      exact (hy.2.2.2 i).trans_le (min_le_left _ _)
  have inX : S ⊆ p.project ⁻¹' X.field.core.realDomain := by
    intro y hy
    apply (X.field.core.real_domain_product _).mpr
    constructor
    · show X.field.ordinaryInput (p.project y) ∈ X.field.core.ordinaryDomain
      rw [ordP]
      apply ballX
      apply mem_ball.mpr
      refine lt_of_le_of_lt ((dist_pi_le_iff dist_nonneg).mpr fun i => ?_) (hy.1.trans_le (min_le_right _ _))
      rw [← p.base i]
      exact dist_le_pi_dist (I.field.ordinaryInput y) I.b (p.ordinary i)
    · show X.field.freeInput (p.project y) ∈ X.field.core.freeDomain
      rw [freeP]
      apply tubeX
      · rw [← hproj, freeP, dist_pi_lt_iff (half_pos hR)]
        exact hy.2.2.1
      · intro i
        rw [← hproj, freeP]
        exact (hy.2.2.2 i).trans_le (min_le_right _ _)
  have readS := hread S conv.isPreconnected mem₀ inI inX
  refine ⟨min δI δX, hδ, fun x hx ord root box => ?_⟩
  let v : Space I.k := fun l =>
    if l ∈ range p.free then I.field.freeInput x l else I.field.freeInput (I.anchors.point a) l
  let y : Space (I.n + I.k) := Fin.append (I.field.ordinaryInput x) v
  have same : I.field.ordinaryInput y = I.field.ordinaryInput x :=
    funext fun i => Fin.append_left _ _ i
  have free : I.field.freeInput y = v := funext fun i => Fin.append_right _ _ i
  have hyS : y ∈ S := by
    refine ⟨?_, fun l hl => ?_, fun j => ?_, fun i => ?_⟩
    · rw [same]
      exact ord
    · rw [free]
      simp only [v, if_neg hl]
    · rw [free]
      simp only [v, if_pos (show p.free j ∈ range p.free from ⟨j, rfl⟩)]
      exact (box j).trans_le (mul_le_of_le_one_right (half_pos hR).le (pow_le_one₀ hw.1 hw.2))
    · rw [free]
      simp only [v, if_pos (show p.free (X.oldFree i) ∈ range p.free from ⟨_, rfl⟩)]
      exact root i
  have pair : FreePair (range p.free) x y := by
    refine ⟨fun i => (congrFun same i).symm, fun i hi => ?_⟩
    exact ((congrFun free i).trans (if_pos hi)).symm
  exact reads.of_retained (y := y) (readS y hyS) (Or.inr rest) hx (inI hyS) pair

/-- The same readings when both histories keep the slices of their cuts. -/
theorem Starts.readsAcross_root_of_cuts {p : Retention X I} {s : ℕ → ℕ} (start : p.Starts s)
    (cutsX : X.history.chain.cutsKeepSlices) (cutsI : I.history.chain.cutsKeepSlices)
    {w : ℕ → ℝ} (bound : ∀ᶠ a in atTop, 0 ≤ w a ∧ w a ≤ 1) (π : ℕ) :
    p.ReadsAcross X.oldFree w π :=
  start.readsAcross_root (X.slices_of_cuts cutsX) (I.slices_of_cuts cutsI) bound π

/-- Readings across a family give readings across every family which holds it. -/
theorem ReadsAcross.of_covers {p : Retention X I} {kF kG : ℕ} {fr : Fin kF → Fin X.k}
    {fg : Fin kG → Fin X.k} {w : ℕ → ℝ} {π : ℕ} (h : p.ReadsAcross fr w π)
    (cover : ∀ i, ∃ j, fg j = fr i) : p.ReadsAcross fg w π := by
  obtain ⟨r, c, hr, hc, ev⟩ := h
  refine ⟨r, c, hr, hc, ev.mono fun a ha => ?_⟩
  obtain ⟨ε, hε, applyAt⟩ := ha
  refine ⟨ε, hε, fun x hx ord near box => applyAt x hx ord (fun i => ?_) box⟩
  obtain ⟨j, hj⟩ := cover i
  rw [← hj]
  exact near j

/-- Readings across the original free inputs give readings across every family
which holds them. -/
theorem ReadsAcross.of_root {p : Retention X I} {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]
    {w : ℕ → ℝ} {π : ℕ} (h : p.ReadsAcross X.oldFree w π) : p.ReadsAcross fr w π :=
  h.of_covers Endpoint.CoversRoot.covers

end Retention

#print axioms sliceBox_tube
#print axioms Retention.Starts.readsAcross_root
#print axioms Retention.Starts.readsAcross_root_of_cuts
#print axioms Retention.ReadsAcross.of_covers
#print axioms Retention.ReadsAcross.of_root

end Hilbert16.CleanRoom
