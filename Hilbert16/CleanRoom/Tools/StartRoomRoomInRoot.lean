import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.SlicesOfCuts
import Hilbert16.CleanRoom.Tools.StartRoomAlong
import Hilbert16.CleanRoom.Tools.StartRoomRoomIn
/-! # The power room of a start with only the original free inputs fixed

When the explicit cuts of the old chart keep the slices about its anchors, the
old chart holds the slice box of one radius about the free inputs of its
anchors, with its original free inputs fixed. On the slice of the original free
inputs of the end, the retained free inputs of a point near an anchor lie in
such a slice box about the free inputs of an anchor of the old chart, and so
does the segment from those of the anchor, since the slice box is convex. The
start room then gives the free part of the power room with only the original
free inputs fixed, and the ordinary part is open about the ordinary limit.
Source: `04-calculus.tex:1121–1125`, `05-elimination.tex:84–98,598–605,623–626,645–647`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- A slice box is convex. -/
theorem sliceBox_convex {k₀ k : ℕ} (free : Fin k₀ → Fin k) (y : Space k) (R : ℝ) :
    Convex ℝ (sliceBox free y R) := by
  intro u hu v hv s t hs ht hst
  refine ⟨mem_ball.mp ((convex_ball y R) (mem_ball.mpr hu.1) (mem_ball.mpr hv.1) hs ht hst), fun i => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hu.2 i, hv.2 i, ← add_mul, hst, one_mul]

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A start room along a clock gives the power room about the anchors along that
clock on the slice of the original free inputs, when the explicit cuts of the
old chart keep the slices about its anchors. -/
theorem Retention.StartRoomAlong.roomIn_root {X W : Endpoint source} {q : Retention X W} {s : ℕ → ℕ}
    (st : q.Starts s) (cuts : X.history.chain.cutsKeepSlices) {clock : ℕ → ℕ}
    {σ : ℕ → ℝ} (room : q.StartRoomAlong clock σ) (hc : StrictMono clock) (pos : ∀ a, 0 < σ a)
    (small : ∀ a, σ a ≤ 1) :
    ∃ pw : ℕ, 1 ≤ pw ∧ RoomIn (W.anchors.point ∘ clock) σ pw (frozenSlice W.oldFree (W.anchors.point ∘ clock))
      W.field.core.realDomain := by
  have hs : Tendsto s atTop atTop := by
    rcases st with ⟨_, _, rfl⟩ | ⟨matched, _⟩
    · exact tendsto_id
    · exact matched.1.1.tendsto_atTop
  obtain ⟨c, power, hc0, ev⟩ := room
  obtain ⟨R, hR, slices⟩ := X.slices_of_cuts cuts
  obtain ⟨r, hr, ball⟩ := Metric.mem_nhds_iff.mp
    (W.field.core.ordinaryDomain_open.mem_nhds W.field.core.ordinary_contains)
  have hρ : 0 < min (min c R) (r/2) := lt_min (lt_min hc0 hR) (half_pos hr)
  refine ⟨max power 1, le_max_right _ _, min (min c R) (r/2), hρ, ?_⟩
  filter_upwards [ev, hc.tendsto_atTop.eventually st.project_anchors,
    hc.tendsto_atTop.eventually (hs.eventually slices),
    hc.tendsto_atTop.eventually (W.anchors.ordinary_converges.eventually (ball_mem_nhds _ (half_pos hr)))]
    with a hroom hproj₀ hslice₀ near x hx
  have hproj : q.project (W.anchors.point (clock a)) = X.anchors.point (s (clock a)) := hproj₀
  have hslice : sliceBox X.oldFree (X.field.freeInput (X.anchors.point (s (clock a)))) R ⊆
      X.field.core.freeDomain := hslice₀
  obtain ⟨dx, frozen⟩ := hx
  have dx' : dist x (W.anchors.point (clock a)) < min (min c R) (r/2) * σ a ^ max power 1 := mem_ball.mp dx
  have powle : σ a ^ max power 1 ≤ 1 := pow_le_one₀ (pos a).le (small a)
  have powle' : σ a ^ max power 1 ≤ σ a ^ power :=
    pow_le_pow_of_le_one (pos a).le (small a) (le_max_left _ _)
  have dfree : dist (W.field.freeInput x) (W.field.freeInput (W.anchors.point (clock a))) ≤
      dist x (W.anchors.point (clock a)) :=
    (dist_pi_le_iff dist_nonneg).mpr fun j => dist_le_pi_dist _ _ (Fin.natAdd _ j)
  have radR : min (min c R) (r/2) * σ a ^ max power 1 ≤ R :=
    (mul_le_of_le_one_right hρ.le powle).trans ((min_le_left _ _).trans (min_le_right _ _))
  apply (W.field.core.real_domain_product _).mpr
  constructor
  · apply ball
    apply mem_ball.mpr
    have d : dist (fun j => x (Fin.castAdd W.k j)) (fun j => W.anchors.point (clock a) (Fin.castAdd W.k j)) ≤
        dist x (W.anchors.point (clock a)) :=
      (dist_pi_le_iff dist_nonneg).mpr fun j => dist_le_pi_dist _ _ (Fin.castAdd _ j)
    have bound : min (min c R) (r/2) * σ a ^ max power 1 ≤ r/2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg (pos a).le _)).trans
        (mul_le_of_le_one_right (half_pos hr).le powle)
    exact (dist_triangle _ _ _).trans_lt
      ((add_lt_add (d.trans_lt (dx'.trans_le bound)) (mem_ball.mp near)).trans_eq (add_halves r))
  · apply hroom
    · exact dfree.trans_lt (dx'.trans_le (mul_le_mul ((min_le_left _ _).trans (min_le_left _ _)) powle'
        (pow_nonneg (pos a).le _) hc0.le))
    · intro j
      change x (Fin.natAdd W.n (W.oldFree j)) = W.anchors.point (clock a) (Fin.natAdd W.n (W.oldFree j))
      exact frozen j
    · have eq : (fun j => W.field.freeInput (W.anchors.point (clock a)) (q.free j)) =
          X.field.freeInput (X.anchors.point (s (clock a))) := by
        funext j
        have e := congrFun hproj (Fin.natAdd X.n j)
        simp only [Retention.project, Fin.append_right] at e
        exact e
      refine Subset.trans ?_ hslice
      apply (sliceBox_convex _ _ _).segment_subset
      · have m : X.field.freeInput (X.anchors.point (s (clock a))) ∈
            sliceBox X.oldFree (X.field.freeInput (X.anchors.point (s (clock a)))) R :=
          ⟨by rw [dist_self]; exact hR, fun _ => rfl⟩
        exact (congrArg (· ∈ sliceBox X.oldFree (X.field.freeInput (X.anchors.point (s (clock a)))) R) eq).mpr m
      · rw [← eq]
        refine ⟨?_, fun i => ?_⟩
        · exact ((dist_pi_le_iff dist_nonneg).mpr fun j => dist_le_pi_dist (W.field.freeInput x)
            (W.field.freeInput (W.anchors.point (clock a))) (q.free j)).trans_lt
            ((dfree.trans_lt dx').trans_le radR)
        · change x (Fin.natAdd W.n (q.free (X.oldFree i))) =
            W.anchors.point (clock a) (Fin.natAdd W.n (q.free (X.oldFree i)))
          rw [q.oldFree i]
          exact frozen i

#print axioms sliceBox_convex
#print axioms Retention.StartRoomAlong.roomIn_root

end Hilbert16.CleanRoom
