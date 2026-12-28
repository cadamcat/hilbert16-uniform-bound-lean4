import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.BlockRoom
import Hilbert16.CleanRoom.Tools.StartRoomAlong
/-! # The power room of a start from its start room

On the slice where the retained free inputs are those of the anchor, the
segment of the retained free inputs is a single point: the retained free
inputs of the anchor, which a start reads from the anchors of the old chart.
So the start room gives the free part of the power room, and the ordinary part
is open about the ordinary limit.
Source: `04-calculus.tex:1121–1125`, `05-elimination.tex:84–98,598–605,645–647`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The retained free inputs of the anchors of a start are free points of the
old chart. -/
theorem Retention.Starts.retained_free_mem {X W : Endpoint source} {q : Retention X W} {s : ℕ → ℕ}
    (st : q.Starts s) :
    ∀ᶠ c in atTop, (fun j => W.field.freeInput (W.anchors.point c) (q.free j)) ∈ X.field.core.freeDomain := by
  filter_upwards [st.project_anchors] with c hc
  have eq : (fun j => W.field.freeInput (W.anchors.point c) (q.free j)) = X.field.freeInput (X.anchors.point (s c)) := by
    funext j
    have e := congrFun hc (Fin.natAdd X.n j)
    simp only [Retention.project, Fin.append_right] at e
    exact e
  rw [eq]
  exact ((X.field.core.real_domain_product _).mp (X.anchors.admissible (s c))).2

/-- A start room along a clock gives the power room about the anchors along that
clock, on the slice of the retained free inputs, when the retained free inputs
of the anchors are free points of the old chart. -/
theorem Retention.StartRoomAlong.roomIn {X W : Endpoint source} {q : Retention X W} {clock : ℕ → ℕ}
    {σ : ℕ → ℝ} (room : q.StartRoomAlong clock σ) (hc : StrictMono clock) (pos : ∀ a, 0 < σ a)
    (small : ∀ a, σ a ≤ 1)
    (retained : ∀ᶠ c in atTop, (fun j => W.field.freeInput (W.anchors.point c) (q.free j)) ∈ X.field.core.freeDomain) :
    ∃ pw : ℕ, 1 ≤ pw ∧ RoomIn (W.anchors.point ∘ clock) σ pw (frozenSlice q.free (W.anchors.point ∘ clock))
      W.field.core.realDomain := by
  obtain ⟨c, power, hc0, ev⟩ := room
  obtain ⟨r, hr, ball⟩ := Metric.mem_nhds_iff.mp
    (W.field.core.ordinaryDomain_open.mem_nhds W.field.core.ordinary_contains)
  refine ⟨max power 1, le_max_right _ _, min c (r/2), lt_min hc0 (half_pos hr), ?_⟩
  filter_upwards [ev, hc.tendsto_atTop.eventually retained,
    hc.tendsto_atTop.eventually (W.anchors.ordinary_converges.eventually (ball_mem_nhds _ (half_pos hr)))]
    with a hroom hX near x hx
  obtain ⟨dx, frozen⟩ := hx
  have dx' : dist x (W.anchors.point (clock a)) < min c (r/2) * σ a ^ max power 1 := mem_ball.mp dx
  have powle : σ a ^ max power 1 ≤ 1 := pow_le_one₀ (pos a).le (small a)
  have powle' : σ a ^ max power 1 ≤ σ a ^ power :=
    pow_le_pow_of_le_one (pos a).le (small a) (le_max_left _ _)
  apply (W.field.core.real_domain_product _).mpr
  constructor
  · apply ball
    apply mem_ball.mpr
    have d : dist (fun j => x (Fin.castAdd W.k j)) (fun j => W.anchors.point (clock a) (Fin.castAdd W.k j)) ≤
        dist x (W.anchors.point (clock a)) :=
      (dist_pi_le_iff dist_nonneg).mpr fun j => dist_le_pi_dist _ _ (Fin.castAdd _ j)
    have bound : min c (r/2) * σ a ^ max power 1 ≤ r/2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg (pos a).le _)).trans
        (mul_le_of_le_one_right (half_pos hr).le powle)
    exact (dist_triangle _ _ _).trans_lt
      ((add_lt_add (d.trans_lt (dx'.trans_le bound)) (mem_ball.mp near)).trans_eq (add_halves r))
  · have frozenQ (j : Fin X.k) : x (Fin.natAdd W.n (q.free j)) = W.anchors.point (clock a) (Fin.natAdd W.n (q.free j)) :=
      frozen j
    apply hroom
    · have d : dist (W.field.freeInput x) (W.field.freeInput (W.anchors.point (clock a))) ≤
          dist x (W.anchors.point (clock a)) :=
        (dist_pi_le_iff dist_nonneg).mpr fun j => dist_le_pi_dist _ _ (Fin.natAdd _ j)
      exact d.trans_lt (dx'.trans_le (mul_le_mul (min_le_left _ _) powle' (pow_nonneg (pos a).le _) hc0.le))
    · intro j
      change x (Fin.natAdd W.n (W.oldFree j)) = W.anchors.point (clock a) (Fin.natAdd W.n (W.oldFree j))
      rw [← q.oldFree j]
      exact frozenQ _
    · have same : (fun j => x (Fin.natAdd W.n (q.free j))) =
          fun j => W.field.freeInput (W.anchors.point (clock a)) (q.free j) := funext frozenQ
      rw [same, segment_same]
      exact singleton_subset_iff.mpr hX

#print axioms Retention.Starts.retained_free_mem
#print axioms Retention.StartRoomAlong.roomIn

end Hilbert16.CleanRoom
