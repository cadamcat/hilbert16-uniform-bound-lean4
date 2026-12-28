import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AdjustmentBounds
import Hilbert16.CleanRoom.BoundaryPlacement
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HitBackground
import Hilbert16.CleanRoom.LogJetBound
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.HitRoom
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.Tools.TaylorSliceSel
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
/-! # Background jets on the selected power balls, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:120–131,156–173,383–400,495–526`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Metric

open scoped Topology

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  (C : Segment X I E) {w : ℕ → ℝ} {pw : ℕ} {c : ℝ}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem hit_fixed_sel {i : ℕ} {x : Space (I.n + I.k)} (hx : x ∈ C.hitSliceSel fr I C.earlier i) :
    x ∈ frozenSlice I.oldFree I.anchors.point (I.indexAt E C.earlier i) := by
  rw [C.hitSlice_eq_sel C.earlier rfl] at hx
  intro j
  obtain ⟨l, hl⟩ := Endpoint.CoversRoot.covers (X := X) (fr := fr) j
  have eq := hx l
  simp only [hl] at eq
  simp only [Fin.cast_eq_self, C.retention.oldFree] at eq
  exact eq.trans (C.earlier.transported_fixed i j)

theorem background_hit_jets_sel (jets : ∀ X : Endpoint source, NearBackgroundJets X.field X.anchors.point)
    (lim : Tendsto w atTop (𝓝 0)) (power : 1 ≤ pw)
    (inside : ∀ᶠ i in atTop, region (C.hitAt I C.earlier) w pw (C.hitSliceSel fr I C.earlier) c i ⊆
      I.field.core.realDomain)
    (order : ℕ) (j : Fin I.m) (dep : j ∉ range I.F.freeNode) :
    LogJetBound (region (C.hitAt I C.earlier) w pw (C.hitSliceSel fr I C.earlier) c) w order
      (fun y => I.field.core.realBackgroundFunction y j) := by
  let z := C.hitAt I C.earlier
  let s := I.indexAt E C.earlier
  let f := fun y => I.field.core.realBackgroundFunction y j
  let S := region z w pw (C.hitSliceSel fr I C.earlier) c
  have tr := C.earlier.tracks_anchors
  have small : Tendsto (fun i => c * w i ^ pw) atTop (𝓝 0) := by
    simpa only [zero_pow (show pw ≠ 0 by omega), mul_zero] using (lim.pow pw).const_mul c
  have each (l : Fin (order + 1)) : ∃ K : ℝ, 0 < K ∧
      ∀ᶠ i in atTop, ∀ x ∈ S i, ‖iteratedFDeriv ℝ l.val f x‖ ≤ K := by
    obtain ⟨r, K, hr, hK, bound⟩ := I.history.background_slice_bound jets j dep l.val
    have close : ∀ᶠ i in atTop, dist (z i) (I.anchors.point (s i)) < r / 2 := by
      have e := (tr.tendsto_sub I.anchors.ordinary_converges).norm
      rw [norm_zero] at e
      simp only [dist_eq_norm]
      exact e.eventually (gt_mem_nhds (half_pos hr))
    refine ⟨K, hK, ?_⟩
    filter_upwards [tr.1.eventually bound, close, inside, small.eventually (gt_mem_nhds (half_pos hr))]
      with i hi hc hd hs x hx
    refine hi x (hd hx) ?_ (C.hit_fixed_sel hx.2)
    exact (dist_triangle x (z i) _).trans_lt
      ((add_lt_add ((mem_ball.mp hx.1).trans hs) hc).trans_eq (add_halves r))
  choose K pos bound using each
  refine ⟨∑ l, K l, Finset.sum_nonneg fun l _ => (pos l).le, 0, ?_⟩
  filter_upwards [Filter.eventually_all.mpr bound] with i hi x hx l _ le
  rw [pow_zero, mul_one]
  let d : Fin (order + 1) := ⟨l, Nat.lt_succ_iff.mpr le⟩
  exact (hi d x hx).trans (Finset.single_le_sum (f := K) (fun d _ => (pos d).le)
    (Finset.mem_univ d))

end Hilbert16.CleanRoom.Segment

#print axioms Hilbert16.CleanRoom.Segment.hit_fixed_sel
#print axioms Hilbert16.CleanRoom.Segment.background_hit_jets_sel
