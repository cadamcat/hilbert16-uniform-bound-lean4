import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FillHit
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectAdjustment
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.TrackedRegime
/-! # Bounds on the slice of the original free inputs

A bound available along every reachable sequence is uniform near the
anchors on the slice fixing the original free inputs. Otherwise points
with unbounded readings give a subsequence and a vanishing adjustment
of this very chart. This also applies to the background jets when a
later correction moves additional free inputs.
Source: `04-calculus.tex:141–158,223–241,561–586,1107–1137`,
`05-elimination.tex:96–98,120–131,383–400,495–526`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

theorem StageHistory.bounded_at_adjustments (H : StageHistory source Y B)
    (g : Space (n + k) → ℝ)
    (along : ∀ (B' : PacketRegimeWitness (Y 0).core) (_ : StageHistory source Y B'),
      ∃ K : ℝ, ∀ᶠ i in atTop, g (B'.point i) ≤ K) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ i in atTop, ∀ x ∈ (Y 0).core.realDomain,
      dist x (B.point i) < c → x ∈ frozenSlice H.oldFree B.point i → g x ≤ K := by
  by_contra absent
  have bad (p : ℕ) : ∃ᶠ i in atTop, ∃ x ∈ (Y 0).core.realDomain,
      dist x (B.point i) < 1 / ((p : ℝ) + 1) ∧ x ∈ frozenSlice H.oldFree B.point i ∧
        (p : ℝ) + 1 < g x := by
    by_contra no
    apply absent
    refine ⟨1 / ((p : ℝ) + 1), (p : ℝ) + 1, by positivity, by positivity, ?_⟩
    rw [Filter.not_frequently] at no
    filter_upwards [no] with i hi x hx d fixed
    exact le_of_not_gt fun h => hi ⟨x, hx, d, fixed, h⟩
  obtain ⟨s, hs, chosen⟩ := Filter.extraction_forall_of_frequently bad
  choose x inside near fixed large using chosen
  have small : Tendsto (fun i => x i - B.point (s i)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [← dist_eq_norm]
    exact (near i).le
  have tr : Tracks (reindex B s hs).point b x id :=
    Tracks.of_sub (reindex B s hs).ordinary_converges small
  obtain ⟨t, B', H', _, ht, point, _⟩ := (H.subsequence s hs).select_adjustment tr
    (Eventually.of_forall inside) (Eventually.of_forall fixed)
  obtain ⟨K, bound⟩ := along B' H'
  obtain ⟨i, hi, hK⟩ := (bound.and (ht.tendsto_atTop.eventually
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop K)))).exists
  rw [point, Function.comp_apply] at hi
  exact (large (t i)).not_ge (hi.trans (hK.trans (le_add_of_nonneg_right one_pos.le)))

theorem StageHistory.background_slice_bound (H : StageHistory source Y B)
    (jets : ∀ X : Endpoint source, NearBackgroundJets X.field X.anchors.point)
    (j : Fin m) (dep : j ∉ range F.freeNode) (order : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ i in atTop, ∀ x ∈ (Y 0).core.realDomain,
      dist x (B.point i) < c → x ∈ frozenSlice H.oldFree B.point i →
      ‖iteratedFDeriv ℝ order (fun y => (Y 0).core.realBackgroundFunction y j) x‖ ≤ K := by
  apply H.bounded_at_adjustments
  intro B' H'
  obtain ⟨room, K, freeRoom, pos, _, freePos, bound⟩ := jets H'.endpoint order
  refine ⟨K, ?_⟩
  filter_upwards [bound] with i hi
  exact (hi (H'.endpoint.anchors.point i) (by simpa only [dist_self] using pos)
    (by simpa only [dist_self] using freePos i)).2 j dep

#print axioms StageHistory.bounded_at_adjustments
#print axioms StageHistory.background_slice_bound

end Hilbert16.CleanRoom
