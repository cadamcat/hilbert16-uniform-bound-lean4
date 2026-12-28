import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.JetPrefix
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.TrackingChange
/-! # Closeness to the earlier anchor on a fixed neighborhood

A tracking sequence in the domain is sent to a tracking sequence by
the prefix map. Hence the image of a sufficiently small neighborhood
of a late anchor stays near the corresponding earlier anchor.
Source: `05-elimination.tex:319–332,425–435,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {D E : Endpoint source}

theorem Earlier.near_anchors (h : D.Earlier E) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ x ∈ E.field.core.realDomain,
      dist x (E.anchors.point i) < c →
      dist (D.inputAt E h x) (D.anchors.point (D.indexAt E h i)) < ε := by
  by_contra absent
  have bad (p : ℕ) : ∃ᶠ i in atTop, ∃ x ∈ E.field.core.realDomain,
      dist x (E.anchors.point i) < 1 / ((p : ℝ) + 1) ∧
      ε ≤ dist (D.inputAt E h x) (D.anchors.point (D.indexAt E h i)) := by
    by_contra no
    apply absent
    refine ⟨1 / ((p : ℝ) + 1), by positivity, ?_⟩
    rw [Filter.not_frequently] at no
    filter_upwards [no] with i hi x hx d
    exact lt_of_not_ge fun large => hi ⟨x, hx, d, large⟩
  obtain ⟨s, hs, chosen⟩ := Filter.extraction_forall_of_frequently bad
  choose x inside near far using chosen
  have small : Tendsto (fun i => x i - E.anchors.point (s i)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [← dist_eq_norm]
    exact (near i).le
  have tr : Tracks E.anchors.point E.b x s := Tracks.of_subsequence hs.tendsto_atTop
    (Tracks.of_sub (E.anchors.ordinary_converges.comp hs.tendsto_atTop) small)
  have old := (h.tracks tr (Eventually.of_forall inside)).tendsto_sub D.anchors.ordinary_converges
  obtain ⟨i, hi⟩ := (old.eventually (ball_mem_nhds _ hε)).exists
  have d := mem_ball.mp hi
  rw [dist_zero_right, ← dist_eq_norm] at d
  exact (far i).not_gt d

#print axioms Earlier.near_anchors

end Hilbert16.CleanRoom.Endpoint
