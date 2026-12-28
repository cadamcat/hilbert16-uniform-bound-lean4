import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AdjustmentBounds
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.GeneratorRoom
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LogJetBound
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
/-! # The common ordinary ball about a transported hit

Keep all free inputs of the hit fixed while moving the transverse
coordinate and the lower ordinary inputs. Every fixed multiple of
a vanishing width eventually fits in the ordinary domain. The
positive background derivatives have uniform bounds on this ball.
Source: `05-elimination.tex:120–131,156–173,283–302,508–526`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint.Earlier

open Filter Set Metric
open scoped Topology ContDiff
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I E : Endpoint source}
  {w : ℕ → ℝ} (h : I.Earlier E)

def ordinaryBall (w : ℕ → ℝ) (c : ℝ) :=
  let z := I.inputAt E h ∘ E.anchors.point
  region z w 1 (frozenSlice id z) c

theorem ordinaryBall_inside (lim : Tendsto w atTop (𝓝 0)) (c : ℝ) :
    ∀ᶠ i in atTop, h.ordinaryBall w c i ⊆ I.field.core.realDomain := by
  let z := I.inputAt E h ∘ E.anchors.point
  let ord := fun x : Space (I.n + I.k) => fun j : Fin I.n => x (Fin.castAdd I.k j)
  obtain ⟨r, hr, room⟩ := Metric.isOpen_iff.mp I.field.core.ordinaryDomain_open
    I.b I.field.core.ordinary_contains
  have small := lim.const_mul c
  rw [mul_zero] at small
  have near : Tendsto (ord ∘ z) atTop (𝓝 I.b) := h.tracks_anchors.2.1
  filter_upwards [near.eventually (ball_mem_nhds _ (half_pos hr)),
    small.eventually (gt_mem_nhds (half_pos hr))] with i hi hs x hx
  have bound : dist (ord x) (ord (z i)) ≤ dist x (z i) :=
    (dist_pi_le_iff dist_nonneg).mpr fun j => dist_le_pi_dist x (z i) (Fin.castAdd I.k j)
  have close : dist x (z i) < c * w i := by
    rw [← pow_one (w i)]
    exact hx.1
  apply (I.field.core.real_domain_product x).mpr
  refine ⟨room (mem_ball.mpr ?_), ?_⟩
  · exact (dist_triangle (ord x) (ord (z i)) I.b).trans_lt
      ((add_lt_add (bound.trans_lt (close.trans hs)) (mem_ball.mp hi)).trans_eq (add_halves r))
  · have eq : (fun j => x (Fin.natAdd I.n j)) = fun j => z i (Fin.natAdd I.n j) :=
      funext hx.2
    rw [eq]
    exact ((I.field.core.real_domain_product _).mp (h.inside _ (E.anchors.admissible i))).2

theorem ordinaryBall_jets (jets : ∀ X : Endpoint source, NearBackgroundJets X.field X.anchors.point)
    (lim : Tendsto w atTop (𝓝 0)) (c : ℝ) (order : ℕ) (j : Fin I.m) (dep : j ∉ range I.F.freeNode) :
    LogJetBound (h.ordinaryBall w c) w order (fun y => I.field.core.realBackgroundFunction y j) := by
  let z := I.inputAt E h ∘ E.anchors.point
  let s := I.indexAt E h
  let f := fun y => I.field.core.realBackgroundFunction y j
  have tr := h.tracks_anchors
  have small : Tendsto (fun i => c * w i ^ 1) atTop (𝓝 0) := by
    simpa only [pow_one, mul_zero] using lim.const_mul c
  have each (l : Fin (order + 1)) : ∃ K : ℝ, 0 < K ∧
      ∀ᶠ i in atTop, ∀ x ∈ h.ordinaryBall w c i, ‖iteratedFDeriv ℝ l.val f x‖ ≤ K := by
    obtain ⟨r, K, hr, hK, bound⟩ := I.history.background_slice_bound jets j dep l.val
    have close : ∀ᶠ i in atTop, dist (z i) (I.anchors.point (s i)) < r / 2 := by
      have e := (tr.tendsto_sub I.anchors.ordinary_converges).norm
      rw [norm_zero] at e
      simp only [dist_eq_norm]
      exact e.eventually (gt_mem_nhds (half_pos hr))
    refine ⟨K, hK, ?_⟩
    filter_upwards [tr.1.eventually bound, close, h.ordinaryBall_inside lim c,
      small.eventually (gt_mem_nhds (half_pos hr))] with i hi hc hd hs x hx
    refine hi x (hd hx) ?_ (fun u => (hx.2 (I.oldFree u)).trans (h.transported_fixed i u))
    exact (dist_triangle x (z i) _).trans_lt
      ((add_lt_add ((mem_ball.mp hx.1).trans hs) hc).trans_eq (add_halves r))
  choose K pos bound using each
  refine ⟨∑ l, K l, Finset.sum_nonneg fun l _ => (pos l).le, 0, ?_⟩
  filter_upwards [Filter.eventually_all.mpr bound] with i hi x hx l _ le
  rw [pow_zero, mul_one]
  let d : Fin (order + 1) := ⟨l, Nat.lt_succ_iff.mpr le⟩
  exact (hi d x hx).trans (Finset.single_le_sum (f := K) (fun d _ => (pos d).le)
    (Finset.mem_univ d))

#print axioms ordinaryBall_inside
#print axioms ordinaryBall_jets

end Hilbert16.CleanRoom.Endpoint.Earlier
