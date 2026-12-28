import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.AnchorTests
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PackedTrialFreeze
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.TrialBlock
import Hilbert16.CleanRoom.TrialCompare
import Hilbert16.CleanRoom.TubeComparison
/-! # The common trial tube inside the independent comparison ball

The center root is read at the independent inputs of the lifted solve.
Its displacement from the indexed anchor costs a fixed multiple of the
source radius. A further small displacement in the unknown stays in the
independent ball. Its original free inputs remain fixed, so the trial
comparison applies there to every derivative.
Source: `05-elimination.tex:319–332,425–435,528–573`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r l l' q d d' : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U W U' W' : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r}

theorem Endpoint.trialPoint_dist (dw : W.n = l' + q)
    (x : Space (W.n + W.k)) (u v : Space q) :
    dist (W.trialPoint dw x (u + v)) (W.trialPoint dw x u) ≤ ‖v‖ := by
  refine (dist_pi_le_iff (norm_nonneg v)).mpr fun j => ?_
  unfold trialPoint
  split_ifs with h
  · rw [Pi.add_apply, Real.dist_eq, add_sub_cancel_left]
    exact norm_le_pi_norm v _
  · rw [dist_self]
    exact norm_nonneg _

theorem LiftRequest.tubeAtAnchor_of_trial {R : LiftRequest X I L} (V : Segment X I E)
    (old : U.Earlier U') (lifted : W.Earlier W') (start : I.Earlier W)
    (p : CommonInputs U W R.mode.fresh) (after : CommonInputs U' W' R.mode.fresh)
    (hp : p.retains) (ha : after.retains) (du : U.n = l + q) (dw : W.n = l' + q)
    (idx : Fin q → Fin (d + 1)) (idx' : Fin q → Fin (d' + 1))
    (hu : d = U.d) (hw : d' = W.d)
    {ρ : ℕ → ℝ} {pw trial order accuracy : ℕ}
    (unit : ∀ᶠ i in atTop, 0 < (ρ ∘ I.indexAt W start) i ∧
      (ρ ∘ I.indexAt W start) i ≤ 1) (le : pw ≤ trial)
    (comparison : R.trialAtAnchor V U W ρ pw order accuracy l l' idx idx')
    (bounds : ∃ c B K : ℝ, 0 < c ∧ 0 ≤ B ∧ 0 ≤ K ∧
      ∀ᶠ i in atTop,
        let a := W.indexAt W' lifted i
        let w := ρ (I.indexAt W start a)
        ∀ y ∈ V.box W' i (c * w ^ pw),
          let z := after.project y
          let center := U.inputAt U' old z
          let root := W.inputAt W' lifted y
          y ∈ W'.field.core.realDomain ∧ z ∈ U'.field.core.realDomain ∧
          center ∈ U.field.core.realDomain ∧ root ∈ W.field.core.realDomain ∧
          U.equations idx hu center = 0 ∧ W.equations idx' hw root = 0 ∧
          (∀ j, j ∉ range (U.axis du) → p.project root j = center j) ∧
          V.freeze W a root = root ∧
          dist (W.trialPoint dw root (U.trialValues du center)) (W.anchors.point a) ≤
            B * dist y (W'.anchors.point i) ∧
          ‖W.trialValues dw root - U.trialValues du center‖ ≤ K * w ^ accuracy) :
    R.tubeAtAnchor V U U' W W' ρ pw trial order accuracy l l' idx idx' := by
  obtain ⟨c, B, K, hc, hB, hK, graph⟩ := bounds
  obtain ⟨d₀, K₀, hd, hK₀, ev⟩ := comparison.close start p hp hu hw
  have pos : 0 < d₀ / 2 := half_pos hd
  let c' := min c (d₀ / 2 / (B + 1))
  have hc' : 0 < c' := lt_min hc (by positivity)
  refine ⟨old, lifted, start.trans lifted, p, after, du, dw, hu, hw, hp, ha, hp.unknown du dw,
    c', d₀ / 2, max K K₀, hc', pos, hK₀.trans_le (le_max_right _ _), ?_⟩
  have hs := (Endpoint.indexAt_strictMono lifted).tendsto_atTop
  filter_upwards [graph, hs.eventually ev, hs.eventually unit] with i hi hi' hρ
  dsimp only
  rw [Endpoint.indexAt_trans start lifted]
  let a := W.indexAt W' lifted i
  let w := ρ (I.indexAt W start a)
  have hw₀ : 0 < w := hρ.1
  have hw₁ : w ≤ 1 := hρ.2
  intro y hy
  have dy : dist y (W'.anchors.point i) < c' * w ^ pw := hy.1
  have inBox : y ∈ V.box W' i (c * w ^ pw) :=
    ⟨dy.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)), hy.2⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, off, fixed, close, gap⟩ := hi y inBox
  refine ⟨h₁, h₂, h₃, h₄, h₅, h₆, off, gap.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hw₀.le _)), fun v hv => ?_⟩
  let root := W.inputAt W' lifted y
  let z := U.trialValues du (U.inputAt U' old (after.project y))
  let x := W.trialPoint dw root (z + v)
  have step : dist (W.trialPoint dw root z) (W.anchors.point a) < d₀ / 2 * w ^ pw := by
    calc _ ≤ B * dist y (W'.anchors.point i) := close
      _ ≤ B * (c' * w ^ pw) := mul_le_mul_of_nonneg_left dy.le hB
      _ < (B + 1) * (c' * w ^ pw) := mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
      _ ≤ d₀ / 2 * w ^ pw := by
        rw [← mul_assoc, mul_comm (B + 1)]
        exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity : 0 < B + 1)).mp
          (min_le_right c (d₀ / 2 / (B + 1)))) (by positivity)
  have dx : dist x (W.anchors.point a) < d₀ * w ^ pw := by
    have dt : dist x (W.trialPoint dw root z) ≤ d₀ / 2 * w ^ pw :=
      (Endpoint.trialPoint_dist dw root z v).trans (hv.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hw₀.le hw₁ le) pos.le))
    refine (dist_triangle _ (W.trialPoint dw root z) _).trans_lt ?_
    exact (add_lt_add_of_le_of_lt dt step).trans_eq (by ring)
  obtain ⟨dom, jets⟩ := hi' x (mem_ball.mpr dx)
  have fx : V.freeze W a x = x := by
    unfold x
    rw [V.freeze_trialPoint, show V.freeze W a root = root from fixed]
  change V.freeze W a x ∈ W.field.core.realDomain ∧ p.project (V.freeze W a x) ∈ U.field.core.realDomain at dom
  rw [fx] at dom
  exact ⟨dom.1, dom.2, fun j hj => (jets j hj).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hw₀.le _))⟩

#print axioms Endpoint.trialPoint_dist
#print axioms LiftRequest.tubeAtAnchor_of_trial

end Hilbert16.CleanRoom
