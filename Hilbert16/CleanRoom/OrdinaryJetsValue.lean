import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.OrdinaryProjection
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.ThicknessResponse
import Hilbert16.CleanRoom.TrackedRegime
/-! # The value estimates implied by ordinary jet comparisons

One spare width power absorbs the constant for each ordinary
variation. The resulting bound is uniform on a fixed neighborhood
by the selection of variations.
Source: `05-elimination.tex:264–281,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy loss pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {time s : ℕ → ℕ} {h : I.Earlier E} {old : J.Earlier U}
  {p : CommonInputs U E R.mode.fresh} {proj : CommonInputs J I 1}

theorem NearIn.center_bound {N : ℕ} {a : ℕ → Space N} {w : ℕ → ℝ} {S : ℕ → Set (Space N)}
    {u v : ℕ → Space N → ℝ} (close : NearIn a w pw S order (accuracy + 1) v u)
    (lim : Tendsto w atTop (𝓝 0)) (pos : ∀ᶠ i in atTop, 0 < w i) (center : ∀ i, a i ∈ S i) :
    ∀ᶠ i in atTop, ‖v i (a i) - u i (a i)‖ ≤ w i ^ accuracy := by
  obtain ⟨c, K, hc, _, ev⟩ := close
  have small := lim.const_mul K
  rw [mul_zero] at small
  filter_upwards [ev, pos, small.eventually (ge_mem_nhds one_pos)] with i hi hp hs
  have mem : a i ∈ region a w pw S c i := ⟨mem_ball_self (mul_pos hc (pow_pos hp _)), center i⟩
  have test := (hi _ mem).2.2 0 (Nat.zero_le _)
  rw [norm_iteratedFDeriv_zero, pow_succ', ← mul_assoc] at test
  exact test.trans (mul_le_of_le_one_left (pow_nonneg hp.le _) hs)

namespace LiftRequest

theorem ordinaryInputJets.inputs (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time)
    (prior : R.ordinaryInputJets h old p proj pw order (accuracy + 1)) :
    R.ordinaryInputs h old p proj accuracy := by
  intro Z tail fixed
  obtain ⟨lim, pos, _⟩ := equation.current calculus tail
  have bound := eventually_all.mpr fun j =>
    (prior Z tail fixed j).center_bound lim pos (frozenSlice_anchor _ _)
  filter_upwards [bound, pos] with i hi hp
  rw [Endpoint.inputAt_trans h tail]
  refine (dist_pi_le_iff (pow_nonneg hp.le _)).mpr fun j => ?_
  rw [dist_eq_norm]
  exact hi j

theorem ordinaryJets.values (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time)
    (track : Tracks U.anchors.point U.b (p.project ∘ E.anchors.point) s)
    (inside : ∀ᶠ i in atTop, p.project (E.anchors.point i) ∈ U.field.core.realDomain)
    {u : Space (U.n + U.k) → ℝ} {v : Space (E.n + E.k) → ℝ}
    (prior : R.ordinaryJets h p pw order (accuracy + 1) loss u v) :
    R.OrdinaryComparison p accuracy u v := by
  let check (x : Space (E.n + E.k)) :=
    let y := I.inputAt E h x
    x ∈ E.field.core.realDomain ∧ p.project x ∈ U.field.core.realDomain ∧
    y ∈ I.field.core.realDomain ∧ 0 < R.widthPower y ∧
    ‖v x - u (p.project x)‖ ≤ 1 * R.widthPower y ^ accuracy
  suffices box : ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in atTop, ∀ x, dist (E.field.ordinaryInput x) E.b < r →
      E.field.freeInput x = E.field.freeInput (E.anchors.point i) → check x by
    obtain ⟨r, hr, ev⟩ := box
    exact ⟨h, r, 1, hr, one_pos, ev⟩
  apply E.ordinary_of_suffix
  intro Z tail fixed
  obtain ⟨_, admitted⟩ := fixed.projection track inside
  obtain ⟨lim, pos, _⟩ := equation.current calculus tail
  have bound := (prior Z tail fixed).1.center_bound lim pos (frozenSlice_anchor _ _)
  filter_upwards [admitted, pos, bound] with i hi hp hb
  have here := tail.inside _ (Z.anchors.admissible i)
  unfold currentPower at hp hb
  rw [Endpoint.inputAt_trans h tail] at hp hb
  refine ⟨here, hi, h.inside _ here, hp, ?_⟩
  rw [one_mul]
  exact hb

#print axioms ordinaryInputJets.inputs
#print axioms ordinaryJets.values

end LiftRequest
#print axioms NearIn.center_bound

end Hilbert16.CleanRoom
