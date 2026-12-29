import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledVisitFlat
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessTrack
/-! # Powers of the realized width at the first-order exit -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space n} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d + 1)} {p l : ℕ} {C : ScheduledEvenCenter H i p l}
  {E : ScheduledPreparedEndpoint source} {V : C.VisibleCall} (R : V.Past E)

open Hilbert16.FlagSequences ScheduledComparedLift


namespace Terminal.Visit

variable {R} {j : Fin (E.d+1)} {h : R.Request j V.width.value}
    {D : (at_active h).Supply} {I : (at_active h).Occurrence D} (J : Visit I)

theorem cost_lower : ∀ᶠ a in atTop, V.width.value (R.clock (J.index a)) ^ 2 ≤ J.records.ρ a := by
  have limit := V.width.tends_zero.comp (R.strict.comp J.strict_index).tendsto_atTop
  filter_upwards [limit.eventually (ge_mem_nhds (inv_pos.mpr D.positive))] with a on
  change _ ≤ V.width.value (R.clock (J.index a)) / D.factor
  rw [sq, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left on (V.width.positive _).le

theorem lower_monomial :
    ∀ᶠ a in atTop, J.records.ρ a ^ 4 ≤ J.result.field.monomial D.exponent (J.result.anchors.point a) := by
  filter_upwards [J.price, J.price_width] with a first second
  rw [show (4:ℕ) = 2*2 from rfl, pow_mul]
  exact (pow_le_pow_left₀ (pow_pos (J.records.positive a) _).le first _).trans second

variable {J} {w : Fin (J.result.d+1)} {M : ℕ}
    {U : ScheduledThicknessOpening J.result w ((M+1) • D.exponent) 0}
    (L : Thin J U)

theorem Thin.recover (formation : ScheduledPreparedFormationOn source)
    (z : Fin J.result.n) (last : z.val+1 = J.result.n) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop, ∀ v, ScheduledFrozen J.result v →
      ∃ d, ScheduledFrozen L.result d ∧ d L.ξ = v D.parameter ∧ L.back a d = v ∧
        ‖d‖ ≤ K * (L.records.ρ a ^ (4*(M+1)))⁻¹ * ‖v‖ := by
  obtain ⟨K, pos, on⟩ := U.lift_variations formation J.uncut D.order z last L.retained
  refine ⟨K, pos, ?_⟩
  filter_upwards [L.strict.tendsto_atTop.eventually on, L.grows.tendsto_atTop.eventually J.lower_monomial]
    with a lift le v frozen
  obtain ⟨d, held, keep, read, bound⟩ := lift v frozen
  refine ⟨d, held, keep, read, bound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ pos.le) (norm_nonneg _))⟩
  rw [pow_mul]
  exact inv_anti₀ (pow_pos (pow_pos (L.records.positive a) _) _)
    (pow_le_pow_left₀ (pow_pos (L.records.positive a) _).le le _)

/-- The numerical floor pays for two inverse thicknesses
and any prescribed finite record accuracy.
Source: `05-elimination.tex:636–658,710–729,936–968`. -/
theorem Thin.negligible (small : FloorNegligible (alongFloor V.width J.past.clock J.past.strict)
    (scheduledSamples J.result w)) (a : ℕ) :
    ∀ᶠ b in atTop, |scheduledSamples J.result w (L.clock b)| /
      (J.result.field.monomial D.exponent (J.result.anchors.point (L.clock b)) ^ (M+1)) ^ 2 ≤
        L.records.ρ b ^ a := by
  filter_upwards [L.grows.tendsto_atTop.eventually (small (2*a+2*((M+1)*2))),
    L.grows.tendsto_atTop.eventually J.price_width, L.grows.tendsto_atTop.eventually J.cost_lower]
    with b bound width cost
  let δ := V.width.value (R.clock (J.index (L.clock b)))
  have pos : 0 < δ := V.width.positive _
  change ‖scheduledSamples J.result w (L.clock b)‖ ≤ δ ^ (2*a+2*((M+1)*2)) at bound
  rw [Real.norm_eq_abs, pow_add, pow_mul, pow_mul δ 2] at bound
  have mon : 0 < J.result.field.monomial D.exponent (J.result.anchors.point (L.clock b)) := Real.exp_pos _
  apply (div_le_iff₀ (pow_pos (pow_pos mon _) _)).mpr
  rw [← pow_mul]
  exact bound.trans (mul_le_mul (pow_le_pow_left₀ (pow_pos pos _).le cost _)
    (pow_le_pow_left₀ (pow_pos pos _).le width _) (pow_pos (pow_pos pos _) _).le
    (pow_pos (L.records.positive b) _).le)

end Terminal.Visit

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
