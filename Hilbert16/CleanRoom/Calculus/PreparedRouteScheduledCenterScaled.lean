import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCorrectedWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFrontDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterHeld
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReturn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterTarget
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterThickness
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredDemand
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredResponse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledHeldInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInheritedFit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInheritedWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # The relative price of a replay on an inherited floor -/

set_option autoImplicit false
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


namespace Independent

variable {R} {ρ σ : ℕ → ℝ} {M : ℕ} (U : R.Independent ρ)

structure Scaled (U : R.Independent ρ) (σ : ℕ → ℝ) (M : ℕ) : Prop where
  positive : ∀ a, 0 < σ a
  small : Tendsto σ atTop (𝓝 0)
  price : Tendsto (fun j => ρ j / σ j ^ (M+1)) atTop (𝓝 1)
  tiny : ∀ a : ℕ, ∀ᶠ j in atTop, |V.line.transverse (R.clock j)| ≤ σ j ^ a

theorem Scaled.major {U : R.Independent ρ} (scale : U.Scaled σ M) :
    ∀ᶠ a in atTop, ρ a ≤ 2 * σ a := by
  filter_upwards [scale.price.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2)),
    scale.small.eventually (ge_mem_nhds one_pos)] with a h low
  have pos := scale.positive a
  refine ((div_le_iff₀ (pow_pos pos _)).mp h).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  exact (pow_le_pow_of_le_one pos.le low (by omega : 1 ≤ M+1)).trans_eq (pow_one _)

end Independent

namespace Terminal.Records

variable {T₀ : Terminal V} {D : T₀.Supply} {I : T₀.Occurrence D}
    {R} {J : Records I R} {μ : FlagExponent I.position.before.m} (W : J.Width μ) (M : ℕ)

theorem Width.scaled (hl : 0 < l) (tiny : FloorNegligible V.width V.line.transverse)
    (U : R.Independent (Fit.baseWidth E (W.exponent M) l)) : U.Scaled J.ρ M := by
  refine ⟨J.positive, J.small, W.scale M hl, ?_⟩
  intro a
  have limit := V.width.tends_zero.comp R.strict.tendsto_atTop
  filter_upwards [limit.eventually (ge_mem_nhds (inv_pos.mpr D.positive)),
    R.strict.tendsto_atTop.eventually (tiny (2*a))] with j low small
  have le : V.width.value (R.clock j) ^ 2 ≤ J.ρ j := by
    change _ ≤ V.width.value (T₀.clock (D.base.index (D.s (J.t j)))) / D.factor
    have eq := congrFun J.clock j
    simp only [Function.comp_apply] at eq
    rw [← eq, sq, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left low (V.width.positive _).le
  rw [Real.norm_eq_abs, pow_mul] at small
  exact small.trans (pow_le_pow_left₀ (sq_nonneg _) le _)

end Terminal.Records

namespace Independent.Realized

variable {R} {ρ : ℕ → ℝ} {U : R.Independent ρ}
    {q N t order : ℕ} {ξ : Fin (E.n+E.k)} {S : Rows V q} {X : ScheduledParameterRows E q ξ}
    (J : U.Realized (R.parameterSquare S X) N order t)

variable {σ : ℕ → ℝ} {M : ℕ}

theorem scaled_value (formation : ScheduledPreparedFormationOn source) (scale : U.Scaled σ M) :
    ∀ᶠ a in atTop, σ (J.selected a) ^ (2*(M+1)) ≤ J.value a := by
  have price := (J.ratio formation).mul (scale.price.comp J.strict.tendsto_atTop)
  rw [one_mul] at price
  filter_upwards [price.eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    J.strict.tendsto_atTop.eventually U.discrepancy,
    J.strict.tendsto_atTop.eventually (scale.small.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)))]
    with j lower den low
  have pos := scale.positive (J.selected j)
  dsimp only [Function.comp_apply] at lower
  rw [div_mul_div_cancel₀ den.1.ne'] at lower
  have upper := (pow_le_pow_of_le_one pos.le (low.trans (by norm_num : (1:ℝ)/2 ≤ 1))
    (by omega : 1 ≤ M+1)).trans ((pow_one _).le.trans low)
  rw [two_mul, pow_add]
  exact (mul_le_mul_of_nonneg_right upper (pow_pos pos _).le).trans ((le_div_iff₀ (pow_pos pos _)).mp lower)

set_option maxHeartbeats 1300000 in
theorem scaled_inverse (formation : ScheduledPreparedFormationOn source) (scale : U.Scaled σ M)
    (uncut : H.endpoint.NoCut) (fresh : U.parameter ∉ range U.paired.position) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ a in atTop,
      ScheduledRecoversAt J.correction.result H.endpoint J.parameter
        (fderiv ℝ J.physicalMap (J.correction.result.anchors.point a))
        (B * (σ (J.selected a) ^ ((2*(M+1))*(4*N+1)))⁻¹) := by
  obtain ⟨B, pos, on⟩ := J.inverse_at formation uncut fresh
  refine ⟨B, pos, ?_⟩
  filter_upwards [on, J.scaled_value formation scale] with j inverse le v hv
  obtain ⟨d, held, eq, hit, cap⟩ := inverse v hv
  refine ⟨d, held, eq, hit, cap.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ pos.le) (norm_nonneg _))⟩
  rw [pow_mul]
  have low := pow_pos (scale.positive (J.selected j)) (2*(M+1))
  exact inv_anti₀ (pow_pos low _) (pow_le_pow_left₀ low.le le _)


end Independent.Realized

#print axioms Independent.Scaled.major
#print axioms Terminal.Records.Width.scaled
#print axioms Independent.Realized.scaled_value
#print axioms Independent.Realized.scaled_inverse

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
