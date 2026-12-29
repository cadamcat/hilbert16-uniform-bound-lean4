import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterTarget
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInheritedFit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFrontDerivative
/-! # The relative price of a replay on an inherited floor -/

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

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
