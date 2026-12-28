import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAdjoinedPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAdjoinedReplay
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCorrectedWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFrontDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFrontInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterInitialColumn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReturn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterScaled
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterVariation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassivePair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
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
/-! # The earlier record response before the physical correction -/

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


variable {Tag' : Type} {m' k' n' d' : ℕ} {F' : FlagSignature m' k'} {free' : Fin k₀ ↪o Fin k'}
    {b' : Space n'} {u' : Space 1}
    {Y' : Fin (d'+1) → RealPacketField Tag' F' (n'+1) (Fin.append b' u')}
    {B' : PacketRegimeWitness (Y' 0).core} {H' : ScheduledPreparedChain source free' Y' B'}
    {i' : Fin (d'+1)} {p' l' : ℕ} {C' : ScheduledEvenCenter H' i' p' l'} {V' : C'.VisibleCall}


namespace Independent.Realized

variable {R} {ρ : ℕ → ℝ} {U : R.Independent ρ}
    {q N t order : ℕ} {ξ : Fin (E.n+E.k)} {S : Rows V q} {X : ScheduledParameterRows E q ξ}
    (J : U.Realized (R.parameterSquare S X) N order t)

variable {σ : ℕ → ℝ} {M B a : ℕ}

private theorem axis_power {w K : ℝ} (hw : 0 < w) (hK : 0 < K) (tiny : w ≤ K⁻¹)
    (a r B : ℕ) :
    w ^ (a+r+B+1) * (K * (w^B)⁻¹) ≤ w^a * w^r := by
  calc
    w ^ (a+r+B+1) * (K * (w^B)⁻¹) = (w^a * w^r) * (w*K) := by
      rw [pow_succ, pow_add _ _ B, pow_add]
      field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((mul_le_mul_of_nonneg_right tiny hK.le).trans_eq
      (inv_mul_cancel₀ hK.ne'))

set_option maxHeartbeats 1300000 in
theorem axis_small (formation : ScheduledPreparedFormationOn source) (front : U.Front)
    (ok : E.NoCut) (scale : U.Scaled σ M) (bound : R.WithParameter S ξ σ B) (a : ℕ) :
    ∀ᶠ j in atTop,
      ‖fderiv ℝ (U.exposed ∘ J.replay.complete.map) (J.correction.result.anchors.point j)
        (J.initialDirection j)‖ ≤ σ (J.selected j) ^ a := by
  obtain ⟨K, hK, size⟩ := J.initial_bound scale.small ok bound
  filter_upwards [size, J.scaled_value formation scale, J.front_derivatives formation front,
    J.strict.tendsto_atTop.eventually (scale.tiny (a + 2*(M+1) + B + 1)),
    J.strict.tendsto_atTop.eventually (scale.small.eventually (ge_mem_nhds (inv_pos.mpr hK)))]
    with j bounded le estimate low tiny
  let w := σ (J.selected j)
  have hw : 0 < w := scale.positive _
  have actual : 0 < J.value j := Real.exp_pos _
  exact le_of_mul_le_mul_right (estimate.2.trans ((mul_le_mul low bounded (norm_nonneg _)
    (pow_pos hw _).le).trans ((axis_power hw hK tiny a (2*(M+1)) B).trans
      (mul_le_mul_of_nonneg_left le (pow_pos hw a).le)))) actual

variable {Q : Mark V' R.position.before} (P₁ : U.Paired Q)
  {η : Fin (R.position.before.n+R.position.before.k)} {ζ : Fin (Q.position.before.n+Q.position.before.k)}

set_option maxHeartbeats 2500000 in
theorem earlier_column (formation : ScheduledPreparedFormationOn source) (front : U.Front)
    (ok : E.NoCut) (orderPos : 1 ≤ order) (scale : U.Scaled σ M) (bound : R.WithParameter S ξ σ B)
    (fresh : η ∉ range R.paired.position) (held : ScheduledPassivePair R.position.before Q.position η ζ)
    (depth : t = a+B) (response : R.Response S ξ (Pi.single η 1) σ a) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop,
      let x := J.correction.result.anchors.point j
      let v := J.initialDirection j
      ScheduledFrozen H.endpoint (fderiv ℝ J.physicalMap x v) ∧
      ‖fderiv ℝ J.physicalMap x v‖ ≤ K * σ (J.selected j) ^ a ∧
      ‖fderiv ℝ (P₁.prior.position.input ∘ J.replay.complete.map) x v -
        Pi.single (P₁.g.position ζ) 1‖ ≤ K * σ (J.selected j) ^ a := by
  have axis := J.axis_small formation front ok scale bound a
  obtain ⟨K, hK, on⟩ := J.initial_column formation ok orderPos scale.small scale.major
    depth bound fresh response axis
  obtain ⟨L, hL, col⟩ := corrected_column P₁ J.replay J.correction held
  have hits := J.correction.result.near_self.tendsto_source strictMono_id
  have pos : 0 < L := one_pos.trans_le hL
  let C₁ := max 1 K
  have big : 1 ≤ C₁ := le_max_left _ _
  have good : 0 < C₁ := one_pos.trans_le big
  refine ⟨L*C₁, mul_pos pos good, ?_⟩
  filter_upwards [on, J.front_derivatives formation front, axis, hits.eventually col]
    with j h frontAt small move
  have hw := (pow_pos (scale.positive (J.selected j)) a).le
  have mul := mul_le_mul_of_nonneg_right (show K ≤ C₁ from le_max_right _ _) hw
  have nonneg := mul_nonneg good.le hw
  have aux := (congrArg norm frontAt.1).trans (norm_zero : ‖(0:ℝ)‖ = 0)
  have column := move (J.initialDirection j) _ nonneg (h.1.trans mul)
    (aux.trans_le nonneg) (small.trans (le_mul_of_one_le_left hw big))
  have same := (mul_assoc L C₁ (σ (J.selected j) ^ a)).symm
  exact ⟨h.2.1, (h.2.2.trans (mul.trans (le_mul_of_one_le_left nonneg hL))).trans_eq same,
    column.trans_eq same⟩

end Independent.Realized

#print axioms Independent.Realized.axis_small
#print axioms Independent.Realized.earlier_column

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
