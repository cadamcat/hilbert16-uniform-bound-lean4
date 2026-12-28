import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteTrialAccess
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Tools.JointLawAnalyticNativeHistories
import Hilbert16.CleanRoom.Tools.JointLawAnalyticSelectedNativeFamily
import Hilbert16.CleanRoom.Tools.JointLawCarriedReplies
import Hilbert16.CleanRoom.Tools.JointLawCofinalProfileReadback
import Hilbert16.CleanRoom.Tools.JointLawCofinalTransportCertificate
import Hilbert16.CleanRoom.Tools.JointLawPlanNativeRoom
import Hilbert16.CleanRoom.Tools.JointLawSelectedProfileGrowth
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialRoomControls
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
/-! # Aimed families on the analytic native anchor plans -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Hilbert16.Blueprint Hilbert16.FramePolynomial
open Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.RateFamilyPreparation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} (Ctx : PacketData C) (carried : CarriedHistories Ctx Ctx.availability)
  (plan : ∀ R, PlannedPacketRequest Out R) (growth : PacketRequest m n k b → ℝ)

include carried

local notation "fitted" => fun R => planOnNativeAnchorRoom (plan R) Ctx

/-- The measured analytic replies on native anchor plans realize the
actual certified aimed families with their target subsequences, lead
times, affine profiles and fixed output growth. The native demand
pays the Taylor order and the earlier backward range first.
Source: 02-flags.tex:288–336,429–487; 03-separation.tex:91–112,1131–1166,1211–1299;
04-calculus.tex:46–77,223–241,288–313,704–794. -/
theorem analyticAimedOnNativeRoom
    {V : PacketAvailability Out (fitted)}
    (replies : CarriedWorkingReplies Ctx.carrier (fitted) growth)
    (nativeTarget : ∀ R, PacketTargets Out ((fitted) R).working →
      PacketTargets C (Ctx.plan (nativeAnchorDemand (plan R).working)).working)
    (point : ∀ R T, (nativeTarget R T).point = T.point)
    (lift : ∀ R T, (nativeTarget R T).lift = T.lift)
    (firstBand : Out.firstBand = C.firstBand)
    (flag : ∀ R {T : PacketTest F n b ((fitted) R).working}, PacketFlagEvaluation C T → PacketFlagEvaluation Out T)
    (flagLift : ∀ R {T : PacketTest F n b ((fitted) R).working} (E : PacketFlagEvaluation C T), (flag R E).lift = E.lift)
    (base : V.History → Ctx.availability.History)
    (store : ∀ R (h : AnalyticNativeHistory (K := Out) Ctx growth), h.state.request = ((fitted) R).working →
      (Ctx.availability.state h.native).request = (Ctx.plan (nativeAnchorDemand (plan R).working)).working →
      ∃ stored : V.History, V.state stored = h.state ∧ base stored = h.native) :
    CertifiedAimedGrowthClause V Ctx.uniform_forward_anchors.rateConstant growth
      (fun _ S => Ctx.uniform_forward_anchors.CofinalTransportCertificate base S growth) := by
  intro d M R T affine
  let nativeRequest := nativeAnchorDemand (plan R).working
  let native := nativeTarget R T
  have nativeAffine : ∀ q, OrdinaryConstraint b M (fun j => (native.point q (Fin.castAdd k j) : ℂ)) := by
    change ∀ q, OrdinaryConstraint b M (fun j => ((nativeTarget R T).point q (Fin.castAdd k j) : ℂ))
    rw [point R T]
    exact affine
  obtain ⟨σ, lead, S, mono, leadPositive, leadFar, tuned, reached, lifts, slow, constrained, certified, _, profiled⟩ :=
    Ctx.uniform_forward_anchors.forward_families.aimed d M nativeRequest native nativeAffine
  let x (q : ℕ) (i : Fin n) : ℝ := T.point (σ q) (Fin.castAdd k i)
  let centers (q : ℕ) := (S.family.test q).workingAnchor + lead q
  have nativeProfile : S.SlowValueOffsetProfile
      (fun q i => native.point (σ q) (Fin.castAdd k i)) centers := profiled
  have profiled₀ : S.SlowValueOffsetProfile x centers := by
    dsimp [x]
    rw [← point R T]
    exact nativeProfile
  have profile : S.ValueOffsetProfile x centers := by
    obtain ⟨φ, domain, start, center, range, values, controls, _⟩ := profiled₀
    exact ⟨φ, domain, start, center, range, values, controls⟩
  obtain ⟨K, bounded⟩ := isBounded_iff_forall_norm_le.mp ((fitted) R).working.ordinary.compact_closure.isBounded
  let B := max 0 K + ‖b‖
  have nonneg : 0 ≤ B := add_nonneg (le_max_left 0 _) (norm_nonneg _)
  have offsets (q : ℕ) : ‖x q - b‖ ≤ B := by
    have targetBound : ‖x q‖ ≤ max 0 K := by
      have h := bounded _ (subset_closure (T.ordinary_range (σ q)))
      apply (pi_norm_le_iff_of_nonneg (le_max_left 0 K)).2
      intro j
      have coordinate := (norm_le_pi_norm _ j).trans h
      simpa only [x, Complex.norm_real] using coordinate.trans (le_max_right 0 K)
    exact (norm_sub_le _ _).trans (add_le_add targetBound le_rfl)
  have ordinary := S.profile_rateGapOrdinaryGrowth profile nonneg offsets
  have fit := (planOnNativeAnchorRoom_controls (plan R) Ctx).2.1
  have spare := (planOnNativeAnchorRoom_controls (plan R) Ctx).2.2.2.1
  have jets : ((fitted) R).working.taylorOrder ≤ (Ctx.plan nativeRequest).working.jetOrder :=
    (nativeAnchorDemand_paysTaylor (plan R).working).trans
      (Ctx.plan nativeRequest).refines.2.2.2.2.2.2.2.2.1
  obtain ⟨taylor⟩ := S.profile_ordinaryTaylor profile nonneg offsets jets
  obtain ⟨N, J, certJ, growthJ, read⟩ := selectedAnalyticFamilyFromPreparedReply carried growth ((fitted) R)
    fit spare (replies R ℕ) (flag R) (flagLift R) base S (store R) certified ordinary taylor
  have cofinal := tendsto_add_atTop_nat N
  have slowJ := SelectedHistoryFamily.slowStrips_onCofinal (T := J) cofinal slow fit.2.2.2.2.2.2.2.2.2.2.1
    (fun q => (read q).2.1) (fun q => (read q).2.2.2.2.1.ge) (fun q => (read q).1.2.2.2.2.2.symm)
  have profileJ := SelectedHistoryFamily.slowValueOffsetProfile_onCofinal (T := J) cofinal profiled₀
    fit.2.2.2.2.2.2.2.2.1 fit.2.2.2.2.2.2.2.2.2.2.1 (fun q => (read q).2.1) (fun q => (read q).2.2.1)
    (fun q => (read q).2.2.2.2.2) (fun q => (read q).1.2.2.2.2.2.symm)
  refine ⟨fun q => σ (q + N), fun q => lead (q + N), J,
    mono.comp (fun _ _ lt => Nat.add_lt_add_right lt N),
    fun q => leadPositive (q + N), leadFar.comp cofinal, ?_, ?_, ?_, slowJ, ?_, certJ, growthJ, ?_⟩
  · intro q
    rw [← (read q).1.2.2.2.2.1, (read q).2.1]
    exact tuned (q + N)
  · intro q
    rw [(read q).2.1]
    rw [← point R T]
    exact ((read q).1.input_eq _).symm.trans (reached (q + N))
  · intro q
    rw [(read q).2.2.2.1, firstBand, lifts (q + N), lift R T]
  · intro q z
    rw [← (read q).1.2.2.2.2.2]
    exact constrained (q + N) z
  · have centersJ : (fun q => (J.family.test q).workingAnchor + lead (q + N)) =
        centers ∘ (fun q => q + N) :=
      funext fun q => congrArg (fun u => u + lead (q + N)) (read q).2.1
    rw [centersJ]
    exact profileJ

#print axioms analyticAimedOnNativeRoom

end Hilbert16.CleanRoom.JointGrowth
