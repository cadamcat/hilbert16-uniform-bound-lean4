import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteTrialAccess
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Tools.JointLawAnalyticNativeHistories
import Hilbert16.CleanRoom.Tools.JointLawAnalyticSelectedNativeFamily
import Hilbert16.CleanRoom.Tools.JointLawCarriedReplies
import Hilbert16.CleanRoom.Tools.JointLawCofinalProfileReadback
import Hilbert16.CleanRoom.Tools.JointLawCofinalTransportCertificate
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawPlanNativeRoom
import Hilbert16.CleanRoom.Tools.JointLawSelectedProfileGrowth
import Hilbert16.CleanRoom.Tools.JointLawWorkingReplyOnOrdinaryRoom
import Hilbert16.OrdinaryPacketPackages.RequestRooms
import Hilbert16.RequestRooms.AngularRooms
/-! # Analytic probe families on the actual native ordinary room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Hilbert16.Blueprint Hilbert16.FramePolynomial
open Hilbert16.InversePackets.DatumEstimates Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.RateFamilyPreparation Set
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} (Ctx : PacketData C) (carried : CarriedHistories Ctx Ctx.availability)
  (plan : ∀ R, PlannedPacketRequest Out R) (growth : PacketRequest m n k b → ℝ)

include carried

/-- The native probe family fixes the actual ordinary room after the
analytic finite source inventory has been paid. Its attained real
inputs, cofinal free coordinates and scalar value-offset profiles are
preserved in the measured analytic reply on the selected smaller room.
Source: 02-flags.tex:288–320; 03-separation.tex:91–112,1146–1166,1288–1299;
04-calculus.tex:46–77,95–158,223–241,288–313,717–785. -/
theorem analyticProbesOnNativeRoom
    {plan' : ∀ R, PlannedPacketRequest Out R} {V : PacketAvailability Out plan'}
    (same : SameFrame C Out)
    (joins : ∀ R, (plan R).working.retainedJoins = R.retainedJoins)
    (replies : CarriedWorkingReplies Ctx.carrier plan growth)
    (shape : ∀ R Q, R.SameGrowthShape Q → growth R = growth Q)
    (flag : ∀ {R : PacketRequest m n k b} {T : PacketTest F n b R}, PacketFlagEvaluation C T → PacketFlagEvaluation Out T)
    (flagLift : ∀ {R : PacketRequest m n k b} {T : PacketTest F n b R} (E : PacketFlagEvaluation C T), (flag E).lift = E.lift)
    (base : V.History → Ctx.availability.History)
    (store : ∀ R (O : OrdinaryRoom n b), O.smaller ⊆ (plan R).working.ordinary.smaller →
      O.larger ⊆ (plan R).working.ordinary.larger →
      ∀ h : AnalyticNativeHistory (K := Out) Ctx growth, h.state.request = (plan R).working.withRoom O →
      h.state.request.Refines (Ctx.availability.state h.native).request →
      (Ctx.availability.state h.native).request.retainedJoins = h.state.request.retainedJoins →
      ∃ stored : V.History, V.state stored = h.state ∧ base stored = h.native)
    (K : Set (ComplexSpace n)) (compact : IsCompact K) (near : K ∈ 𝓝 (fun j => (b j : ℂ))) :
    CertifiedRequestProbeGrowthClause V Ctx.uniform_forward_anchors.rateConstant growth
      (fun _ S => Ctx.uniform_forward_anchors.CofinalTransportCertificate base S growth) K := by
  intro regime d M R₀ noJoins
  let P := plan R₀
  let preparation := nativeAnchorDemand P.working
  have joined : preparation.retainedJoins = ∅ := (joins R₀).trans noJoins
  obtain ⟨N₀, later⟩ := same.symm.regime_tail regime
  let nativeRegime := same.symm.regime regime (fun q => q + N₀) (fun _ _ lt => Nat.add_lt_add_right lt N₀) later
  obtain ⟨room, openRoom, germ, probes⟩ :=
    Ctx.uniform_forward_anchors.forward_families.probes K compact near nativeRegime d M preparation joined
  refine ⟨room ∩ Out.ordinaryDomain, openRoom.inter Out.ordinaryDomain_open,
    ⟨germ, Out.ordinary_contains⟩, ?_⟩
  intro t inRoom affine
  obtain ⟨_, W, S, targets, lead, grow, refines, Wjoins, Wroom, Wranges, leadPositive, leadFar, tuned,
    ordinaryTargets, reached, lifts, approximate, constrained, certified, _, profiled, indices, strict, free⟩ :=
    probes t inRoom.1 affine
  have paid := grow.refines.trans refines
  have fit : P.working.Refines W := (nativeAnchorDemand_refines P.working).trans paid
  let output := planInOrdinaryRoom P W.ordinary fit.2.2.2.2.2.2.2.2.2.2.2.1 fit.2.2.2.2.2.2.2.2.2.2.2.2.1
  have fits : output.working.Refines W :=
    refines_requestWithRoom fit W.ordinary W.ordinary Subset.rfl Subset.rfl
  have width : output.working.backstep + 2 ≤ W.backstep := paid.2.2.2.2.2.2.2.2.2.2.1
  have enough : output.working.taylorOrder ≤ W.jetOrder :=
    (nativeAnchorDemand_paysTaylor P.working).trans paid.2.2.2.2.2.2.2.2.1
  have offset (q : ℕ) : ‖(fun _ : ℕ => t) q - b‖ ≤ ‖t - b‖ := le_rfl
  have ordinary := S.profile_rateGapOrdinaryGrowth profiled (norm_nonneg _) offset
  obtain ⟨taylor⟩ := S.profile_ordinaryTaylor profiled (norm_nonneg _) offset enough
  have response := carriedWorkingReply_inOrdinaryRoom P W.ordinary fit.2.2.2.2.2.2.2.2.2.2.2.1
    fit.2.2.2.2.2.2.2.2.2.2.2.2.1 growth shape (replies R₀)
  obtain ⟨N, J, certJ, growthJ, read⟩ := selectedAnalyticFamilyFromPreparedReply carried growth output fits width
    (response ℕ) flag flagLift base S (fun h request native => store R₀ W.ordinary
      fit.2.2.2.2.2.2.2.2.2.2.2.1 fit.2.2.2.2.2.2.2.2.2.2.2.2.1 h request (by rw [request, native]; exact fits)
      (by rw [request, native]; exact Wjoins.trans ((joins R₀).trans noJoins).symm)) certified ordinary taylor
  have admissible (q : ℕ) : targets.point q ∈ Out.realDomain := by
    apply (Out.real_domain_product (targets.point q)).mpr
    constructor
    · rw [funext (ordinaryTargets q)]
      exact inRoom.2
    · rw [free q]
      exact ((Out.real_domain_product _).mp (regime.admissible (indices q + N₀))).2
  have monotone : StrictMono (fun q : ℕ => q + N) := fun _ _ lt => Nat.add_lt_add_right lt N
  let T := same.targets (R := output.working) targets (fun q => q + N) monotone (fun q => admissible (q + N)) Subset.rfl
  have cofinal := tendsto_add_atTop_nat N
  have profileJ := SelectedHistoryFamily.valueOffsetProfile_onIndex (T := J) (index := fun q => q + N) profiled
    fits.2.2.2.2.2.2.2.2.1 fits.2.2.2.2.2.2.2.2.2.2.1 (fun q => (read q).2.1) (fun q => (read q).2.2.1)
    (fun q => (read q).2.2.2.2.2) (fun q => (read q).1.2.2.2.2.2.symm)
  refine ⟨R₀, output.working, J, T, fun q => lead (q + N), PacketRequest.GrowthExtension.refl R₀, output.refines,
    (joins R₀).trans noJoins, Wroom, Wranges, fun q => leadPositive (q + N),
    leadFar.comp cofinal, ?_, fun q => ordinaryTargets (q + N), ?_, ?_, ?_, ?_, certJ, growthJ, ?_,
    fun q => indices (q + N) + N₀, fun _ _ lt => Nat.add_lt_add_right (strict (monotone lt)) N₀, fun q => free (q + N)⟩
  · intro q
    rw [← (read q).1.2.2.2.2.1, (read q).2.1]
    exact tuned (q + N)
  · intro q
    rw [(read q).2.1]
    exact ((read q).1.input_eq _).symm.trans (reached (q + N))
  · intro q
    have first : Out.firstBand = C.firstBand := Fin.ext (Out.firstBand_zero.trans C.firstBand_zero.symm)
    rw [(read q).2.2.2.1, first]
    exact lifts (q + N)
  · intro r ε positive small
    filter_upwards [cofinal.eventually (approximate r ε positive small)] with q approx
    intro z re im
    rw [← (read q).1.2.2.2.2.2]
    exact approx z (by simpa only [(read q).2.1] using re) im
  · intro q z
    rw [← (read q).1.2.2.2.2.2]
    exact constrained (q + N) z
  · have centers : (fun q => (J.family.test q).workingAnchor + lead (q + N)) =
        (fun q => (S.family.test q).workingAnchor + lead q) ∘ (fun q => q + N) :=
      funext fun q => congrArg (fun u => u + lead (q + N)) (read q).2.1
    rw [centers]
    exact profileJ

#print axioms analyticProbesOnNativeRoom

end Hilbert16.CleanRoom.JointGrowth
