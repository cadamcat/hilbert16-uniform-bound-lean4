import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.Cleanup.CleanedTransitionFormula
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.NextZeroPrefixJet
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.SourceLossReindexData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularAccuracyLead
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.PositiveRepliesAfter
import Hilbert16.CleanRoom.Calculus.PositiveTargetsAfter
import Hilbert16.CleanRoom.Calculus.PositiveWithinFamily
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
import Hilbert16.Retest.FormalArray
/-! # Replies with leads fixed by the controls

The replies on one family (`RepliesAfter`), applied to the family of all members within the controls, give leads and
constants fixed by the controls alone: every family within the controls is a reindexing of that family, and the
response of that family, read on it, is a response of the family with the same estimates. The comparisons of the
families within the controls whose thresholds read rates and gaps are those of the controls, so the thresholds of the
response and its readiness pass between them.
Source: `03-separation.tex:36–54,91–101,191–204`; `04-calculus.tex:34–77,494–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section Restrict

variable {C : PacketCore Tag F n b} (D : PacketData C) (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag)
  (W : PacketRequest m n k b) {Q : PacketRequest m n k b} (fit : Q.Refines W)
  (order : Q.taylorOrder = W.taylorOrder) (K : FamilyControls m) (c : ℝ) (μ : ℝ → VanishingModulus)
  {ι₀ : Type} (A₀ : ControlledPacketTests F b W ι₀) (h₀ : A₀.WithinControls K)
  (rates₀ : ∀ e ∈ A₀.threshold.comparisons, RateGapExpression e.1)
  {ι : Type} (A : ControlledPacketTests F b W ι) (seed : ∀ i, PacketFlagEvaluation C ((A.test i).weaken fit))
  (hA : A.WithinControls K) (tA : TaylorWithin A c μ) (carried : D.carrier.Carries A)
  (lifts : ∀ i, (seed i).lift = mark (A.test i).path.freeLog)
  (ratesA : ∀ e ∈ A.threshold.comparisons, RateGapExpression e.1)

/-- The response of the family of all members within the controls, read on a family within them. -/
def withinRestrict (O : FlagPacketResponse ((withinFamily D mark W fit K c μ A₀ h₀ rates₀).weaken fit order) fun x => x.seed) :
    FlagPacketResponse (A.weaken fit order) seed where
  family := O.family.reindex (withinEmbed D mark W fit K c μ A seed hA tA carried lifts)
  evaluation i := O.evaluation (withinEmbed D mark W fit K c μ A seed hA tA carried lifts i)
  bounds := O.bounds.reindex (withinEmbed D mark W fit K c μ A seed hA tA carried lifts)
  same_inputs i := O.same_inputs (withinEmbed D mark W fit K c μ A seed hA tA carried lifts i)
  domain_subset i := O.domain_subset (withinEmbed D mark W fit K c μ A seed hA tA carried lifts i)
  side_weight i := O.side_weight (withinEmbed D mark W fit K c μ A seed hA tA carried lifts i)
  side_power i := O.side_power (withinEmbed D mark W fit K c μ A seed hA tA carried lifts i)
  epsilon i := O.epsilon (withinEmbed D mark W fit K c μ A seed hA tA carried lifts i)
  contours i := O.contours (withinEmbed D mark W fit K c μ A seed hA tA carried lifts i)
  side_defining i := O.side_defining (withinEmbed D mark W fit K c μ A seed hA tA carried lifts i)
  cutoff_overlap i := O.cutoff_overlap (withinEmbed D mark W fit K c μ A seed hA tA carried lifts i)
  threshold := O.threshold
  threshold_expressions e he := by
    obtain ⟨t, ht, eq⟩ := O.threshold_expressions e he
    exact ⟨t, withinControls_mem h₀ hA rates₀ ht, eq⟩
  seed_coverage i := O.seed_coverage (withinEmbed D mark W fit K c μ A seed hA tA carried lifts i)
  retained_threshold_expressions e he := O.retained_threshold_expressions e (withinControls_mem hA h₀ ratesA he)
  family_threshold_expressions e he := by
    obtain ⟨t, ht, eq⟩ := O.family_threshold_expressions e he
    exact ⟨t, withinControls_mem h₀ hA rates₀ ht, eq⟩
  family_ready i u hu e he :=
    O.family_ready (withinEmbed D mark W fit K c μ A seed hA tA carried lifts i) u hu e (withinControls_mem hA h₀ ratesA he)
  family_logarithm i := O.family_logarithm (withinEmbed D mark W fit K c μ A seed hA tA carried lifts i)
  full_forward_ray i := O.full_forward_ray (withinEmbed D mark W fit K c μ A seed hA tA carried lifts i)
  lifts i := O.lifts (withinEmbed D mark W fit K c μ A seed hA tA carried lifts i)

/-- A forward target of a family within the controls is one of its member in the family of all members. -/
theorem withinEmbed_target {back : ℝ} {far : RateThreshold m} {i : ι} {z : ℂ}
    (h : ForwardTargetFrom (A.weaken fit order) back far i z) :
    ForwardTargetFrom ((withinFamily D mark W fit K c μ A₀ h₀ rates₀).weaken fit order) back far
      (withinEmbed D mark W fit K c μ A seed hA tA carried lifts i) z :=
  ⟨h.1, fun e he hrg => h.2.1 e (withinControls_mem h₀ hA rates₀ he) hrg, h.2.2⟩

end Restrict

/-- The replies on one family at leads at most `lead ≥ 0` give replies at the lead `lead` with the other leads and
constants fixed by the controls, a Taylor constant and moduli: for every
family within them, carried, with seeds marked by the free logarithms and a threshold read on rates and gaps, a
response with the estimates which the later request asks at these leads. -/
theorem repliesWithin_of_after {C : PacketCore Tag F n b} {D : PacketData C} {continuation : RoomComplexPathSupply C D}
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag} {Q request' : PacketRequest m n k b}
    {cut : CleanupTruncations C request'} {lead : ℝ} (hlead0 : 0 ≤ lead)
    (after : RepliesAfter D continuation mark Q request' cut lead)
    (K : FamilyControls m) (c : ℝ) (μ : ℝ → VanishingModulus) (hμ : ∀ L u, (μ L).value u ≤ (K.smallJets L).value u) :
    let W := (D.plan Q).working
    let reference := W.familyAdmission (D.familyReserve Q) (D.familyReserve_nonnegative Q)
    let fit := W.refines_familyAdmission (D.familyReserve_nonnegative Q)
    ∃ leads : AngularLeads n k, leads.lead = lead ∧ ∀ (ι : Type) (B : ControlledPacketTests F b reference ι),
      let A := B.weaken fit rfl
      ∀ seed : ∀ i, PacketFlagEvaluation C (A.test i),
      A.Covers (D.plan Q).comparisons → B.WithinControls K → TaylorWithin B c μ → D.carrier.Carries B →
      (∀ i, (seed i).lift = mark (A.test i).path.freeLog) →
      (∀ e ∈ A.threshold.comparisons, RateGapExpression e.1) →
      ∃ O : FlagPacketResponse A seed, O.KeepsJoins ∧
        (∃ side : ℝ, (D.plan Q).working.minimumSideWeight ≤ side ∧
          ∀ i, (O.family.test i).geometry.sideWeight = side) ∧
        Nonempty (OrdinaryTaylorControl O.family (D.plan Q).working.taylorOrder) ∧
        (∀ i, (O.family.test i).ordinary = (A.test i).ordinary) ∧
        (∀ i, (A.test i).workingAnchor ≤ (O.family.test i).workingAnchor) ∧
        PlannedCuts (D.plan Q) O ∧ ResponseSourceLosses O ∧
        TargetAngularPacketBoundsFrom request' leads O ∧ TargetCleanedTransitionsFrom cut leads O := by
  classical
  intro W reference fit
  by_cases hex : ∃ (ι₀ : Type) (B₀ : ControlledPacketTests F b reference ι₀),
    (B₀.weaken fit rfl).Covers (D.plan Q).comparisons ∧
      B₀.WithinControls K ∧ ∀ e ∈ B₀.threshold.comparisons, RateGapExpression e.1
  swap
  · refine ⟨⟨lead, 1, 1, fun _ _ => 0, fun _ _ _ _ => 0, hlead0, one_pos, one_pos, fun _ _ => le_rfl,
      fun _ _ _ _ => le_rfl⟩, rfl, ?_⟩
    intro ι B A seed covers hB _ _ _ ratesA
    exact absurd ⟨ι, B, covers, hB, ratesA⟩ hex
  obtain ⟨ι₀, B₀, cov₀, h₀, rates₀⟩ := hex
  let earlier := withinFamily D mark reference fit K c μ B₀ h₀ rates₀
  let U := earlier.weaken fit rfl
  have angular := withinFamily_angular D mark reference fit K c μ B₀ h₀ rates₀
  have carried := withinFamily_carried D mark reference fit K c μ B₀ h₀ rates₀
  have admitted : D.Admits Q U :=
    ⟨ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular,
      CarriedFamily.weaken carried fit (fun _ => rfl),
      PreparedBefore.ofLiteral (D.familyReserve_nonnegative Q) earlier ⟨angular, carried⟩ fit⟩
  have within := withinFamily_within D mark reference fit K c μ B₀ h₀ rates₀ hμ
  have laterCut (i : WithinMember D mark reference fit K c μ) :
      (earlier.test i).workingAnchor - reference.backstep ≤ (U.test i).workingAnchor - W.backstep :=
    sub_le_sub_left (le_add_of_nonneg_right (D.familyReserve_nonnegative Q)) _
  have slow : SlowForward U :=
    ⟨K.slow, fun i j a positive order u late => within.slow i j a positive order u ((laterCut i).trans late)⟩
  have floor : FloorAfterStarts U := by
    intro i u late
    have cut := laterCut i
    rw [← (earlier.test i).geometry_backstep, ← (U.test i).geometry_backstep] at cut
    exact within.floor i u (cut.trans_lt late)
  have controls := ControlledPacketTests.exists_controls admitted.1 slow
    (fun i => (within.explicit i).mono (laterCut i)) floor within.buffers admitted.2.1.taylor
  obtain ⟨O, keepsU, sideU, taylorU, ordU, anchorU, cutsU, lossesU, boundsU, cleanedU⟩ :=
    after (WithinMember D mark reference fit K c μ) U (fun x => x.seed) cov₀ admitted.1 admitted.2.1
      controls (fun x => x.lift) U.cap_control
      (continuation.rooms.selected_angular Q _ U admitted fun x => x.seed)
      admitted.2.1.taylor.some rates₀
  obtain ⟨M, p, far, L, hM, hp, hL, hLe, cf, atT, dom, fringeDom, bound, limit, free, decay⟩ := boundsU
  obtain ⟨M', far', L'', hM', hL'', hLe'', cf', atT', trans⟩ := cleanedU
  choose Hlim Llim hLlim using limit
  choose Hfree Lfree hLfree using free
  obtain ⟨leads, hlead, hbound, hdecay, hlimitLead, hfreeLead⟩ : ∃ leads : AngularLeads n k,
      leads.lead = lead ∧ leads.bound = max M M' ∧ leads.decay = p ∧
      (∀ word (hw : word ∈ request'.derivatives) (ho : OrdinaryDerivativeWord word) η (hη : 0 < η),
        leads.limitLead word η = Llim word hw ho η hη) ∧
      (∀ word (hw : word ∈ request'.derivatives) l (hl : EarliestFreeDerivative (F := F) word l) weight η
        (hη : 0 < η), leads.freeLead word l weight η = Lfree word hw l hl weight η hη) := by
    refine ⟨⟨lead, max M M', p,
      fun word η => if hc : word ∈ request'.derivatives ∧ OrdinaryDerivativeWord word ∧ 0 < η then
        Llim word hc.1 hc.2.1 η hc.2.2 else 0,
      fun word l weight η => if hc : word ∈ request'.derivatives ∧ EarliestFreeDerivative (F := F) word l ∧ 0 < η then
        Lfree word hc.1 l hc.2.1 weight η hc.2.2 else 0,
      hlead0, lt_max_of_lt_left hM, hp, ?_, ?_⟩, rfl, rfl, rfl, ?_, ?_⟩
    · intro word η
      try dsimp only
      split_ifs with hc
      exacts [(hLlim _ _ _ _ _).1, le_rfl]
    · intro word l weight η
      try dsimp only
      split_ifs with hc
      exacts [(hLfree _ _ _ _ _ _ _).1, le_rfl]
    · intro word hw ho η hη
      try dsimp only
      rw [dif_pos ⟨hw, ho, hη⟩]
    · intro word hw l hl weight η hη
      try dsimp only
      rw [dif_pos ⟨hw, hl, hη⟩]
  have leL : W.backstep - leads.lead ≤ W.backstep - L := by rw [hlead]; linarith
  have leL'' : W.backstep - leads.lead ≤ W.backstep - L'' := by rw [hlead]; linarith
  refine ⟨leads, hlead, ?_⟩
  intro ι B A seed covers hB tB carried lifts ratesA
  let e : ι → WithinMember D mark reference fit K c μ := withinEmbed D mark reference fit K c μ B seed hB tB carried lifts
  have tgt : ∀ {back back' : ℝ} {far₀ : RateThreshold m} {i : ι} {z : ℂ}, back' ≤ back →
      ForwardTargetFrom A back' far₀ i z → ForwardTargetFrom U back far₀ (e i) z :=
    fun hb h => withinEmbed_target D mark reference fit rfl K c μ B₀ h₀ rates₀ B seed hB tB carried lifts (h.mono hb)
  refine ⟨withinRestrict D mark reference fit rfl K c μ B₀ h₀ rates₀ B seed hB tB carried lifts ratesA O,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun i j => keepsU.1 (e i) j, fun i sign j u hf hA => keepsU.2 (e i) sign j u hf hA⟩
  · obtain ⟨side, hs, hside⟩ := sideU
    exact ⟨side, hs, fun i => hside (e i)⟩
  · obtain ⟨T⟩ := taylorU
    exact ⟨taylorControlReindex T e⟩
  · exact fun i => ordU (e i)
  · exact fun i => anchorU (e i)
  · exact ⟨fun t ht => cutsU.1 t ht, fun l sign j t ht matchAt => cutsU.2 l sign j t ht matchAt⟩
  · intro ε hε
    obtain ⟨K', H, hK', hH, hB⟩ := lossesU ε hε
    exact ⟨K', H, hK', hH, hB.reindex e⟩
  · refine ⟨far, cf, fun i z hz => ?_, fun i sign j z hz ht => dom (e i) sign j z hz (tgt leL ht),
      fun i sign j z hz ht => fringeDom (e i) sign j z hz (tgt leL ht), fun word hw ho i sign j z hz ht => ?_,
      fun word hw ho η hη => ?_, fun word hw l hl weight η hη => ?_, fun word hw i sign j z hz ht => ?_⟩
    · obtain ⟨started, ready⟩ := atT (e i) z (tgt leL hz)
      refine ⟨fun hlt => started ?_, ready⟩
      have hlt' : (A.test i).workingAnchor - (W.backstep - L) < z.re := by linarith
      exact hlt'
    · rw [hbound]
      exact (bound word hw ho (e i) sign j z hz (tgt leL ht)).trans (le_max_left _ _)
    · refine ⟨Hlim word hw ho η hη, (hLlim word hw ho η hη).2.1, fun i sign j z hz ht hr => ?_⟩
      rw [hlimitLead word hw ho η hη] at ht
      exact (hLlim word hw ho η hη).2.2 (e i) sign j z hz (tgt le_rfl ht) hr
    · refine ⟨Hfree word hw l hl weight η hη, (hLfree word hw l hl weight η hη).2.1,
        fun i sign j hj z hz ht hr => ?_⟩
      rw [hfreeLead word hw l hl weight η hη] at ht
      exact (hLfree word hw l hl weight η hη).2.2 (e i) sign j hj z hz (tgt le_rfl ht) hr
    · rw [hbound, hdecay]
      exact (decay word hw (e i) sign j z hz (tgt leL ht)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · refine ⟨far', cf', fun i z hz => ?_, fun t ht hzero i => ?_⟩
    · obtain ⟨started, ready⟩ := atT' (e i) z (tgt leL'' hz)
      refine ⟨fun hlt => started ?_, ready⟩
      have hlt' : (A.test i).workingAnchor - (W.backstep - L'') < z.re := by linarith
      exact hlt'
    · obtain ⟨V, hV⟩ := trans t ht hzero (e i)
      refine ⟨V.restrict fun z hz => ⟨hz.1, tgt leL'' hz.2⟩, fun word hw z hz => ?_⟩
      rw [hbound]
      exact (hV word hw z ⟨hz.1, tgt leL'' hz.2⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

#print axioms withinRestrict
#print axioms withinEmbed_target
#print axioms repliesWithin_of_after

end Hilbert16.CleanRoom
