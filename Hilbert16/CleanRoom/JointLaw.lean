import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.StartRestrictedGeometry
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OrdinaryPacketPackages.Affine.Rooms
import Hilbert16.OrdinaryPacketPackages.Affine.Words
import Hilbert16.OrdinaryPacketPackages.Passive.Plans
import Hilbert16.OrdinaryPacketPackages.RequestRooms
/-! # Joint laws with planned growth on the requested overlay -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.LocalElimination
open Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b} {ι : Type}
  {A T : ControlledPacketTests F b W ι} {Y : Fin s → FrameAtom C}

/-- Shorten the tested domains while keeping the flag lifts and cutoff germs. -/
def weakenFlag {U : PacketTest F n b W} (seed : PacketFlagEvaluation C U)
    (h : R.Refines W) : PacketFlagEvaluation C (U.weaken h) where
  lift := seed.lift
  root_lifts := seed.root_lifts
  background sign j l :=
    (seed.background sign j l).restrict (fun _ hz => U.weaken_domain_subset h hz)
  logarithm sign j l :=
    (seed.logarithm sign j l).restrict (fun _ hz => U.weaken_domain_subset h hz)
  background_lift := seed.background_lift
  logarithm_lift := seed.logarithm_lift
  background_identity sign j l z hz :=
    seed.background_identity sign j l z (U.weaken_domain_subset h hz)
  logarithm_identity sign j l z hz :=
    seed.logarithm_identity sign j l z (U.weaken_domain_subset h hz)
  cutoffDomain := seed.cutoffDomain
  cutoff := seed.cutoff

/-- The receipts of one datum; `UniformDatumLaw` is their existence. -/
def DatumReceipts {C : PacketCore Tag F n b} (D : PacketData C) : Prop :=
  Nonempty (RoomComplexPathSupply C D) ∧ CertifiedFamilyStartRestrictions D.uniform_forward_anchors ∧
    CertifiedFamilyRebaseDomains D.uniform_forward_anchors ∧
    AvailabilityLabelGrowth D.availability D.uniform_forward_anchors.growthBound ∧ FullForwardData D

theorem band_ext {sign : Bool} {B B' : BandRoom sign} (a : B.start = B'.start) (b : B.lower = B'.lower) (c : B.good = B'.good)
    (d : B.side = B'.side) (e : B.upper = B'.upper) (f : B.collarWidth = B'.collarWidth) (g : B.sideWidth = B'.sideWidth) :
    B = B' := by
  cases B
  cases B'
  simp only at a b c d e f g
  subst a b c d e f g
  rfl
theorem restrict_self {P : FreePath F} (G : AngularGeometry P) (c : ℝ) (h : G.commonStart ≤ c) (e : c = G.commonStart) :
    G.restrictStart c h = G := by
  subst e
  have rooms : (G.restrictStart G.commonStart h).room = G.room := by
    funext sign j
    obtain ⟨a, b, c, d, e, f, g⟩ := G.restrictStart_rooms G.commonStart h sign j
    exact band_ext (a.trans (G.common_start sign j).symm) b c d e f g
  revert rooms
  unfold AngularGeometry.restrictStart restrictAngularGeometry
  intro rooms
  cases G
  simp only at rooms
  congr 1
theorem test_self {R : PacketRequest m n k b} (T : PacketTest F n b R) : T.weaken R.refines_refl = T := by
  have g := restrict_self T.geometry (T.workingAnchor - R.backstep) (T.commonStart_le_weakenCut R.refines_refl) T.geometry_backstep.symm
  unfold PacketTest.weaken
  revert g
  generalize_proofs
  intro g
  cases T
  simp only at g ⊢
  congr 1
theorem family_self {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) :
    A.weaken R.refines_refl rfl = A := by
  have g : (fun i => (A.test i).weaken R.refines_refl) = A.test := funext fun i => test_self (A.test i)
  unfold ControlledPacketTests.weaken
  revert g
  generalize_proofs
  intro g
  cases A
  simp only at g ⊢
  congr 1

theorem self_cross {K : PacketCore Tag F n b} {W : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b W ι}
    {E : ∀ i, PacketEvaluation K (T.test i)} (B : DifferentiatedPacketBounds T E) {ε c : ℝ} {H : RateThreshold m}
    (loss : NumericalSourceLossBounds T E B.toUniformPacketBounds B.fixedSourceLossData ε c H)
    (src : PacketSourceIndex B.toUniformPacketBounds) :
    NumericalCrossLossAt B.toUniformPacketBounds B.fixedSourceLossData src H ε c B.joinWeight := by
  refine ⟨fun none z hz ready => ⟨?_, ?_, ?_, ?_⟩, fun j some z hz ready => ⟨?_, ?_, ?_⟩⟩
  · exact fun sign α dem word hw dom => loss.cutoff_raw_loss src none sign α word hw z hz ready dem dom
  · exact fun sign j α l req word hw dem dom => loss.cutoff_background_raw_loss src none sign j α l req word hw z hz ready dem dom
  · exact fun l word hw => loss.cutoff_background_loss src none l word hw z hz ready
  · exact fun r hr band word hw => loss.cutoff_normalization_loss src none r hr band word hw z hz ready
  · exact fun r hr band word hw col => loss.join_normalization_loss src j some r hr band word hw z hz ready col
  · exact fun r hr band word hw dom => loss.later_join_normalization_loss src j some r hr band word hw z hz ready dom
  · exact loss.join_factor_loss src j some z hz ready

def single_estimates {K : PacketCore Tag F n b} {W : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b W ι}
    {E : ∀ i, PacketEvaluation K (T.test i)} (B : DifferentiatedPacketBounds T E) :
    FrameEstimates T 1 (fun _ => FrameAtom.context K) (fun _ i => E i) (fun _ _ _ _ => True) where
  evaluation := fun _ i => E i
  same_lifts := fun _ _ _ _ => rfl
  good_evaluation := fun _ _ => trivial
  growthBound := fun _ _ => B.constant
  growth := fun _ _ h => PacketLabelGrowth.of_uniformBounds B.toUniformPacketBounds h
  bounds := fun _ => B
  commonThreshold := B.threshold
  common_threshold_expressions := B.threshold_expressions
  common_comparisons_diverge := B.comparisons_diverge
  bounds_ready := fun _ _ _ h => h
  crossJoinWeight := fun _ _ => B.joinWeight
  crossJoinWeight_nonnegative := fun _ _ => B.joinWeight_nonnegative
  cross_loss := by
    intro _ _ ε pos
    obtain ⟨c, H, expr, event⟩ := B.sourceLossEvent ε pos
    refine ⟨c, H, expr, fun c' H' hc hH => ?_⟩
    obtain ⟨nonneg, loss⟩ := event c' H' hc hH
    exact ⟨nonneg, fun base _ src => self_cross B (loss base) src⟩
  cross_join_room := fun _ _ src j h => B.fixedSourceLossData.join_precision_room src j h
  common_join_room := ⟨B.joinWeight, B.joinWeight_nonnegative, fun _ _ => le_rfl,
    fun _ src j h => B.fixedSourceLossData.join_precision_room src j h⟩
  common_safe_columns := by
    intro i a start ready
    obtain ⟨u, hu, safe⟩ := B.safe_columns i a start ready
    exact ⟨u, hu, fun _ => safe⟩

theorem NumericalSourceLossBounds.mono {K : PacketCore Tag F n b} {W : PacketRequest m n k b} {ι : Type}
    {T : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation K (T.test i)} {B : DifferentiatedPacketBounds T E}
    {ε c : ℝ} {H H' : RateThreshold m} (src : PacketSourceIndex B.toUniformPacketBounds)
    (h : NumericalCrossLossAt B.toUniformPacketBounds B.fixedSourceLossData src H ε c B.joinWeight)
    (sub : ∀ e ∈ H.comparisons, e ∈ H'.comparisons) :
    NumericalCrossLossAt B.toUniformPacketBounds B.fixedSourceLossData src H' ε c B.joinWeight :=
  ⟨fun none z hz ready => h.1 none z hz fun e he => ready e (sub e he),
    fun j some z hz ready => h.2 j some z hz fun e he => ready e (sub e he)⟩

/-- The request's growth constants hold on the joint evaluation for every
subrequest of the requested overlay. -/
def GrowthOn (R : PacketRequest m n k b)
    (G : Fin s → PacketRequest m n k b → ℝ)
    (E : ∀ e i, PacketEvaluation (Y e).core (T.test i)) : Prop :=
  ∀ e L, L.Refines (R.frameOverlay W) → PacketLabelGrowth T (E e) L (G e L)

/-- The joint response retains the planned growth on its requested overlay. -/
def JointResponse (A : ControlledPacketTests F b W ι) (Y : Fin s → FrameAtom C)
    (seed : ∀ e i, PacketFlagEvaluation (Y e).core (A.test i)) (far : RateThreshold m)
    (R : PacketRequest m n k b) (G : Fin s → PacketRequest m n k b → ℝ) : Prop :=
  ∃ (T : ControlledPacketTests F b W ι) (start : ∀ e i, PacketEvaluation (Y e).core (T.test i))
    (J : FrameEstimates T s Y start (fun _ _ _ _ => True)) (O : ∀ e, FlagPacketResponse A (seed e)),
    (∀ e, (O e).family = T ∧ HEq (O e).evaluation (J.evaluation e) ∧ HEq (O e).bounds (J.bounds e) ∧
      ResponseAtTargets (O e) far ∧ ResponseSourceLosses (O e)) ∧
    (∀ i u, (A.test i).workingAnchor - W.backstep ≤ u → RateReady A.threshold (A.test i).path u →
      far.Ready (A.test i).path u → J.commonThreshold.Ready (T.test i).path u) ∧
    (∀ ε : ℝ, 0 < ε → ∃ (c : ℝ) (H : RateThreshold m), 0 ≤ c ∧ CommonFar A H ∧
      ∀ e e' (src : PacketSourceIndex (J.bounds e').toUniformPacketBounds),
        NumericalCrossLossAt (J.bounds e).toUniformPacketBounds (J.bounds e).fixedSourceLossData src
          ⟨(J.bounds e).threshold.comparisons ++ (J.bounds e').threshold.comparisons ++ H.comparisons⟩ ε c
          (J.crossJoinWeight e e')) ∧ GrowthOn R G J.evaluation

/-- A request for independent derivatives lists every word through one finite order.
Source: `04-calculus.tex:46–52,95–109`. -/
def CompleteDerivativeWords (R : PacketRequest m n k b) : Prop :=
  ∃ N, R.derivatives = Hilbert16.OrdinaryPacketPackages.wordsUpTo (n := n) (k := k) N

/-- Keep all of the fixed finite controls and request every word through the largest old order. -/
def completeDerivativeWords (R : PacketRequest m n k b) : PacketRequest m n k b :=
  { R with
    derivatives := Hilbert16.OrdinaryPacketPackages.wordsUpTo (n := n) (k := k)
      (Hilbert16.OrdinaryPacketPackages.maxLength (n := n) (k := k) R.derivatives)
    derivatives_sublist := fun _ h _ sub => Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mpr
      (sub.length_le.trans (Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mp h)) }

theorem completeDerivativeWords_complete (R : PacketRequest m n k b) :
    CompleteDerivativeWords (completeDerivativeWords R) := ⟨_, rfl⟩

theorem completeDerivativeWords_refines (R : PacketRequest m n k b) :
    R.Refines (completeDerivativeWords R) :=
  ⟨Subset.rfl, Subset.rfl, fun _ h => Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mpr
    (Hilbert16.OrdinaryPacketPackages.length_le_maxLength (n := n) (k := k) h),
    fun _ h => h, le_rfl, fun _ => le_rfl, fun _ h => h, Subset.rfl, le_rfl, le_rfl, le_rfl,
    Subset.rfl, Subset.rfl, fun _ h => h⟩

/-- A selected request fixes its finite derivative order and the slack of its two ordinary rooms.
Source: `04-calculus.tex:46–52,95–109`. -/
def NormalRequest (R : PacketRequest m n k b) : Prop :=
  CompleteDerivativeWords R ∧
    R.ordinary.slack = Hilbert16.OrdinaryPacketPackages.canonicalSlack R.ordinary.smaller R.ordinary.larger

def normalizeRequest (R : PacketRequest m n k b) : PacketRequest m n k b :=
  Hilbert16.OrdinaryPacketPackages.requestWithRoom (completeDerivativeWords R)
    (Hilbert16.OrdinaryPacketPackages.normalizeOrdinaryRoom R.ordinary)

theorem normalizeRequest_normal (R : PacketRequest m n k b) : NormalRequest (normalizeRequest R) :=
  ⟨completeDerivativeWords_complete R, rfl⟩

theorem normalizeRequest_refines (R : PacketRequest m n k b) : R.Refines (normalizeRequest R) :=
  Hilbert16.OrdinaryPacketPackages.refines_requestWithRoom (completeDerivativeWords_refines R) _ _
    Subset.rfl Subset.rfl

theorem PaysFiniteRequest.trans {U : PacketRequest m n k b}
    (first : PaysFiniteRequest R W) (second : PaysFiniteRequest W U) :
    PaysFiniteRequest R U :=
  ⟨first.refines.trans second.refines, fun q h => second.buffers q (first.buffers q h),
    second.safe.trans first.safe, first.collar.trans second.collar⟩

theorem normalizeRequest_pays (R : PacketRequest m n k b) : PaysFiniteRequest R (normalizeRequest R) :=
  ⟨normalizeRequest_refines R, fun _ h => h, le_rfl, le_rfl⟩

theorem plannedRequest_pays (P : PlannedPacketRequest C R) : PaysFiniteRequest R P.working :=
  ⟨P.refines, P.buffer_requests, P.safe_interval, P.collar_window⟩

/-- For the same family and working request, a smaller finite demand reads the corresponding
part of the returned growth estimates. -/
theorem JointResponse.request_mono {R' : PacketRequest m n k b}
    {seed : ∀ e i, PacketFlagEvaluation (Y e).core (A.test i)} {far : RateThreshold m}
    {G : Fin s → PacketRequest m n k b → ℝ} (h : R.Refines R')
    (response : JointResponse A Y seed far R' G) : JointResponse A Y seed far R G := by
  obtain ⟨T, start, frame, answers, exactResponses, ready, losses, growth⟩ := response
  exact ⟨T, start, frame, answers, exactResponses, ready, losses,
    fun e L supported => growth e L (supported.trans (PacketRequest.frameOverlay_mono_left W h))⟩

/-- Equal retained cutoff functions are read at one determination on each
test. Source: 04-calculus.tex:95–100,115–122. -/
def SeedCutoffAgreement (seed : ∀ e i, PacketFlagEvaluation (Y e).core (A.test i)) : Prop :=
  ∀ e e' i (c : (Y e).core.Cutoff) (c' : (Y e').core.Cutoff),
    (Y e).core.cutoff c = (Y e').core.cutoff c' →
    ((seed e i).cutoff c).lift = ((seed e' i).cutoff c').lift

/-- Weakening the test request retains the cutoff determination. -/
theorem SeedCutoffAgreement.weaken {seed : ∀ e i, PacketFlagEvaluation (Y e).core (A.test i)}
    (agree : SeedCutoffAgreement seed) (fit : R.Refines W) (order : R.taylorOrder = W.taylorOrder) :
    SeedCutoffAgreement (A := A.weaken fit order) (fun e i => weakenFlag (seed e i) fit) := agree

/-- The selected datums fix the growth functions before admitting a family. -/
def JointLaw (C : PacketCore Tag F n b) (Y : Fin s → FrameAtom C) : Prop :=
  ∃ D : ∀ e, PacketData (Y e).core, (∀ e, DatumReceipts (D e)) ∧
    ∀ R : PacketRequest m n k b, ∃ (W : PacketRequest m n k b) (Q : Fin s → PacketRequest m n k b)
      (fits : ∀ e, ((D e).plan (Q e)).working.Refines W)
      (taylor : ∀ e, ((D e).plan (Q e)).working.taylorOrder = W.taylorOrder),
      PaysFiniteRequest R W ∧ (∀ e, R.Refines (Q e)) ∧ (∀ e, NormalRequest (Q e)) ∧
      ∀ (ι : Type) (A : ControlledPacketTests F b W ι),
        (∀ e, (A.weaken (fits e) (taylor e)).Covers ((D e).plan (Q e)).comparisons) →
        (∀ e, (D e).familyRooms (Q e) ι (A.weaken (fits e) (taylor e))) →
        ∀ seed : ∀ e i, PacketFlagEvaluation (Y e).core (A.test i),
          (∀ e e' i sign j, (seed e i).lift sign j = (seed e' i).lift sign j) →
          SeedCutoffAgreement seed →
          Blueprint.FamilyCapControl A.test → Nonempty (OrdinaryTaylorControl A W.taylorOrder) →
          ∃ far : RateThreshold m, CommonFar A far ∧
            JointResponse A Y seed far R (fun e => (D e).uniform_forward_anchors.growthBound)

theorem JointLaw.uniform (h : JointLaw C Y) (e : Fin s) : UniformDatumLaw (Y e).core := by
  obtain ⟨D, laws, _⟩ := h
  exact ⟨D e, laws e⟩

/-- The visible cores select members of one jointly estimated list. Every retained member
is defined on the contextual room, including members outside the selection.
Source: `04-calculus.tex:223–241`. -/
def Listed (C : PacketCore Tag F n b) (X : Fin s → PacketCore Tag F n b) : Prop :=
  ∃ (t : ℕ) (Y : Fin t → FrameAtom C) (index : Fin s → Fin t),
    (∀ e, (Y (index e)).core = X e) ∧
      (∀ e, C.realDomain ⊆ (Y e).core.realDomain) ∧ JointLaw C Y

theorem Listed.of_joint (Y : Fin s → FrameAtom C)
    (room : ∀ e, C.realDomain ⊆ (Y e).core.realDomain) (law : JointLaw C Y) :
    Listed C (fun e => (Y e).core) :=
  ⟨s, Y, id, fun _ => rfl, room, law⟩

theorem Listed.select {t : ℕ} {X : Fin s → PacketCore Tag F n b} (h : Listed C X)
    (index : Fin t → Fin s) : Listed C (X ∘ index) := by
  obtain ⟨u, Y, old, same, room, law⟩ := h
  exact ⟨u, Y, old ∘ index, fun e => same (index e), room, law⟩

theorem Listed.snoc_member {X : Fin s → PacketCore Tag F n b} (h : Listed C X) (e : Fin s) :
    Listed C (Fin.snoc X (X e)) := by
  have same : X ∘ Fin.snoc id e = Fin.snoc X (X e) := by
    funext j
    induction j using Fin.lastCases with
    | last => simp only [Function.comp_apply, Fin.snoc_last]
    | cast j => simp only [Function.comp_apply, Fin.snoc_castSucc, id_eq]
  exact same ▸ h.select (Fin.snoc id e)

theorem Listed.domain {X : Fin s → PacketCore Tag F n b} (h : Listed C X) (e : Fin s) :
    C.realDomain ⊆ (X e).realDomain := by
  obtain ⟨_, Y, index, same, room, _⟩ := h
  rw [← same e]
  exact room (index e)

theorem Listed.uniform {X : Fin s → PacketCore Tag F n b} (h : Listed C X) (e : Fin s) :
    UniformDatumLaw (X e) := by
  obtain ⟨_, Y, index, same, _, law⟩ := h
  exact same e ▸ law.uniform (index e)

theorem Listed.complex {X : Fin s → PacketCore Tag F n b} (h : Listed C X) (e : Fin s) :
    ComplexDatumLaw (X e) := by
  obtain ⟨datum, path, start, rebase, growth, _⟩ := h.uniform e
  exact ⟨datum, path, start, rebase, growth⟩

private theorem growthExtension_of_overlay_refines
    {L : PacketRequest m n k b} (h : L.Refines (R.frameOverlay W)) :
    (L.overlay R).GrowthExtension R :=
  { refines := ⟨h.1, Subset.rfl, h.2.2.1, h.2.2.2.1, le_rfl, fun _ => le_rfl,
      h.2.2.2.2.2.2.1, Subset.rfl, le_rfl, le_rfl, le_rfl,
      Subset.rfl, Subset.rfl, fun _ hu => hu⟩
    retainedJoins := rfl
    derivatives := h.2.2.1
    maximumJoinEpsilon := rfl
    normalizations := rfl
    jetOrder := rfl
    taylorOrder := rfl
    backstep := rfl
    angularBufferPowers := rfl
    safeIntervalLength := rfl
    collarWindowConstant := rfl }

/-- Planned growth on the request is enough for the entire requested overlay,
since growth reads the finite demands and the datum's constant is shape invariant. -/
theorem planned_growth_on_overlay (D : PacketData C)
    (A : ControlledPacketTests F b (D.plan R).working ι)
    (covers : A.Covers (D.plan R).comparisons) (rooms : D.familyRooms R ι A)
    (seed : ∀ i, PacketFlagEvaluation C (A.test i))
    (L : PacketRequest m n k b) (h : L.Refines (R.frameOverlay (D.plan R).working)) :
    let O := D.planned_response R ι A covers rooms seed
    PacketLabelGrowth O.family O.evaluation L (D.uniform_forward_anchors.growthBound L) := by
  have shape : L.SameGrowthShape (L.overlay R) := ⟨rfl, rfl, rfl, rfl⟩
  rw [D.uniform_forward_anchors.growthBound_sameShape L (L.overlay R) shape]
  exact PacketLabelGrowth.of_sameShape shape
    (D.planned_growth R ι A covers rooms seed _ (growthExtension_of_overlay_refines h))

/-- The singleton law uses the selected datum's own planned growth. -/
theorem single (h : UniformDatumLaw C) :
    JointLaw C (fun _ : Fin 1 => FrameAtom.context C) := by
  obtain ⟨D, path, start, rebase, growth, full⟩ := h
  refine ⟨fun _ => D, fun _ => ⟨path, start, rebase, growth, full⟩, fun R => ?_⟩
  let Q := normalizeRequest R
  have requested : R.Refines Q := normalizeRequest_refines R
  refine ⟨(D.plan Q).working, fun _ => Q, fun _ => PacketRequest.refines_refl _, fun _ => rfl,
    ((normalizeRequest_pays R).trans (plannedRequest_pays (D.plan Q))), fun _ => requested,
    fun _ => normalizeRequest_normal R, ?_⟩
  intro ι A _ rooms seed _ _ cap taylor
  have room : D.familyRooms Q ι A := by
    have r := rooms 0
    rwa [family_self A] at r
  let covers := full.covers Q A
  obtain ⟨far, common, targets, losses⟩ := full.2 Q ι A covers room (seed 0) cap taylor
  let O := D.planned_response Q ι A covers room (seed 0)
  have e0 : ∀ e : Fin 1, e = 0 := fun e => Subsingleton.elim e 0
  refine ⟨far, common, O.family, fun _ i => O.evaluation i, single_estimates O.bounds,
    fun e => e0 e ▸ O, ?_, ?_, ?_, ?_⟩
  · intro e
    obtain rfl := e0 e
    exact ⟨rfl, HEq.rfl, HEq.rfl, targets, losses⟩
  · intro i u late ready farther
    exact (targets i (u : ℂ) ⟨late, ready, farther⟩).2
  · intro ε positive
    obtain ⟨c, H, hc, hfar, loss⟩ := losses ε positive
    refine ⟨c, H, hc, hfar, fun _ _ src => NumericalSourceLossBounds.mono src
      (self_cross O.bounds loss src) ?_⟩
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ (List.mem_append_left _ hx)
    · exact List.mem_append_right _ hx
  · intro _ L hL
    exact planned_growth_on_overlay D A covers room (seed 0) L
      (hL.trans (PacketRequest.frameOverlay_mono_left _ requested))

#print axioms JointLaw.uniform
#print axioms Listed.uniform
#print axioms planned_growth_on_overlay
#print axioms single

end Hilbert16.CleanRoom.JointGrowth
