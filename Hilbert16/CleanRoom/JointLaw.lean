import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.Core
/-! # Joint laws with planned growth on the requested overlay -/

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

/-- Equal retained cutoff functions are read at one determination on each
test. Source: 04-calculus.tex:95–100,115–122. -/
def SeedCutoffAgreement (seed : ∀ e i, PacketFlagEvaluation (Y e).core (A.test i)) : Prop :=
  ∀ e e' i (c : (Y e).core.Cutoff) (c' : (Y e').core.Cutoff),
    (Y e).core.cutoff c = (Y e').core.cutoff c' →
    ((seed e i).cutoff c).lift = ((seed e' i).cutoff c').lift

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

theorem Listed.uniform {X : Fin s → PacketCore Tag F n b} (h : Listed C X) (e : Fin s) :
    UniformDatumLaw (X e) := by
  obtain ⟨_, Y, index, same, _, law⟩ := h
  exact same e ▸ law.uniform (index e)

theorem Listed.complex {X : Fin s → PacketCore Tag F n b} (h : Listed C X) (e : Fin s) :
    ComplexDatumLaw (X e) := by
  obtain ⟨datum, path, start, rebase, growth, _⟩ := h.uniform e
  exact ⟨datum, path, start, rebase, growth⟩

end Hilbert16.CleanRoom.JointGrowth
