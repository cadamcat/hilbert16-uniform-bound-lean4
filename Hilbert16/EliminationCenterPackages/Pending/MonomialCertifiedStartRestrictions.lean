import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.PacketStartRestriction
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCenterPackages.Pending.CertifiedFamilyStartGrowth
import Hilbert16.EliminationCenterPackages.Pending.MonomialCertifiedStartRestrictions.SourceFamily
import Hilbert16.EliminationCenterPackages.Pending.MonomialCertifiedStartRestrictions.TestComparison
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlan
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.MonomialAvailability
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.SourceControls.PacketData
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OneRateLayers.PathSupply.Pending.StartRestrictedFamilyControls
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Later angular starts for certified exponential monomial families -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.EliminationCenterPackages

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial Hilbert16.PacketCalculus Hilbert16.Retest
  Hilbert16.OneRateLayers.PathSupply

/-- The displayed monomial datum retains prescribed later starts, original
lifts and the literal threshold on its own certified families.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,288–354.

Restrict the original displayed family and evaluation directly to preserve
its threshold. Its transport certificate supplies the same base family;
the supplied cut law and state growth provide new DisplayedHistory values.
Transport their tests and lifts through the retained history image, then
use the direct evaluation agreement for the output certificate's growth. -/
theorem displayedSourceData_certifiedFamilyStartRestrictions
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (D : PacketData C) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (source : CertifiedFamilyStartRestrictions D.uniform_forward_anchors)
    (states : AvailabilityLabelGrowth D.availability D.uniform_forward_anchors.growthBound) :
    CertifiedFamilyStartRestrictions
      (displayedSourcePacketData C D γ scaleCoeff scaleRep).uniform_forward_anchors := by
  classical
  intro R S s anchor certified hs ha hback
  obtain ⟨⟨Y, S0, image, cert0⟩, growth⟩ := certified
  obtain ⟨href, hTaylor, hbackstep, htests, hlifts⟩ :=
    MonomialStart.sourceFamily C D γ scaleCoeff scaleRep S S0 image
  have hs0 : ∀ i, (S0.family.test i).geometry.commonStart ≤ s i := by
    intro i
    have h := hs i
    rw [htests i] at h
    exact ((S0.family.test i).commonStart_le_weakenCut href).trans h
  have ha0 : ∀ i, (S0.family.test i).workingAnchor ≤ anchor i := by
    intro i
    have h := ha i
    rw [htests i] at h
    exact h
  have hback0 : ∀ i, s i = anchor i - Y.backstep := by
    intro i
    rw [← hbackstep]
    exact hback i
  obtain ⟨S0', cert0', tests0, lifts0, threshold0⟩ :=
    source Y S0 s anchor cert0 hs0 ha0 hback0
  obtain ⟨cut⟩ := packet_start_restriction_proof (displayedCore F C γ scaleCoeff scaleRep)
    R ℕ S.family S.evaluation S.bounds s anchor hs ha (fun i => by linarith [hback i])
  have hbase : ∀ q, (D.availability.state (S.history q).baseHistory).request = Y := by
    intro q
    rw [image.1 q, S0.request q]
  let history : ℕ → DisplayedHistory C D γ scaleCoeff scaleRep := fun q =>
    MonomialStart.replaceHistory C D γ scaleCoeff scaleRep states (S.history q)
      (S0'.history q) ((S0'.request q).trans (hbase q).symm)
  have hrequest : ∀ q,
      ((monomialAvailability C D γ scaleCoeff scaleRep).state (history q)).request = R := by
    intro q
    change displayedMergeRequest F C γ scaleCoeff scaleRep (S.history q).request
      (D.availability.state (S0'.history q)).request = R
    rw [S0'.request q, ← hbase q]
    exact S.request q
  have hcutTest : ∀ q, cut.controlled.family.test q =
      (S0'.family.weaken href hTaylor).test q := by
    intro q
    apply MonomialStart.restriction_unique
      (T := (S0.family.weaken href hTaylor).test q)
      (by rw [← htests q]; exact cut.controlled.tests q)
      (MonomialStart.restriction_weaken href hbackstep (tests0 q))
  have hhistoryTests : ∀ q,
      HEq (((monomialAvailability C D γ scaleCoeff scaleRep).state (history q)).family.test ())
        (cut.controlled.family.test q) := by
    intro q
    apply HEq.trans _ (heq_of_eq (hcutTest q).symm)
    exact packetTest_weaken_heq (S0'.request q) (hrequest q) (S0'.tests q)
      (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep
        (history q).request (D.availability.state (history q).baseHistory).request
        (history q).source_refines) href
  obtain ⟨controls⟩ := uniformFamilyControls_startRestriction S.family S.controls
    cut.controlled ha (fun i => by linarith [hback i])
  let S' : SelectedHistoryFamily (monomialAvailability C D γ scaleCoeff scaleRep)
      D.uniform_forward_anchors.rateConstant R :=
    { family := cut.controlled.family
      evaluation := cut.evaluation
      bounds := cut.differentiated.bounds
      history := history
      request := hrequest
      tests := hhistoryTests
      lifts := fun q => by
        change ((D.availability.state (S0'.history q)).evaluation ()).lift = _
        exact (S0'.lifts q).trans ((lifts0 q).trans
          ((hlifts q).symm.trans (cut.agreement q).lifts.symm))
      forward := by
        intro H hH hcmp backstep hb
        rw [cut.controlled.threshold] at hcmp
        obtain ⟨N, hN⟩ := S.forward H hH hcmp backstep hb
        refine ⟨N, fun i hi u hu => ?_⟩
        rw [(cut.controlled.tests i).path]
        apply hN i hi u
        rw [(cut.controlled.tests i).anchor] at hu
        exact (sub_le_sub_right (ha i) backstep).trans hu
      clock_split := by
        intro e he
        rw [cut.controlled.threshold] at he
        exact S.clock_split e he
      controls := controls
      anchors_far := Filter.tendsto_atTop_mono
        (fun i => by rw [(cut.controlled.tests i).anchor]; exact ha i) S.anchors_far
      rate := by
        intro i j u hu
        rw [(cut.controlled.tests i).path]
        rw [(cut.controlled.tests i).start] at hu
        exact S.rate i j u (lt_of_le_of_lt (hs i) hu) }
  refine ⟨S', ?_, cut.controlled.tests, fun q => (cut.agreement q).lifts,
    cut.controlled.threshold⟩
  refine ⟨⟨Y, S0', ⟨fun _ => rfl, ?_, ?_⟩, cert0'⟩, ?_⟩
  · intro e he
    rw [threshold0] at he
    obtain ⟨t, ht, het⟩ := image.2.1 e he
    refine ⟨t, ?_, het⟩
    change t ∈ cut.controlled.family.threshold.comparisons
    rw [cut.controlled.threshold]
    exact ht
  · intro e he
    change e ∈ cut.controlled.family.threshold.comparisons at he
    rw [cut.controlled.threshold] at he
    obtain ⟨t, ht, het⟩ := image.2.2 e he
    exact ⟨t, by rw [threshold0]; exact ht, het⟩
  · intro L hL
    exact cut.growth L _ (growth L hL)

end Hilbert16.EliminationCenterPackages
