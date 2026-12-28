import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CommonFamily
import Hilbert16.FramePolynomial.CommonSelectedHistories
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.GuardedCore
import Hilbert16.FramePolynomial.History
import Hilbert16.FramePolynomial.PayloadAnchorCopy
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.PayloadGrowth
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Pending.RequestHistoryOfSelected
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.RequestHistory
import Hilbert16.FramePolynomial.SelectedHistory
import Hilbert16.FramePolynomial.Targets
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Common anchor families on polynomial payloads -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus
variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The original polynomial regime is retained after adding fixed payload
domains. Source: 03-separation.tex:78–112; 04-calculus.tex:95–127,245–313. -/
def framePolyPayloadRegime {C : PacketCore Tag F n b} (D : PacketData C)
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b) :
    PacketRegimeWitness (framePolyPayloadCore A p Z) :=
  { polyOrdinaryRegime A p D with }

/-- Actual regime points supply targets at every finite payload request.
Source: 03-separation.tex:78–112; 04-calculus.tex:95–127,245–313. -/
theorem framePolyPayloadTargets_nonempty {C : PacketCore Tag F n b} (D : PacketData C)
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (R : PacketRequest m n k b) : Nonempty (PacketTargets (framePolyPayloadCore A p Z) R) :=
  (framePolyPayloadRegime D A p Z).targets_nonempty R

private theorem payloadCommonFromSource {C : PacketCore Tag F n b}
    (D : PacketData C)
    (hstates : ∀ h, ∃ R₀ : PacketRequest m n k b,
      (D.availability.state h).request = (D.plan R₀).working)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (Q : PacketRequest m n k b → PacketRequest m n k b) (g : PacketRequest m n k b → ℝ)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
    (hQjoin : ∀ R, (Q R).SameJoinControls R)
    (hrule : FrameProductRule A p (fun e => L.growthBound (index e)) L.contextGrowthBound Q g)
    (K : PacketRequest m n k b)
    (T : PacketTargets (framePolyPayloadCore A p Z)
      (framePolyPlan A p D prepare refines Q hQ K).working)
    (d : ℕ) (M : Fin d → Fin n → ℝ)
    (hconstraint : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ)))
    (S :
    let T₀ : PacketTargets (framePolyCore A p)
      (framePolyPlan A p D prepare refines Q hQ K).working := framePolyPayloadSourceTargets A p Z T
    let R := (framePolyControlPlan A p D K).working
      let base := framePolyBase prepare (Q R) K
      let O := (D.plan base).working
      FramePolyCommonFamily D A p base R (framePolyTargetsToContext A p R O T₀) g M) :
    let T₀ : PacketTargets (framePolyCore A p)
      (framePolyPlan A p D prepare refines Q hQ K).working := framePolyPayloadSourceTargets A p Z T
    let P₀ := framePolyCommonTests D A p prepare refines Q hQ K T₀ g M S
    ∃ I : IndependentAnchorTests T (framePolyPlan A p D prepare refines Q hQ K).comparisons,
      I.subsequence = P₀.val.subsequence ∧ HEq I.family P₀.val.family ∧
      HEq I.evaluation (fun q => framePolyPayloadEvaluation A p Z
        (framePolyGuardedEvaluation A p (P₀.val.evaluation q))) ∧
      Nonempty (DifferentiatedPacketBounds P₀.val.family P₀.val.evaluation) ∧
      Nonempty (OrdinaryAnchorProfileData I) ∧
      (∀ q z, OrdinaryConstraint b M ((I.family.test q).ordinary.value z)) ∧
      Nonempty (UniformAnchorGeometry I) ∧ I.family.UniformForwardThresholds ∧
      (∀ q (i : Fin m) (u : ℝ), (I.family.test q).geometry.commonStart < u →
        (I.family.test q).path.referenceLog i u ≤
          D.uniform_forward_anchors.rateConstant * (I.family.test q).path.rate i u) ∧
      (∀ J : PacketRequest m n k b, J.GrowthExtension K →
        PacketLabelGrowth I.family I.evaluation J (g J)) ∧
      ∃ history : ℕ → FramePolyRequestHistory D A p prepare Q g, ∀ q,
        (history q).state.request =
          (framePolyPlan A p D prepare refines Q hQ K).working ∧
        HEq ((history q).state.family.test ()) (I.family.test q) ∧
        (framePolyGuardedEvaluation A p ((history q).state.evaluation ())).lift = (I.evaluation q).lift ∧
        (history q).context = S.histories q := by
  classical
  intro T₀ P₀
  let I := framePolyPayloadAnchorCopy A p Z (T := T) P₀.val
  obtain ⟨profile, subspace, bounds, geometry, forward, rate, growth⟩ := P₀.property
  have family : I.family = P₀.val.family := framePolyPayloadAnchorCopy_family A p Z P₀.val
  refine ⟨I, framePolyPayloadAnchorCopy_subsequence A p Z P₀.val, heq_of_eq family,
    framePolyPayloadAnchorCopy_evaluation A p Z P₀.val, bounds,
    framePolyPayloadAnchorCopy_profile A p Z P₀.val (Classical.choice profile), ?_,
    ⟨framePolyPayloadAnchorCopy_geometry A p Z P₀.val (Classical.choice geometry)⟩, ?_, ?_,
    fun J hJ => framePolyPayloadAnchorCopy_growth A p Z P₀.val J (g J) (growth J hJ), ?_⟩
  · rw [family]
    exact subspace
  · rw [family]
    exact forward
  · rw [family]
    exact rate
  · let Hs := framePolyCommonSelectedHistories D hstates Src prepare refines W L
      A index hindex p Q g hQ hQjoin hrule K T₀ M S
    choose history hworking hcontext hstate using fun q =>
      framePolyRequestHistoryOfSelected_exists (Hs.val q)
    refine ⟨history, fun q => ?_⟩
    have whole := (hstate q).trans (Hs.property q).2.2
    refine ⟨?_, ?_, ?_, (hcontext q).trans (Hs.property q).2.1⟩
    · change (history q).state.request = _
      rw [whole]
    · rw [family, whole]
      rfl
    · rw [show (I.evaluation q).lift = _ from framePolyPayloadAnchorCopy_lift A p Z P₀.val q]
      change ((history q).state.evaluation ()).lift = _
      rw [whole]


/-- Select one common source family from the original context production,
then retain its polynomial bound while copying its evaluations to the payload.
The actual source histories, common geometry, subspace profile and request
growth use this same family and subsequence. The retained differentiated bound
is on the original polynomial evaluations.
Source: 03-separation.tex:78–112,1211–1287;
04-calculus.tex:34–77,95–127,245–313,704–794. -/
theorem framePolyPayloadCommonSubspaceFamily_exists {C : PacketCore Tag F n b}
    (D : PacketData C)
    (hstates : ∀ h, ∃ R₀ : PacketRequest m n k b,
      (D.availability.state h).request = (D.plan R₀).working)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (Q : PacketRequest m n k b → PacketRequest m n k b) (g : PacketRequest m n k b → ℝ)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
    (hQjoin : ∀ R, (Q R).SameJoinControls R)
    (hrule : FrameProductRule A p (fun e => L.growthBound (index e)) L.contextGrowthBound Q g)
    (K : PacketRequest m n k b)
    (T : PacketTargets (framePolyPayloadCore A p Z)
      (framePolyPlan A p D prepare refines Q hQ K).working)
    (d : ℕ) (M : Fin d → Fin n → ℝ)
    (hconstraint : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    let T₀ : PacketTargets (framePolyCore A p)
      (framePolyPlan A p D prepare refines Q hQ K).working := framePolyPayloadSourceTargets A p Z T
    ∃ S : let R := (framePolyControlPlan A p D K).working
      let base := framePolyBase prepare (Q R) K
      let O := (D.plan base).working
      FramePolyCommonFamily D A p base R (framePolyTargetsToContext A p R O T₀) g M,
      S = framePolyCommonSubspaceFamily D Src prepare refines W L
        A index hindex p Q g hQ hrule K T₀ d M hconstraint ∧
    let P₀ := framePolyCommonTests D A p prepare refines Q hQ K T₀ g M S
    ∃ I : IndependentAnchorTests T (framePolyPlan A p D prepare refines Q hQ K).comparisons,
      I.subsequence = P₀.val.subsequence ∧ HEq I.family P₀.val.family ∧
      HEq I.evaluation (fun q => framePolyPayloadEvaluation A p Z
        (framePolyGuardedEvaluation A p (P₀.val.evaluation q))) ∧
      Nonempty (DifferentiatedPacketBounds P₀.val.family P₀.val.evaluation) ∧
      Nonempty (OrdinaryAnchorProfileData I) ∧
      (∀ q z, OrdinaryConstraint b M ((I.family.test q).ordinary.value z)) ∧
      Nonempty (UniformAnchorGeometry I) ∧ I.family.UniformForwardThresholds ∧
      (∀ q (i : Fin m) (u : ℝ), (I.family.test q).geometry.commonStart < u →
        (I.family.test q).path.referenceLog i u ≤
          D.uniform_forward_anchors.rateConstant * (I.family.test q).path.rate i u) ∧
      (∀ J : PacketRequest m n k b, J.GrowthExtension K →
        PacketLabelGrowth I.family I.evaluation J (g J)) ∧
      ∃ history : ℕ → FramePolyRequestHistory D A p prepare Q g, ∀ q,
        (history q).state.request =
          (framePolyPlan A p D prepare refines Q hQ K).working ∧
        HEq ((history q).state.family.test ()) (I.family.test q) ∧
        (framePolyGuardedEvaluation A p ((history q).state.evaluation ())).lift = (I.evaluation q).lift ∧
        (history q).context = S.histories q := by
  intro T₀
  let S := framePolyCommonSubspaceFamily D Src prepare refines W L
    A index hindex p Q g hQ hrule K T₀ d M hconstraint
  exact ⟨S, rfl, payloadCommonFromSource D hstates Src prepare refines W L
    A index hindex p Z Q g hQ hQjoin hrule K T d M hconstraint S⟩

end Hilbert16.FramePolynomial
