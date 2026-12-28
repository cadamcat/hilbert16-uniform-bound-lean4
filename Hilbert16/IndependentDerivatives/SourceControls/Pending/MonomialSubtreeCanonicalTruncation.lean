import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedPreparedEvaluationMap
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.MonomialSkeleton
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesLeft
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.SourceControls.BaseRawInputOrigins
import Hilbert16.IndependentDerivatives.SourceControls.MonomialSubtreeBounds
import Hilbert16.IndependentDerivatives.SourceControls.MonomialSubtreeCore
import Hilbert16.IndependentDerivatives.SourceControls.Pending.AgreementTruncations
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Canonical transitions on the same full monomial subtree bounds

Source: 03-separation.tex:174–204; 04-calculus.tex:101–127,245–354,407–452.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols
  Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem prefixTruncation_ext {m n : ℕ} {b : Space n} {T : PacketTree m n b}
    {sign : Bool} {j : Fin m} {α : Space j.val} {M : ℝ}
    (P₁ P₂ : PrefixTruncation T sign j α M)
    (hcut : P₁.cutoff = P₂.cutoff) : P₁ = P₂ := by
  have hterms : P₁.terms = P₂.terms := by
    ext a
    rw [P₁.exact_terms a, P₂.exact_terms a, hcut]
  cases P₁
  cases P₂
  dsimp at hcut hterms
  subst hcut hterms
  rfl

/- Unfold the full constructor and retain the second conjunct of the SAME
agreementBoundsWithTruncations_exists choice specification. Its raw input
transition is sourcePrefixTruncation; the subtree transformer copies its
cutoff. Two PrefixTruncation records for the same restricted tree are equal
when their cutoffs agree: exact_terms identifies their finite sets, then
destructure the records and use proof irrelevance. No old weak choice is used.
-/
/-- Every transition of the same full subtree bounds has the canonical
source truncation of its literal restricted tree.
Source: 03-separation.tex:174–204; 04-calculus.tex:101–127,245–354,407–452. -/
theorem displayedMonomialTailBoundsOfBase_canonical_truncation
    (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : 0 < p.val) (gamma : Space m)
    (hgamma : ∀ j : Fin m, j.val < p.val → gamma j = 0)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j l, OrdinaryCoefficient n b (scaleCoeff sign j l))
    {R W : PacketRequest m n k b} (hR : PrefixTailRequest p 0 R)
    (hsrc : (displayedSourceRequest F C gamma scaleCoeff scaleRep
      (tailRequested p 0 R)).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (H : DisplayedBaseRawInputWithOrigins C gamma scaleCoeff scaleRep hsrc ι A E B) :
    ∀ t ht,
      ((displayedMonomialTailBoundsOfBase C D p hp gamma hgamma scaleCoeff scaleRep
        hR hsrc A E B H).transition t ht).truncation =
      sourcePrefixTruncation
        (displayedMonomialTailCoreOf C D p hp gamma hgamma scaleCoeff scaleRep).atlas.tree
        t.sign t.band t.prefixValues t.budget := by
  intro t ht
  let hM := displayedMergeRequest_refines_right F C gamma scaleCoeff scaleRep
    (tailRequested p 0 R) W hsrc
  let hT := displayedSourceRequest_refines F C gamma scaleCoeff scaleRep (tailRequested p 0 R)
  let hO := PacketRequest.overlay_refines_right (hT.trans hsrc)
  let Braw := displayedDifferentiatedBoundsOfBase F C gamma scaleCoeff scaleRep hsrc ι
    A E B 0 H.toDisplayedBaseRawInput
  let merge := displayedMergeRequest_refines_left F C gamma scaleCoeff scaleRep
    (tailRequested p 0 R) W hsrc
  let retained := agreementBoundsWithTruncations_exists A hM hO rfl rfl
    merge.1 merge.2.2.2.1 (fun _ ht => ht) Set.Subset.rfl Set.Subset.rfl le_rfl le_rfl rfl
    (fun i => displayedEvaluationOfBase F C gamma scaleCoeff scaleRep hsrc (E i))
    (fun i => preparedOverlayEvaluation (displayedSourceRequest F C gamma scaleCoeff scaleRep)
      (displayedSourceRequest_refines F C gamma scaleCoeff scaleRep)
      (displayedOverlayEvaluate F C gamma scaleCoeff scaleRep) hsrc (E i))
    (fun i => displayedOverlay_agreement F C gamma scaleCoeff scaleRep hsrc (E i)) Braw
  let Boverlay := Classical.choose retained
  have hcut : ((displayedMonomialTailBoundsOfBase C D p hp gamma hgamma scaleCoeff scaleRep
      hR hsrc A E B H).transition t ht).truncation.cutoff =
    (sourcePrefixTruncation
      (displayedMonomialTailCoreOf C D p hp gamma hgamma scaleCoeff scaleRep).atlas.tree
      t.sign t.band t.prefixValues t.budget).cutoff := by
    have h1 : ((displayedMonomialTailBoundsOfBase C D p hp gamma hgamma scaleCoeff scaleRep
        hR hsrc A E B H).transition t ht).truncation.cutoff =
      (Boverlay.transition t ht).truncation.cutoff := rfl
    have h2 : (Boverlay.transition t ht).truncation.cutoff =
      (Braw.transition t ht).truncation.cutoff :=
      congrArg PrefixTruncation.cutoff ((Classical.choose_spec retained).2 t ht)
    have h3 : (Braw.transition t ht).truncation.cutoff =
      (sourcePrefixTruncation
        (displayedMonomialTailCoreOf C D p hp gamma hgamma scaleCoeff scaleRep).atlas.tree
        t.sign t.band t.prefixValues t.budget).cutoff := rfl
    exact h1.trans (h2.trans h3)
  exact prefixTruncation_ext _ _ hcut

end Hilbert16.IndependentDerivatives

#print axioms Hilbert16.IndependentDerivatives.displayedMonomialTailBoundsOfBase_canonical_truncation
