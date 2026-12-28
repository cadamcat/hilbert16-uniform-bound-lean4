import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesLeft
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.OrdinaryPacketPackages.Pending.PlannedBackgroundTerms
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Plans retaining the displayed output derivative words -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {m n k : ℕ} {b : Space n}

section

open Classical

/-- A transition of the displayed plan is a transition of its base plan. -/
theorem displayedPlan_base_transition {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (D : PacketData C) (R : PacketRequest m n k b) {t : TransitionRequest m}
    (ht : t ∈ R.transitions) :
    t ∈ (D.plan (displayedBaseRequest F C γ scaleCoeff scaleRep D R)).working.transitions :=
  (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R
    (D.plan (displayedBaseRequest F C γ scaleCoeff scaleRep D R)).working
    ((displayedSourceRequest_growthExtension_base F C γ scaleCoeff scaleRep D R).refines.trans
      (D.plan (displayedBaseRequest F C γ scaleCoeff scaleRep D R)).refines)).2.2.2.2.2.2.1 t ht

/-- The displayed monomial plan incorporates `(D.plan (displayedBaseRequest ... R)).working`
and `(D.plan (displayedBaseRequest ... R)).comparisons` while keeping the
displayed prefix truncations and own-band domain uses. Its background
truncations are those of the base plan: the base responses use them, and their
terms are source terms, whose child uses the source request contains.
Source: 04-calculus.tex:315–354. -/
def displayedPlan {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (D : PacketData C) (R : PacketRequest m n k b) :
    PlannedPacketRequest (displayedCore F C γ scaleCoeff scaleRep) R :=
  let R_src := displayedBaseRequest F C γ scaleCoeff scaleRep D R
  let P_D := D.plan R_src
  { working := displayedMergeRequest F C γ scaleCoeff scaleRep R P_D.working
    refines := displayedMergeRequest_refines_left F C γ scaleCoeff scaleRep R P_D.working
      ((displayedSourceRequest_growthExtension_base F C γ scaleCoeff scaleRep D R).refines.trans
        P_D.refines)
    comparisons := P_D.comparisons
    comparisons_clockFree := P_D.comparisons_clockFree
    buffer_requests := P_D.buffer_requests
    safe_interval := P_D.safe_interval
    collar_window := P_D.collar_window
    truncation := fun t _ =>
      sourcePrefixTruncation (displayedPacketTree F C γ scaleCoeff) t.sign t.band t.prefixValues t.budget
    truncation_terms := fun t _ a ha =>
      ((sourcePrefixTruncation (displayedPacketTree F C γ scaleCoeff) t.sign t.band t.prefixValues
        t.budget).exact_terms a).mp ha |>.2
    child_use := fun t ht a ha =>
      mem_sourceUses_of_base F C γ scaleCoeff scaleRep R (child_mem_baseUses F C γ scaleCoeff R ht ha)
    backgroundTruncation := fun l sign j t ht =>
      P_D.backgroundTruncation l sign j t (displayedPlan_base_transition F C γ scaleCoeff scaleRep D R ht)
    backgroundTruncation_terms := fun l sign j t ht =>
      P_D.backgroundTruncation_terms l sign j t
        (displayedPlan_base_transition F C γ scaleCoeff scaleRep D R ht)
    background_child_use := fun l sign j t ht hmt a ha =>
      mem_sourceUses_of_base F C γ scaleCoeff scaleRep R
        (backgroundChild_mem_baseUses F C γ scaleCoeff R ht l sign j hmt
          (Hilbert16.OrdinaryPacketPackages.plannedBackgroundTerm_mem_source P_D l sign j t
            (displayedPlan_base_transition F C γ scaleCoeff scaleRep D R ht) hmt
            (P_D.backgroundTruncation_terms l sign j t _ hmt) ha)) }

theorem displayedPlan_refines_base {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (D : PacketData C) (R : PacketRequest m n k b) :
    (displayedPlan F C γ scaleCoeff scaleRep D R).working.Refines
      (D.plan (displayedBaseRequest F C γ scaleCoeff scaleRep D R)).working :=
  displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R
    (D.plan (displayedBaseRequest F C γ scaleCoeff scaleRep D R)).working
    ((displayedSourceRequest_growthExtension_base F C γ scaleCoeff scaleRep D R).refines.trans
      (D.plan (displayedBaseRequest F C γ scaleCoeff scaleRep D R)).refines)

/-- Real ordinary points of the prepared room remain in the original domain. -/
theorem displayedPlan_ordinary {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (D : PacketData C) (R : PacketRequest m n k b) (t : Space n)
    (ht : (fun j => (t j : ℂ)) ∈
      (displayedPlan F C γ scaleCoeff scaleRep D R).working.ordinary.larger) :
    t ∈ C.ordinaryDomain := by
  let R_src := displayedBaseRequest F C γ scaleCoeff scaleRep D R
  have hlarge : (D.plan R_src).working.ordinary.larger ⊆ R_src.ordinary.larger :=
    (D.plan R_src).refines.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact displayedSourceRequest_ordinary F C γ scaleCoeff scaleRep R t (hlarge ht)

/-- The prepared request keeps the caller's retained joins. -/
theorem displayedPlan_joins {Tag : Type} (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (D : PacketData C) (R : PacketRequest m n k b) :
    (displayedPlan F C γ scaleCoeff scaleRep D R).working.retainedJoins = R.retainedJoins :=
  D.availability.initial_joins (displayedBaseRequest F C γ scaleCoeff scaleRep D R)

end

#print axioms displayedSourceRequest
#print axioms displayedMergeRequest
#print axioms displayedPlan
#print axioms displayedPlan_refines_base
#print axioms displayedPlan_ordinary
#print axioms displayedPlan_joins

end Hilbert16.ExponentialMonomial
