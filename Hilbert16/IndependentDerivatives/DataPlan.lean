import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.OrdinaryPacketPackages.Pending.PlannedBackgroundTerms
import Hilbert16.PacketCalculus.RaisedOverlay
/-!
# Plans of the derivative core

The plan of a request overlays the source plan of the derivative core (source
truncations of the derivative tree, every child and background child use, the
own-band uses) on the packet's plan of the prepared request with the side weight
raised to the derivative's side need. Its background truncations are the
packet's planned ones, whose terms are source terms. Responses, histories and
anchor families are those of the packet, evaluated along the derivative's
loose evaluation map; the derivative's transitions keep the source truncations.
Source: 03-separation.tex:78–112; 04-calculus.tex:34–77,95–127,245–313,356–402.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A truncation of a tree is a truncation of an equal tree, with the same cutoff and terms. -/
def truncationOfTreeEq {T T' : PacketTree m n b} (h : T = T') {sign : Bool} {j : Fin m}
    {α : Space j.val} {M : ℝ} (τ : PrefixTruncation T sign j α M) :
    PrefixTruncation T' sign j α M where
  cutoff := τ.cutoff
  deeper := τ.deeper
  terms := τ.terms
  exact_terms := by subst h; exact τ.exact_terms

variable {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/-- The source plan of a request for the derivative core. -/
def derivControlPlan (K : DerivativeConstruction C S slot) (R : PacketRequest m n k b) :
    PlannedPacketRequest K.core R :=
  (buildInitialSourcePlan K.core R).toPlannedPacketRequest

/-- The packet's request behind a derivative request: the preparation of the source plan's
working request, with the side weight raised to the derivative's side need at the packet's
growth bound. -/
def derivBaseRequest (D : PacketData C) (K : DerivativeConstruction C S slot)
    (R : PacketRequest m n k b) : PacketRequest m n k b :=
  (K.evaluationMap.prepare (derivControlPlan K R).working).raiseSideWeight
    (K.evaluationMap.sideNeed (derivControlPlan K R).working
      (D.uniform_forward_anchors.growthBound
        (K.evaluationMap.prepare (derivControlPlan K R).working)))

theorem derivBase_refines (D : PacketData C) (K : DerivativeConstruction C S slot)
    (R : PacketRequest m n k b) :
    (derivControlPlan K R).working.Refines (D.plan (derivBaseRequest D K R)).working :=
  (K.evaluationMap.refines _).trans
    ((PacketRequest.growthExtension_raiseSideWeight _ _).refines.trans (D.plan _).refines)

theorem derivPrepared_controlsLoose (K : DerivativeConstruction C S slot)
    (R : PacketRequest m n k b) :
    RequestControlsLoose (K.evaluationMap.prepare (derivControlPlan K R).working) R :=
  (K.evaluationMap.controlsLoose _).trans
    (.of_controlsSame ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- The plan of a derivative request. -/
def derivPlan (D : PacketData C) (K : DerivativeConstruction C S slot)
    (R : PacketRequest m n k b) : PlannedPacketRequest K.core R :=
  { overlayBasePlan (derivControlPlan K R) (D.plan (derivBaseRequest D K R))
      (derivBase_refines D K R) (derivPrepared_controlsLoose K R).angularBufferPowers
      (derivPrepared_controlsLoose K R).safeIntervalLength
      (derivPrepared_controlsLoose K R).collarWindowConstant with
    backgroundTruncation := fun l sign j t ht matchAt =>
      truncationOfTreeEq (congrArg (fun A => (A l).tree) K.restriction.backgroundAtlas.symm)
        ((D.plan (derivBaseRequest D K R)).backgroundTruncation l sign j t
          ((derivBase_refines D K R).2.2.2.2.2.2.1 t ht) matchAt)
    backgroundTruncation_terms := fun l sign j t ht matchAt =>
      (D.plan (derivBaseRequest D K R)).backgroundTruncation_terms l sign j t
        ((derivBase_refines D K R).2.2.2.2.2.2.1 t ht) matchAt
    background_child_use := fun l sign j t ht matchAt a ha => by
      have h₁ := Hilbert16.OrdinaryPacketPackages.plannedBackgroundTerm_mem_source (D.plan (derivBaseRequest D K R)) l sign j t
        ((derivBase_refines D K R).2.2.2.2.2.2.1 t ht) matchAt
        ((D.plan (derivBaseRequest D K R)).backgroundTruncation_terms l sign j t
          ((derivBase_refines D K R).2.2.2.2.2.2.1 t ht) matchAt) ha
      have h₂ : a ∈ (sourcePrefixTruncation (K.core.backgroundAtlas l).tree sign j 0
          t.budget).terms := by
        rw [K.restriction.backgroundAtlas]
        exact h₁
      exact (derivControlPlan K R).background_child_use l sign j t ht matchAt a h₂ }

/-- The growth bound of the derivative's anchor families: the evaluation map's transport of
the packet's growth bound at the prepared request. -/
def derivGrowthBound (D : PacketData C) (K : DerivativeConstruction C S slot)
    (L : PacketRequest m n k b) : ℝ :=
  K.evaluationMap.growthTransport L
    (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare L))

/-- Real ordinary arguments of a derivative plan lie in the derivative's ordinary domain. -/
theorem derivPlan_ordinaryRoom (D : PacketData C) (K : DerivativeConstruction C S slot)
    (R : PacketRequest m n k b) (t : Space n)
    (ht : (fun j => (t j : ℂ)) ∈ (derivPlan D K R).working.ordinary.larger) :
    t ∈ K.core.ordinaryDomain := by
  rcases derivBase_refines D K R with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h_large, _⟩
  exact (buildInitialSourcePlan K.core R).ordinary_source t (h_large ht)

end Hilbert16.IndependentDerivatives
