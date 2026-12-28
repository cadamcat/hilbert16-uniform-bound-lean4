import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedDeepTransitionMembership
import Hilbert16.ExponentialMonomial.Pending.DisplayedParentFactorRequest
import Hilbert16.ExponentialMonomial.Pending.DisplayedTermSourceDepth
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Actual deep background transitions used by displayed Taylor terms -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A nonzero factor reads exactly the listed background occurrence
on the selected parent band, at the common deep budget.
Source: 03-separation.tex:132–147 and 04-calculus.tex:141–158,291–306,315–346. -/
def displayedDeepFactorAt (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (l : Fin m) (α : Space t.band.val) (hne : α ≠ 0)
    (hf : (l, α) ∈ termFactors (displayedTerms C γ t.sign t.band t.prefixValues)) :
    UniformBackgroundLabelTransition A E l t.sign t.band α
      (max 0 t.budget + displayedTransitionDepth C γ t) B.threshold B.constant :=
  B.background_label_transition l t.sign t.band α _
    (displayedDeepFactor_mem C γ scaleCoeff scaleRep h_src t ht α (Or.inr ⟨l, hf⟩)) hne
    (displayedDeepFactor_requestedAt C γ scaleCoeff scaleRep h_src t ht l α (Or.inr hf))

/-- The existing base transition of a nonzero-prefix atlas factor, at the
actual deepened request budget. Only the base record's field is selected;
its truncation, local formulas, derivatives and constants are retained.
Source: 04-calculus.tex:141–158,291–308,315–346. -/
def displayedFactorDeepTransition (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (τ : TaylorTerm m t.band.val)
    (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues)
    (f : Fin m × Space t.band.val) (hf : f ∈ τ.factors) (hnonzero : f.2 ≠ 0) :
    UniformBackgroundLabelTransition A E f.1 t.sign t.band f.2
      (max 0 t.budget + displayedTransitionDepth C γ t) B.threshold B.constant :=
  displayedDeepFactorAt C γ scaleCoeff scaleRep h_src A E B t ht f.1 f.2 hnonzero
    (mem_termFactors hτ hf)

/-- The existing positive background transition at the same deepened budget.
It includes the zero child; zero-prefix atlas factors use the background
identity, rather than the nonzero-prefix label transition.
Source: 04-calculus.tex:141–158,291–308,315–346. -/
def displayedBackgroundDeepTransition (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (l : Fin m) :
    UniformBackgroundTransition A E l t.sign t.band
      (max 0 t.budget + displayedTransitionDepth C γ t) B.threshold B.constant :=
  B.background_transition l t.sign t.band _
    (displayedDeepFactor_mem C γ scaleCoeff scaleRep h_src t ht 0 (Or.inl rfl)) ⟨rfl, rfl⟩

end Hilbert16.ExponentialMonomial
