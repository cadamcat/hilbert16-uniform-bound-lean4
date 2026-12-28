import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedFactorTransitionData
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Original atlas provenance of deep finite children -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Every selected deep child is a child of the original atlas at its
actual prefix, including the zero-prefix background branch. -/
theorem deepChildren_mem_atlas
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (l : Fin m) (α : Space t.band.val)
    (a : ℝ) (ha : a ∈ (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht).kids l α) :
    a ∈ (C.backgroundAtlas l).tree.children t.sign t.band α := by
  dsimp [deepChildren] at ha
  by_cases hα : α ≠ 0
  · rw [dite_eq_left hα] at ha
    by_cases hreq : (l, α) ∈ termFactors (displayedTerms C γ t.sign t.band t.prefixValues)
    · rw [dite_eq_left hreq] at ha
      exact (((displayedDeepFactorAt C γ scaleCoeff scaleRep h_src A E B t ht l α hα hreq).truncation.exact_terms a).mp ha).1
    · rw [dite_eq_right hreq] at ha
      simp at ha
  · rw [dite_eq_right hα] at ha
    rcases not_not.mp hα with rfl
    exact (((displayedBackgroundDeepTransition C γ scaleCoeff scaleRep h_src A E B t ht l).truncation.exact_terms a).mp ha).1

end Hilbert16.ExponentialMonomial
