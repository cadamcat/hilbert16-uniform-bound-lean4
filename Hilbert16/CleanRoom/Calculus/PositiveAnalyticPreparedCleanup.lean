import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.CleanRoom.Calculus.CleanedTransitions
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticParentLetters
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyInputs
/-! # Cleaned transitions from a longer preparation -/

noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial Hilbert16.CleanRoom.JointGrowth
open Hilbert16.AnalyticOperations Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q : PacketRequest m n k b} {ι : Type}

/-- A transition with nonnegative terms already gives the cleaned
estimate at its own threshold. Source: `04-calculus.tex:494–499`. -/
theorem cleanedTransition_of_nonnegativeTerms (family : ControlledPacketTests F b R ι)
    {evaluation : ∀ i, PacketEvaluation C (family.test i)}
    (bounds : DifferentiatedPacketBounds family evaluation) {t : TransitionRequest m} (ht : t ∈ R.transitions)
    (nonnegative : ∀ a ∈ (bounds.transition t ht).truncation.terms, 0 ≤ a) :
    Cleanup.CleanedTransition family evaluation t (bounds.transition t ht).truncation.terms
      bounds.constant bounds.threshold := by
  intro i z ready word asked
  rw [Finset.filter_true_of_mem nonnegative]
  exact SourceAlgebra.uniformTransition_remainder_estimate (bounds.transition t ht) i word asked ready.1 ready.2

section Member

variable {s : ℕ} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}
  (H : RegularOperation A B) (O S : PacketRequest m n k b) (e : Fin s) (t : TransitionRequest m)

end Member

end Hilbert16.CleanRoom.PositiveAnalytic
