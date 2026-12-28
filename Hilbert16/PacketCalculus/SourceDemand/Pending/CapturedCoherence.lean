import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.RetargetedSourceEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.SourceDemand.PolynomialPlan
namespace Hilbert16.PacketCalculus.SourceDemand

open Hilbert16.Blueprint

/-
Copy the plan-independent proof of polyPreparedCoherence: empty rate
thresholds, TestsJetEquivalent gives identical inputs, and primitive-lift
equality for this core gives the same retained tag. Use same_germ.
Do this once for full atoms and once for flag atoms.
Source: 04-calculus.tex:223–231,245–313.
-/
theorem polyCapturedCoherence {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {s : ℕ}
    (A : PacketTuple C s) (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C) :
    PacketCoherence (polyOrdinaryTerminalCore A p) (polyCoherenceOrder A p D)
      (polyCapturedPreparedPlan A evalMap p D) := by
  refine ⟨fun R R' ι ι' Atests Atests' E E' _ _ => ?_,
    fun R R' ι ι' Atests Atests' E E' _ _ => ?_⟩
  refine ⟨⟨[]⟩, ⟨[]⟩, (fun _ h => by cases h), (fun _ h => by cases h),
    fun i i' z a _ _ _ _ hjet hlift _ _ _ _ r r' => ?_⟩
  have htag : (a.evaluation (E i)).lift = (a.evaluation (E' i')).lift := hlift
  have hinput : (Atests.test i).input z = (Atests'.test i').input z := by
    simp only [PacketTest.input, hjet.1, hjet.2.1]
  revert r'
  rw [← htag, ← hinput]
  intro r'
  exact RepresentativeAt.same_germ r r'
  -- The flag atoms: the same argument.
  refine ⟨⟨[]⟩, ⟨[]⟩, (fun _ h => by cases h), (fun _ h => by cases h),
    fun i i' z a _ _ _ _ hjet hlift _ _ _ _ r r' => ?_⟩
  have htag : (a.evaluation (E i)).lift = (a.evaluation (E' i')).lift := hlift
  have hinput : (Atests.test i).input z = (Atests'.test i').input z := by
    simp only [PacketTest.input, hjet.1, hjet.2.1]
  revert r'
  rw [← htag, ← hinput]
  intro r'
  exact RepresentativeAt.same_germ r r'

end Hilbert16.PacketCalculus.SourceDemand
