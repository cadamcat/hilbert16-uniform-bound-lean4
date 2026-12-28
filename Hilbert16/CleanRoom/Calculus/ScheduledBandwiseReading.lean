import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.CleanedTransitions
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEarlierWindow
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyInputs
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyPremises
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticRuleReply
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindow
import Hilbert16.CleanRoom.Calculus.ScheduledBandCleanup
import Hilbert16.CleanRoom.Calculus.ScheduledWordWindow
/-! # Operand readings from fixed children and the word window

The interior estimate needs only the requested derivatives. For each
nonfinal band the negative children of the two zero prefixes suffice
for all the transition budgets on that band. Each such budget uses
only the angle of its own band.
Source: `03-separation.tex:132–147,191–205,1335–1354`,
`04-calculus.tex:34–77,407–432,494–537,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}
  {O Q : PacketRequest m n k b} {ι : Type}

/-- Decay of the original negative children on each nonterminal band
at which the finite inventory requests a transition. -/
def FixedChildrenAt (H : RegularOperation A B) (family : ControlledPacketTests F b O ι)
    (Q : PacketRequest m n k b) (rate : Fin m → ℝ) : Prop :=
  ∀ e (E : ∀ i, PacketEvaluation (A.core e) ((memberFamily H family Q).test i))
    (bounds : DifferentiatedPacketBounds (memberFamily H family Q) E),
    (∀ t ht, (bounds.transition t ht).truncation.terms =
      (sourcePrefixTruncation (A.core e).tree t.sign t.band t.prefixValues t.budget).terms) →
    ∀ t ∈ Q.transitions, t.band.val + 1 < m →
      let terms := (sourcePrefixTruncation (A.core e).tree t.sign t.band 0 0).terms
      (∃ a ∈ terms, a < 0) →
      ∃ (K : ℝ) (far : RateThreshold m), 0 ≤ K ∧
        (∀ d ∈ far.comparisons, ∃ u ∈ family.threshold.comparisons, d.1 = u.1) ∧
        Cleanup.ZeroSubtreeChildDecay (memberFamily H family Q) E ⟨t.sign, t.band, 0, 0⟩ terms (rate t.band) K far

theorem analyticOperandReads_of_fixedChildren (H : RegularOperation A B)
    (family : ControlledPacketTests F b O ι) (read : AnalyticOperandReadsAt H family (wordInventory Q))
    {rate : Fin m → ℝ} (pos : ∀ j, 0 < rate j)
    (angle : ∀ j, O.maximumJoinEpsilon j ≤ analyticBandCeiling (cleanupCeiling A rate) Q j)
    (decay : FixedChildrenAt H family Q rate) : AnalyticOperandReadsAt H family Q := by
  intro E₀ Em bounds lifts canonical
  refine ⟨window_of_wordInventory H family read E₀ Em bounds lifts, ?_⟩
  intro t ht next e terms negative
  obtain ⟨a, ha, neg⟩ := negative
  have old : a ∈ terms.filter (· < 0) := Finset.mem_filter.mpr ⟨ha, neg⟩
  unfold terms at old
  rw [negativeTerms_eq] at old
  obtain ⟨K, far, nonneg, names, small⟩ :=
    decay e (fun i => Em i e) (bounds e) (canonical e) t ht next ⟨a, (Finset.mem_filter.mp old).1, neg⟩
  exact clean_of_fixedChildren H family e (bounds e) (canonical e) pos t ht (angle _) nonneg names small

#print axioms analyticOperandReads_of_fixedChildren

end Hilbert16.CleanRoom.PositiveAnalytic
