import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.CleanedTransitions
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticParentLetters
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticPreparedCleanup
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyInputs
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyPremises
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticRuleReply
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
/-! # The angle needed to delete negative children on one band

Every canonical cutoff is positive. Its negative terms are therefore
already present at budget zero. A decay estimate on this fixed set
of children pays any requested budget by changing only the ceiling
of that transition's band. A retained band keeps the same ceiling
when other bands acquire new terms or larger budgets.
Source: `03-separation.tex:132–147,191–205,1335–1354`,
`04-calculus.tex:34–77,407–432,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}
  {O Q : PacketRequest m n k b} {ι : Type}

/-- The deleted part is independent of the transition budget. -/
theorem negativeTerms_eq (T : PacketTree m n b) (sign : Bool) (j : Fin m) (α : Space j.val)
    (budget : ℝ) :
    (sourcePrefixTruncation T sign j α budget).terms.filter (· < 0) =
      (sourcePrefixTruncation T sign j α 0).terms.filter (· < 0) := by
  ext a
  simp only [Finset.mem_filter, (sourcePrefixTruncation T sign j α budget).exact_terms,
    (sourcePrefixTruncation T sign j α 0).exact_terms]
  exact ⟨fun h => ⟨⟨h.1.1, h.2.trans (sourcePrefixTruncation_positive _ _ _ _ _)⟩, h.2⟩,
    fun h => ⟨⟨h.1.1, h.2.trans (sourcePrefixTruncation_positive _ _ _ _ _)⟩, h.2⟩⟩

theorem analyticBandCeiling_retained (cap : TransitionRequest m → ℝ)
    (later : LaterRequestExtension O Q) {j : Fin m} (held : j ∈ O.retainedJoins) :
    analyticBandCeiling cap Q j = analyticBandCeiling cap O j := by
  have move := later_iff.mp later
  exact analyticBandCeiling_band cap Q O j fun t band =>
    ⟨fun mem => move.2.joined t mem (band.symm ▸ held), move.2.transitions t⟩

theorem cleanupCeiling_retained (A : PacketTuple C s) (rate : Fin m → ℝ)
    (later : LaterRequestExtension O Q)
    (old : ∀ j ∈ O.retainedJoins, O.maximumJoinEpsilon j ≤ analyticBandCeiling (cleanupCeiling A rate) O j) :
    ∀ j ∈ O.retainedJoins, Q.maximumJoinEpsilon j ≤ analyticBandCeiling (cleanupCeiling A rate) Q j := by
  intro j hj
  rw [analyticBandCeiling_retained _ later hj]
  exact ((refines_iff.mp later.1).1.angle j).trans (old j hj)

theorem clean_of_fixedChildren (H : RegularOperation A B)
    (family : ControlledPacketTests F b O ι) (e : Fin s)
    {E : ∀ i, PacketEvaluation (A.core e) ((memberFamily H family Q).test i)}
    (bounds : DifferentiatedPacketBounds (memberFamily H family Q) E)
    (canonical : ∀ t ht, (bounds.transition t ht).truncation.terms =
      (sourcePrefixTruncation (A.core e).tree t.sign t.band t.prefixValues t.budget).terms)
    {rate : Fin m → ℝ} (pos : ∀ j, 0 < rate j)
    (t : TransitionRequest m) (ht : t ∈ Q.transitions)
    (angle : O.maximumJoinEpsilon t.band ≤ analyticBandCeiling (cleanupCeiling A rate) Q t.band)
    {K : ℝ} (nonneg : 0 ≤ K) {far : RateThreshold m}
    (names : ∀ d ∈ far.comparisons, ∃ u ∈ family.threshold.comparisons, d.1 = u.1)
    (decay : Cleanup.ZeroSubtreeChildDecay (memberFamily H family Q) E ⟨t.sign, t.band, 0, 0⟩
      (sourcePrefixTruncation (A.core e).tree t.sign t.band 0 0).terms (rate t.band) K far) :
    ∃ (M : ℝ) (gate : RateThreshold m), 0 ≤ M ∧
      (∀ d ∈ gate.comparisons, ∃ u ∈ family.threshold.comparisons, d.1 = u.1) ∧
      Cleanup.CleanedTransition (memberFamily H family Q) E ⟨t.sign, t.band, 0, memberBudget A t⟩
        (sourcePrefixTruncation (A.core e).tree t.sign t.band 0 (memberBudget A t)).terms M gate := by
  let step : TransitionRequest m := ⟨t.sign, t.band, 0, memberBudget A t⟩
  have asked : step ∈ (memberDemand H O Q).transitions :=
    memberDemand_transitions H O Q ht (zero_mem_memberTransitions t)
  have read := canonical step asked
  have fixed : Cleanup.ZeroSubtreeChildDecay (memberFamily H family Q) E step
      (bounds.transition step asked).truncation.terms (rate t.band) K far := by
    intro i z here a mem neg
    rw [read] at mem
    have old : a ∈ (sourcePrefixTruncation (A.core e).tree t.sign t.band 0 (memberBudget A t)).terms.filter (· < 0) :=
      Finset.mem_filter.mpr ⟨mem, neg⟩
    rw [negativeTerms_eq] at old
    exact decay i z here a (Finset.mem_filter.mp old).1 neg
  obtain ⟨M, gate, positive, named, clean⟩ := Cleanup.cleanedTransition_of_childDecay bounds asked
    (θ := O.maximumJoinEpsilon t.band) (κ := cleanupBudget A t) (pos _).le nonneg names fixed
    (fun a mem _ => cleanupBudget_le_bound A t e (read ▸ mem))
    (fun i => (family.test i).join_epsilon_guard t.band) (cleanupRateRoom_of_bandCeiling A ht angle)
  rw [read] at clean
  exact ⟨M, gate, positive, named, clean⟩

#print axioms negativeTerms_eq
#print axioms cleanupCeiling_retained
#print axioms clean_of_fixedChildren

end Hilbert16.CleanRoom.PositiveAnalytic
