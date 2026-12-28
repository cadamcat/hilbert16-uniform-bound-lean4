import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.ScheduledPointCleanup
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledTrialNegative
import Hilbert16.CleanRoom.Calculus.SolvedTransition
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialBandReads
import Hilbert16.CleanRoom.Calculus.TrialPointSteps
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.Retest.FormalArray
/-! # The finite list of cleaned steps on one sheet

Every negative child at the final level is on the canonical cut
and hence in the ordinary room of the marked answer. At the other
levels use the fixed jets of the second reading. Combine the finite
set of constants and thresholds only after the bands have been paid.
Source: `03-separation.tex:91–147,191–205`, `04-calculus.tex:101–127,494–537,839–869,971–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint JointGrowth JointGrowth.ReserveDraft Hilbert16.PacketCalculus

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {point : ι → ℂ} {owner : ι → Bool × Fin m} {rate : ℝ} {lift : ι → Bool → Fin m → Tag}

theorem negativeAtTrial_of_cuts (positive : C.tree.array.IsPositive)
    (cuts : WorkingCuts C R) (canonical : ∀ t ht, (cuts.truncation t ht).terms =
      (sourcePrefixTruncation C.tree t.sign t.band t.prefixValues t.budget).terms)
    (fit : FitsAll C R.ordinary R) (marks : ∀ i, (E i).lift = lift i)
    (child : TrialChildJets A C point owner lift d rate)
    {t : TransitionRequest m} (asked : t ∈ R.transitions) (zero : t.prefixValues = 0) :
    NegativeAtTrial A E point owner t d rate := by
  by_cases next : t.band.val + 1 < m
  · exact child.atTransition marks zero next
  apply negativeAtTrial_last positive zero (by omega)
  intro a mem neg terminal
  have item : a ∈ (cuts.truncation t asked).terms := by
    rw [canonical]
    apply ((sourcePrefixTruncation C.tree t.sign t.band t.prefixValues t.budget).exact_terms a).mpr
    exact ⟨by rwa [zero], neg.trans (sourcePrefixTruncation_positive _ _ _ _ _)⟩
  have used := cuts.child_use t asked a item
  rw [zero] at used
  refine subset_closure.trans (fit.1 t.sign _ terminal ?_)
  exact Or.inr (Or.inl ⟨_, used, by simp [PacketRequest.empty], rfl, rfl⟩)

set_option maxHeartbeats 2600000 in
theorem cleanedStepsAtTrials (positive : C.tree.array.IsPositive)
    (cuts : WorkingCuts C R) (canonical : ∀ t ht, (cuts.truncation t ht).terms =
      (sourcePrefixTruncation C.tree t.sign t.band t.prefixValues t.budget).terms)
    (fit : FitsAll C R.ordinary R) (B : DifferentiatedPacketBounds A E)
    (rates : CommonFar A A.threshold) (marks : ∀ i, (E i).lift = lift i)
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ d → w ∈ R.derivatives)
    (child : TrialChildJets A C point owner lift d rate) (pos : 0 < rate)
    (cutsRead : List (TransitionRequest m)) (included : ∀ t ∈ cutsRead, t ∈ R.transitions)
    (angles : ∀ t ∈ cutsRead, t.prefixValues = 0 → R.maximumJoinEpsilon t.band ≤ deletionCap C rate t) :
    ∃ (H : RateThreshold m) (M : ℝ), CommonFar A H ∧
      ∀ Z : List (TransitionRequest m), (∀ t ∈ Z, t ∈ cutsRead ∧ t.prefixValues = 0) →
        ∃ next : ι → Bool → Fin m → Tag,
          (∀ i sign j (h : j.val + 1 < m), next i sign j = lift i sign ⟨j.val + 1, h⟩) ∧
          StepsPaidAt A point owner lift next (fun s j => C.logarithm s j j) C.toPacketAtlas true Z d H M := by
  classical
  let I := {t : TransitionRequest m // t ∈ cutsRead ∧ t.prefixValues = 0}
  letI : Fintype I := (cutsRead.finite_toSet.subset (fun _ h => h.1 : {t | t ∈ cutsRead ∧ t.prefixValues = 0} ⊆ _)).fintype
  choose gate K common nonneg read using fun x : I =>
    cleanedStepAtTrial B rates words (included _ x.property.1) x.property.2 pos
      (angles _ x.property.1 x.property.2)
      (negativeAtTrial_of_cuts positive cuts canonical fit marks child (included _ x.property.1) x.property.2)
  obtain ⟨far, named, ready⟩ := exists_commonFar_finite A gate common
  refine ⟨far, ∑ x, K x, named, fun Z asks => ⟨fun i => nextLift (E i), ?_, ?_⟩⟩
  · intro i sign j h
    simp only [nextLift, dite_eq_left h, marks]
  · have eq : lift = fun i => (E i).lift := (funext marks).symm
    rw [eq]
    intro i t ht owned clear high target
    let x : I := ⟨t, asks t ht⟩
    obtain ⟨cut, small, paid⟩ := read x i owned clear high
      ⟨target.1, target.2.1, ready x _ _ target.2.2⟩
    have le : K x ≤ ∑ y, K y := Finset.single_le_sum (fun y _ => nonneg y) (Finset.mem_univ x)
    exact ⟨cut, small, paid.mono le_rfl (mul_le_mul_of_nonneg_right le (Real.exp_pos _).le)⟩

#print axioms negativeAtTrial_of_cuts
#print axioms cleanedStepsAtTrials

end Hilbert16.CleanRoom.Series
