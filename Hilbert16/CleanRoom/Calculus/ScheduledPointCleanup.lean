import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.CleanedTransitionOn
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwningParts
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyInputs
import Hilbert16.CleanRoom.Calculus.SolvedTransition
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialPointSteps
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.SourceRequirements
/-! # The angle of a deleted child at a sheet trial

Use the original differentiated transition at the sheet point. The
negative children are estimated only at the selected points of this
band. The number of additional words can affect the far threshold
and the constant. The exponential cost depends only on the transition.
Source: `03-separation.tex:132–147`, `04-calculus.tex:407–432,494–537,839–869,971–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {point : ι → ℂ} {owner : ι → Bool × Fin m} {rate : ℝ}

def deletionCost (C : PacketCore Tag F n b) (t : TransitionRequest m) : ℝ :=
  1 + |t.budget + 1| + |childLowerBound C.tree t.sign t.band 0|

theorem deletionCost_pos (C : PacketCore Tag F n b) (t : TransitionRequest m) : 0 < deletionCost C t :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg one_pos (abs_nonneg _)) (abs_nonneg _)

def deletionCap (C : PacketCore Tag F n b) (rate : ℝ) (t : TransitionRequest m) : ℝ :=
  rate / (2 * deletionCost C t)

theorem deletionCap_pos (C : PacketCore Tag F n b) (pos : 0 < rate) (t : TransitionRequest m) :
    0 < deletionCap C rate t :=
  div_pos pos (mul_pos two_pos (deletionCost_pos C t))

def NegativeAtTrial (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (point : ι → ℂ) (owner : ι → Bool × Fin m) (t : TransitionRequest m) (d : ℕ) (rate : ℝ) : Prop :=
  ∃ (M : ℝ) (gate : RateThreshold m), 0 ≤ M ∧ CommonFar A gate ∧
    ∀ i, owner i = (t.sign, t.band) → ClearPoint (A.test i) t.sign t.band (point i) →
      ((A.test i).geometry.room t.sign t.band).good (point i).re < signedHeight t.sign (point i) →
      ForwardTarget A gate i (point i) → ∀ a ∈ C.tree.children t.sign t.band t.prefixValues, a < 0 →
        point i ∈ (E i).domain t.sign (PacketLabel.child t.band t.prefixValues a) →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ d →
          ‖((E i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet w (point i)‖ ≤
            M * Real.exp (-rate * (A.test i).path.joinCost t.band (point i).re)

set_option maxHeartbeats 2600000 in
theorem cleanedStepAtTrial (B : DifferentiatedPacketBounds A E)
    (rates : CommonFar A A.threshold)
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ d → w ∈ R.derivatives)
    {t : TransitionRequest m} (ht : t ∈ R.transitions) (zero : t.prefixValues = 0)
    (pos : 0 < rate) (angles : R.maximumJoinEpsilon t.band ≤ deletionCap C rate t)
    (negative : NegativeAtTrial A E point owner t d rate) :
    ∃ (gate : RateThreshold m) (M : ℝ), CommonFar A gate ∧ 0 ≤ M ∧
      ∀ i, owner i = (t.sign, t.band) →
        StepPaidAt A (fun i => (E i).lift) (fun i => nextLift (E i)) (fun s j => C.logarithm s j j)
          C.toPacketAtlas true d gate M i t (point i) := by
  obtain ⟨K, far, K0, common, decay⟩ := negative
  let here (i : ι) (z : ℂ) := B.threshold.Ready (A.test i).path z.re ∧ z = point i ∧ owner i = (t.sign, t.band) ∧
    ClearPoint (A.test i) t.sign t.band z ∧
    ((A.test i).geometry.room t.sign t.band).good z.re < signedHeight t.sign z ∧
    RateReady A.threshold (A.test i).path z.re
  let cut := (B.transition t ht).truncation
  have loss (a : ℝ) (term : a ∈ cut.terms) (_ : a < 0) : t.budget + 1 - a ≤ deletionCost C t := by
    have mem := ((cut.exact_terms a).mp term).1
    rw [zero] at mem
    have lower := childLowerBound_le C.tree t.sign t.band 0 mem
    unfold deletionCost
    linarith only [lower, le_abs_self (t.budget + 1), neg_le_abs (childLowerBound C.tree t.sign t.band 0)]
  have paid : 2 * R.maximumJoinEpsilon t.band * deletionCost C t ≤ rate := by
    have bound := (le_div_iff₀ (mul_pos two_pos (deletionCost_pos C t))).mp angles
    simpa only [mul_assoc, mul_left_comm (R.maximumJoinEpsilon t.band) (2 : ℝ)] using bound
  obtain ⟨M, gate, M0, names, estimates⟩ := Cleanup.cleanedTransitionOn_of_childDecay B ht pos.le K0
    common.expressions here (fun w => w.length ≤ d) (fun _ _ short sub => sub.length_le.trans short)
    (by
      rintro i _ admitted ⟨start, rfl, owned, clear, high, ready⟩ a mem neg w _ short
      have here := (PositiveAnalytic.transition_paid_domains t cut.terms ((B.transition t ht).evaluation i)
        (z := point i) ⟨admitted.1, admitted.2.1, start⟩).2 a mem
      exact decay i owned clear high ⟨admitted.2.1, ready, admitted.2.2⟩ a ((cut.exact_terms a).mp mem).1 neg here w short)
    loss (fun i => (A.test i).join_epsilon_guard t.band) paid
  have named : CommonFar A gate := by
    intro e he
    obtain ⟨x, hx, eq⟩ := names e he
    rw [eq]
    exact rates x hx
  have bounded : CommonFar A B.threshold := by
    intro e he
    obtain ⟨x, hx, eq⟩ := B.threshold_expressions e he
    rw [eq]
    exact rates x hx
  refine ⟨⟨gate.comparisons ++ B.threshold.comparisons⟩, M, named.append bounded, M0, ?_⟩
  intro i owned clear high target
  obtain ⟨ready, initial⟩ := (RateThreshold.ready_append gate B.threshold).mp target.2.2
  have fringe := fringe_of_clear clear high
  have region : point i ∈ (A.test i).admittedRegion B.threshold t.sign t.band .fringe :=
    ⟨fringe, target.1, initial⟩
  obtain ⟨parent, child⟩ := PositiveAnalytic.transition_paid_domains t cut.terms ((B.transition t ht).evaluation i) region
  let terms := cut.terms.filter (0 ≤ ·)
  let eval := transitionFormulaEvaluationOn (E i) t terms (D := {point i})
    (singleton_subset_iff.mpr fringe) (singleton_subset_iff.mpr parent)
    (fun a ha => singleton_subset_iff.mpr (child a (Finset.mem_filter.mp ha).1))
  refine ⟨cut, (B.transition t ht).truncation_terms, ?_⟩
  exact stepAt_of_formula (p := .raw t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (L := .logarithm t.sign t.band t.band) (c := fun a => .raw t.sign (PacketLabel.child t.band t.prefixValues a))
    (terms := terms) eval (mem_singleton _) ((E i).raw_lift _ _ _) ((E i).logarithm_lift _ _ _)
    (fun a _ => raw_nextLift (E i) _ _ _ a) fringe.1 (fun w hw =>
      estimates i _ ⟨fringe, target.1, ready⟩ ⟨initial, rfl, owned, clear, high, target.2.1⟩ w (words w hw) hw)

#print axioms deletionCap_pos
#print axioms cleanedStepAtTrial

end Hilbert16.CleanRoom.Series
