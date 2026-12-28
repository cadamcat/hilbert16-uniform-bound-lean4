import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.SourceGapMargin
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteFamilyTargets
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.MonomialSkeleton
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalTransition
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TransitionUniform
import Hilbert16.PacketCalculus.FormalRateTranslation
/-!
# Transition remainders of the displayed monomial
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest Hilbert16.CleanRoom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section RawInputLeaves

variable (F) (C : PacketCore Tag F n b) (γ : Space m)
  (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
  (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
  {R Q : PacketRequest m n k b}
  (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
  (ι : Type) (A_base : ControlledPacketTests F b Q ι)
  (E_base : ∀ i, PacketEvaluation C (A_base.test i))
  (B_base : DifferentiatedPacketBounds A_base E_base)
  (K : ℝ)


/- Task sheet. Source: 04-calculus.tex:245–354 (finite coefficient rules, rate difference
(calculus-rate-difference), later shift (calculus-later-shift), dependent powers), 141–158
(background transitions), 401–452 (product estimates with deeper truncation); 02-flags.tex:735–775.
Idea: the displayed raw at (band d, prefix α) is a Taylor raw `taylorLifted C sign d terms` (or a band
monomial / root monomial, its special cases); its children are the Taylor raws of `childTerms`
(TaylorTerms.lean:62–75), built from `expandTerm` (TaylorTerms.lean:44), which formally expands each term
`c · ∏ background-atlas raws · exp (∑ p_l b_{l,d}) · exp (-∑_{l≥d} μ_l Z_{l,d})` in powers of
`W_d = exp (-Z_{d,d})` below the cutoff `M = childCutoff budget`. Prove, pointwise at the test input on the
band-d fringe (ambient representatives, `JetBound`, SubJetBounds.lean / JetBounds.lean), that every
formal step is an actual identity up to `O(exp (-M Re Z_{d,d}))` with all requested jets:
(a) background-atlas raws: `B_base.background_transition` at the plan's background truncation;
(b) background increments `b_{l,d} - b_{l,d+1}` and dependent scales: background transitions at prefix 0
    and the triangular flag identity (ScaleJets.lean), jets bounded by `B_base.background_jets` (Tr287);
(c) rate differences `Z_{l,d} - Z_{l,d+1}` by descending induction on l (calculus-rate-difference);
(d) truncated products / exponentials (`mulTrunc`, `expTrunc`, `expSubOne`): Taylor remainder of exp
    with bounded argument, product estimate with deeper truncation;
then sum over the finitely many terms and regroup by exponent (`childTerms`). Constants: K from the
growth constant `K` of `_hG`, `B_base.constant`, the background-jet constant, word length, and the
finite term data; `H` = the base threshold plus the comparisons making `|W_d| ≤ 1/2` and the later
scales small on the fringe. Large: split into sub-lemmas (a)–(d) in this file (≤ 300 lines each).
-/
/-- The differentiated remainder estimate at one of the displayed plan's
actual truncations.
Source: 04-calculus.tex:288–354; 02-flags.tex:735–775. -/
def DisplayedTransitionEstimateAt (t : TransitionRequest m) (H : RateThreshold m) (D : ℝ) : Prop :=
  ∀ (i : ι) (word : List (ComplexDerivativeSlot (n + k))),
    word ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).derivatives →
    ∀ z : ℂ, z ∈ ((A_base.test i).geometry.room t.sign t.band).fringe →
    (A_base.test i).InWindow B_base.threshold z.re → H.Ready (A_base.test i).path z.re →
    ‖transitionRemainderJet (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i))
      t (sourcePrefixTruncation (displayedPacketTree F C γ scaleCoeff) t.sign t.band t.prefixValues
        t.budget).terms word z‖ ≤
      D * Real.exp (-t.budget *
        (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re)

/-- The differentiated estimates share one threshold and one constant. -/
def DisplayedTransitionEstimate (H : RateThreshold m) (D : ℝ) : Prop :=
  ∀ t ∈ R.transitions,
    DisplayedTransitionEstimateAt F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base t H D

/-- Every fixed displayed plan transition holds after rate-and-gap
comparisons in addition to the base bounds' threshold.
Source: 04-calculus.tex:46–77,288–354. -/
def DisplayedNumericalTransitions : Prop :=
  ∃ (H : RateThreshold m) (D : ℝ), CommonFar A_base H ∧
    DisplayedTransitionEstimate F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base
      ⟨B_base.threshold.comparisons ++ H.comparisons⟩ D

/-- Leaf: differentiated transition remainders of the displayed tree at the
plan truncations (Taylor remainders of the band expansion). Open contract
question: the differentiated weights of the children just above the budget need
bounded background jets, which the bounds of the packet data control only up to
exponential growth.
Source: 04-calculus.tex:288–354; 02-flags.tex:735–775. -/
theorem displayedTransitionBound_exists (_hG : PacketLabelGrowth A_base E_base
      (displayedSourceRequest F C γ scaleCoeff scaleRep R) K)
    (_hside : displayedSideNeed F C γ scaleCoeff R K ≤ Q.minimumSideWeight) :
    ∃ (H : RateThreshold m) (K : ℝ),
      (∀ e ∈ H.comparisons, ∃ t ∈ A_base.threshold.comparisons, e.1 = t.1) ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions) (i : ι)
      (word : List (ComplexDerivativeSlot (n + k))),
      word ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).derivatives →
      ∀ z : ℂ, z ∈ ((A_base.test i).geometry.room t.sign t.band).fringe →
      (A_base.test i).InWindow B_base.threshold z.re → H.Ready (A_base.test i).path z.re →
      ‖transitionRemainderJet (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i))
        t (sourcePrefixTruncation (displayedPacketTree F C γ scaleCoeff) t.sign t.band t.prefixValues
          t.budget).terms
        word z‖ ≤
        K * Real.exp (-t.budget *
          (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  obtain ⟨H, D, _, hH, hbound⟩ := displayedTransitions_error_uniform
    C γ scaleCoeff scaleRep h_src A_base E_base B_base K _hG _hside
  exact ⟨H, D, hH, hbound⟩

/-- On a finite family the fixed displayed transition estimates hold
after a common numerical threshold, including when the original family
lists additional comparisons.
Source: 04-calculus.tex:46–77,288–354. -/
theorem displayedNumericalTransitions_of_finite_family [Finite ι]
    (growth : PacketLabelGrowth A_base E_base (displayedSourceRequest F C γ scaleCoeff scaleRep R) K)
    (side : displayedSideNeed F C γ scaleCoeff R K ≤ Q.minimumSideWeight) :
    DisplayedNumericalTransitions F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base := by
  obtain ⟨H, D, names, estimates⟩ :=
    displayedTransitionBound_exists F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base K growth side
  obtain ⟨tail, numeric, ready⟩ := forwardThreshold_of_eventually_ready A_base
    (finiteFamily_eventually_ready A_base names)
  refine ⟨tail, D, numeric, fun t ht i word hw z hz baseline cut => ?_⟩
  exact estimates t ht i word hw z hz baseline
    (ready i z.re ((A_base.test i).path_backstep.trans baseline.1)
      ((RateThreshold.ready_append B_base.threshold tail).mp cut).2)

/-- At every band of a numerical response family, the fixed planned growth
and the side weight give the differentiated displayed transition estimate.
The existing baseline remains in force on the entire backward window.
Source: 04-calculus.tex:46–77,288–354. -/
theorem displayedNumericalTransitions_of_rate_family
    (rates : CommonFar A_base A_base.threshold)
    (growth : PacketLabelGrowth A_base E_base (displayedSourceRequest F C γ scaleCoeff scaleRep R) K)
    (side : displayedSideNeed F C γ scaleCoeff R K ≤ Q.minimumSideWeight) :
    DisplayedNumericalTransitions F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base := by
  obtain ⟨H, D, names, estimates⟩ :=
    displayedTransitionBound_exists F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base K growth side
  refine ⟨H, D, ?_, ?_⟩
  · intro e he
    obtain ⟨d, hd, same⟩ := names e he
    rw [same]
    exact rates d hd
  · intro t ht i word hw z hz baseline ready
    exact estimates t ht i word hw z hz baseline
      ((RateThreshold.ready_append B_base.threshold H).mp ready).2

/-- The terminal estimates already have a numerical tail. Combine them
with numerical estimates of just the nonterminal transitions of the same
plan, retaining the actual base response throughout.
Source: 04-calculus.tex:46–77,288–354. -/
theorem displayedNumericalTransitions_of_nonterminal
    (nonterminal : ∀ t ∈ R.transitions, t.band.val + 1 < m →
      ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧ CommonFar A_base H ∧
        DisplayedTransitionEstimateAt F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base t H D) :
    DisplayedNumericalTransitions F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base := by
  have localBound (q : {t // t ∈ R.transitions}) :
      ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧ CommonFar A_base H ∧
        DisplayedTransitionEstimateAt F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base q.1 H D := by
    obtain ⟨t, ht⟩ := q
    by_cases next : t.band.val + 1 < m
    · exact nonterminal t ht next
    · have terminal : t.band.val + 1 = m := by have := t.band.isLt; omega
      obtain ⟨H, D, nonnegative, numeric, estimate⟩ :=
        displayedTerminalTransition_error_uniform C γ scaleCoeff scaleRep h_src A_base E_base B_base
          t ht terminal
      refine ⟨H, D, nonnegative, numeric, fun i word hw z hz base ready => ?_⟩
      apply (estimate i word hw z hz base ready).trans
      have phase := fringe_diagonal_real_nonneg i t.sign t.band hz
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) nonnegative
  choose cuts constants nonnegative numeric estimates using localBound
  let total : RateThreshold m := ⟨R.transitions.attach.flatMap fun q => (cuts q).comparisons⟩
  let bound := (R.transitions.attach.map constants).sum
  refine ⟨total, bound, ?_, ?_⟩
  · intro e he
    obtain ⟨q, _, present⟩ := List.mem_flatMap.mp he
    exact numeric q e present
  · intro t ht i word hw z hz base ready
    let q : {t // t ∈ R.transitions} := ⟨t, ht⟩
    have qMem := List.mem_attach R.transitions q
    have readyAt : (cuts q).Ready (A_base.test i).path z.re :=
      fun e he => ready e (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, qMem, he⟩))
    have leBound : constants q ≤ bound :=
      List.single_le_sum (fun c hc => by
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc
        exact nonnegative p) _ (List.mem_map.mpr ⟨q, qMem, rfl⟩)
    exact (estimates q i word hw z hz base readyAt).trans
      (mul_le_mul_of_nonneg_right leBound (Real.exp_nonneg _))

#print axioms displayedNumericalTransitions_of_finite_family
#print axioms displayedNumericalTransitions_of_rate_family
#print axioms displayedNumericalTransitions_of_nonterminal

end RawInputLeaves

end Hilbert16.ExponentialMonomial
