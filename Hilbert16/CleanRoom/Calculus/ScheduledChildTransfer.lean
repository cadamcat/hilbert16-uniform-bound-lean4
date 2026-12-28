import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FiniteTrialAccess
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.CleanedTransitions
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCleanedStep
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwningParts
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindowCleanup
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.ScheduledChildTargets
import Hilbert16.CleanRoom.Calculus.SolvedTransition
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowServingReads
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
/-! # The negative jets on the literal reading fringe

The old positive gap transition controls a negative child on the
serving trial. At the marked point the lifted germs give equal jets.
The reference logarithm and its rate at the same point also give
the identical join cost.
Source: `03-separation.tex:91–147,1335–1354`, `04-calculus.tex:46–77,494–537,839–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q S : PacketRequest m n k b} {ι κ : Type}

set_option maxHeartbeats 2600000 in
theorem childDecay_of_markedWindowTrials
    (family : ControlledPacketTests F b R ι) {evaluation : ∀ i, PacketEvaluation C (family.test i)}
    (bounds : DifferentiatedPacketBounds family evaluation) (sign : Bool) (j : Fin m) (next : j.val + 1 < m)
    {budget : ℝ} (ht : (⟨sign, j, 0, budget⟩ : TransitionRequest m) ∈ R.transitions)
    (terms : (bounds.transition _ ht).truncation.terms = (sourcePrefixTruncation C.tree sign j 0 budget).terms)
    {context : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ}
    {near : Set (ComplexSpace n)} {order : ℕ} {P : PacketRequest m n k b}
    {reference : ControlledPacketTests F b P κ} {X : WindowFrameTrials context near order reference}
    (serving : WindowFrameServing context mark power Q X) (member : κ → ι)
    {seed : ∀ a, PacketFlagEvaluation C (serving.actual.test a)}
    (O : FlagPacketResponse serving.actual seed) (kept : O.KeepsJoins)
    (words : R.derivatives ⊆ S.derivatives) {rate start : ℝ} (read : TargetChildJets O S rate start)
    (service : RateThreshold m) (serviceCommon : CommonFar family service)
    (cover : ∀ i, ∀ z ∈ (family.test i).admittedRegion service sign j .fringe,
      ∃ a : κ, member a = i ∧ X.point a = z ∧ X.sign a = sign ∧ X.band a = j)
    (input : ∀ a, X.input a = (family.test (member a)).input (X.point a))
    (marks : ∀ a, (seed a).lift = mark (family.test (member a)).path.freeLog)
    (germGate : RateThreshold m) (germCommon : CommonFar family germGate)
    (germs : ∀ i s l z, z ∈ ((family.test i).geometry.room s l).domain →
      germGate.Ready (family.test i).path z.re →
      SameGerms C s l ((evaluation i).lift s l) (mark (family.test i).path.freeLog s l) ((family.test i).input z))
    (lower : ∀ a, (X.point a) ∈ ((family.test (member a)).geometry.room (X.sign a) (X.band a)).fringe →
      ((reference.test a).geometry.room (X.sign a) (X.band a)).good (X.point a).re -
        ((reference.test a).geometry.room (X.sign a) (X.band a)).collarWidth (X.point a).re <
      signedHeight (X.sign a) (X.point a))
    (lead : ∀ a, (serving.actual.test a).geometry.commonStart + start < (X.point a).re)
    (path : ∀ a, (reference.test a).path = (family.test (member a)).path) :
    ∃ (M : ℝ) (gate : RateThreshold m), 0 ≤ M ∧
      (∀ c ∈ gate.comparisons, ∃ d ∈ family.threshold.comparisons, c.1 = d.1) ∧
      Cleanup.ZeroSubtreeChildDecay family evaluation ⟨sign, j, 0, 0⟩
        (sourcePrefixTruncation C.tree sign j 0 0).terms rate M gate := by
  obtain ⟨K, far, nonnegative, common, started, decay⟩ := read
  let total : RateThreshold m := ⟨(service.comparisons ++ germGate.comparisons) ++ far.comparisons⟩
  let gate : RateThreshold m := ⟨total.comparisons ++ bounds.threshold.comparisons⟩
  have named : CommonFar family total := (serviceCommon.append germCommon).append common
  refine ⟨K, gate, nonnegative, fun c mem => ?_, ?_⟩
  · rcases List.mem_append.mp mem with left | right
    · exact named.expressions c left
    · exact bounds.threshold_expressions c right
  intro i z ready t term neg word asked
  obtain ⟨rTotal, rBounds⟩ := (RateThreshold.ready_append total bounds.threshold).mp ready.2.2
  obtain ⟨atBoth, atFar⟩ := (RateThreshold.ready_append
    ⟨service.comparisons ++ germGate.comparisons⟩ far).mp rTotal
  obtain ⟨atService, atMarks⟩ := (RateThreshold.ready_append service germGate).mp atBoth
  obtain ⟨a, rfl, rfl, side, band⟩ := cover i z ⟨ready.1, ready.2.1, atService⟩
  have readyRef : far.Ready (reference.test a).path (X.point a).re := by rw [path]; exact atFar
  have target := serving.target_of_ready common a readyRef
  have clear : ClearPoint (serving.actual.test a) sign j (X.point a) := by
    simpa only [side, band] using serving.clearPoint a
  have high : ((serving.actual.test a).geometry.room sign j).good (X.point a).re < signedHeight sign (X.point a) := by
    have old : X.point a ∈ ((family.test (member a)).geometry.room (X.sign a) (X.band a)).fringe := by
      rw [side, band]
      exact ready.1
    let above (s : Bool) (l : Fin m) : Prop :=
      ((serving.actual.test a).geometry.room s l).good (X.point a).re < signedHeight s (X.point a)
    exact (congrArg₂ above side band).mp (serving.above a (X.band a) (lower a old))
  have fringe := (clear.narrow O ((started a _ target).1 clear.past) kept).2 high
  have late : start ≤ familyLead serving.actual a (X.point a) := by
    unfold familyLead
    linarith [(serving.actual.test a).geometry_backstep, lead a]
  have child : t ∈ C.tree.children sign j 0 := (((sourcePrefixTruncation C.tree sign j 0 0).exact_terms t).mp term).1
  obtain ⟨there, estimate⟩ := decay a sign j (X.point a) next fringe target late t child neg
  have recorded : t ∈ (bounds.transition _ ht).truncation.terms := by
    rw [terms]
    exact ((sourcePrefixTruncation C.tree sign j 0 budget).exact_terms t).mpr
      ⟨child, neg.trans (sourcePrefixTruncation_positive _ _ _ _ _)⟩
  have here := (transition_paid_domains _ _ ((bounds.transition _ ht).evaluation (member a))
    (z := X.point a) ⟨ready.1, ready.2.1, rBounds⟩).2 t recorded
  have nextRoom := (family.test (member a)).geometry.fringe_overlap sign j next ready.1
  have germ := germs (member a) sign ⟨j.val + 1, next⟩ (X.point a) nextRoom atMarks
  have lift : (O.evaluation a).lift = mark (family.test (member a)).path.freeLog :=
    (funext fun s => funext fun l => O.lifts a s l).trans (marks a)
  have same := ((O.same_inputs a).input_eq (X.point a)).symm.trans ((serving.input_point a).trans (input a))
  have raw : ((evaluation (member a)).raw sign (PacketLabel.child j 0 t)).jet word (X.point a) =
      ((O.evaluation a).raw sign (PacketLabel.child j 0 t)).jet word (X.point a) := by
    refine liftedEvaluation_jet_eq_of_sameGerm _ _ here there same.symm ?_ word
    rw [Hilbert16.CleanRoom.Series.raw_nextLift, Hilbert16.CleanRoom.Series.raw_nextLift]
    simp only [Hilbert16.CleanRoom.Series.nextLift, dite_eq_left next, lift]
    exact germ.raw _ rfl
  have cost : (serving.actual.test a).path.joinCost j (X.point a).re =
      (family.test (member a)).path.joinCost j (X.point a).re := by
    unfold FreePath.joinCost FreePath.scale
    rw [serving.logarithm_eq, serving.rate_eq, path]
  have paid := estimate word (words asked)
  rw [← raw, cost] at paid
  exact paid

#print axioms childDecay_of_markedWindowTrials

end Hilbert16.CleanRoom.PositiveAnalytic
