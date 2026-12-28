import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.CleanedTransitions
import Hilbert16.CleanRoom.Calculus.FormulaGerms
import Hilbert16.CleanRoom.Calculus.MarkReads
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEarlierWindow
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwningParts
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticPreparedCleanup
import Hilbert16.CleanRoom.Calculus.SolvedTransition
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-! # Cleaned transitions at marked representatives -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.ExponentialMonomial Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.Series
open Hilbert16.PacketCalculus (transitionWeightJet_congr_logarithm)
open Hilbert16.PacketCalculus.SourceAlgebra (transitionFormula_jet_eq_on)

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q : PacketRequest m n k b} {ι : Type}

/-- At the evaluation's own marks, a bound in representatives is a bound
for the explicit transition jets. Source: `04-calculus.tex:95–109,494–537`. -/
theorem transitionRemainder_le_of_stepAt {T : PacketTest F n b R} (E : PacketEvaluation C T)
    (t : TransitionRequest m) {terms : Finset ℝ} {z : ℂ}
    (fringe : z ∈ (T.geometry.room t.sign t.band).fringe)
    (parent : z ∈ E.domain t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (children : ∀ a ∈ terms, z ∈ E.domain t.sign (PacketLabel.child t.band t.prefixValues a))
    {order : ℕ} {bound : ℝ}
    (step : StepAt (C.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩)
      (fun a => C.raw t.sign (PacketLabel.child t.band t.prefixValues a)) (C.logarithm t.sign t.band t.band)
      terms (E.lift t.sign t.band) (nextLift E t.sign t.band) (T.input z) order bound)
    (word : List (ComplexDerivativeSlot (n + k))) (asked : word.length ≤ order) :
    ‖transitionRemainderJet E t terms word z‖ ≤ bound := by
  classical
  let p : PacketAtom C := .raw t.sign ⟨t.band.castSucc, t.prefixValues⟩
  let l : PacketAtom C := .logarithm t.sign t.band t.band
  let c (a : ℝ) : PacketAtom C := .raw t.sign (PacketLabel.child t.band t.prefixValues a)
  let V : FormulaEvaluation E (remainderFormula p l c terms) ({z} : Set ℂ) :=
    transitionFormulaEvaluationOn E t terms (singleton_subset_iff.mpr fringe)
      (singleton_subset_iff.mpr parent) (fun a mem => singleton_subset_iff.mpr (children a mem))
  have parentMark : (p.evaluation E).lift = E.lift t.sign t.band := E.raw_lift _ _ _
  have logMark : (l.evaluation E).lift = E.lift t.sign t.band := E.logarithm_lift _ _ _
  have childMark (a : ℝ) : ((c a).evaluation E).lift = nextLift E t.sign t.band := raw_nextLift E _ _ _ a
  obtain ⟨rep, child, log, estimate⟩ : StepAt p.function (fun a => (c a).function) l.function terms
      (E.lift t.sign t.band) (nextLift E t.sign t.band) (T.input z) order bound := step
  let fc (a : ℝ) : ComplexSpace (n + k) → ℂ :=
    if h : a ∈ terms then (c a).function.value (child ⟨a, h⟩).representative else 0
  have jet := remainder_jet V (mem_singleton z) (fp := p.function.value rep.representative)
    (fL := l.function.value log.representative) (fc := fc)
    (fun r => representative_germ r ⟨rep.representative, rep.contains, rep.same_lift.trans parentMark.symm⟩)
    (fun r => representative_germ r ⟨log.representative, log.contains, log.same_lift.trans logMark.symm⟩)
    (fun a ha r => by
      rw [show fc a = (c a).function.value (child ⟨a, ha⟩).representative from dite_eq_left ha]
      exact representative_germ r
        ⟨(child ⟨a, ha⟩).representative, (child ⟨a, ha⟩).contains,
          (child ⟨a, ha⟩).same_lift.trans (childMark a).symm⟩) word
  change ‖V.jet word z‖ ≤ bound
  rw [jet]
  have same :
      (fun y => p.function.value rep.representative y -
        ∑ a ∈ terms, Complex.exp (-(a : ℂ) * Complex.exp (l.function.value log.representative y)) * fc a y) =
      (fun y => p.function.value rep.representative y -
        ∑ a : terms, Complex.exp (-(a.val : ℂ) * Complex.exp (l.function.value log.representative y)) *
          (c a.val).function.value (child a).representative y) := by
    funext y
    refine congrArg (p.function.value rep.representative y - ·) ?_
    rw [← Finset.sum_coe_sort terms]
    apply Finset.sum_congr rfl
    intro a _
    rw [show fc a.val = (c a.val).function.value (child a).representative from dite_eq_left a.property]
  rw [same]
  exact estimate word asked

/-- At a common input, agreement of germs gives agreement of the independent
jets even when the two evaluations use different marks.
Source: `04-calculus.tex:90–109,223–241`. -/
theorem liftedEvaluation_jet_eq_of_sameGerm {Lift : Type} {d : ℕ} {g : LiftedFunction Lift d}
    {D D' : Set ℂ} {input input' : ℂ → ComplexSpace d}
    (E : LiftedEvaluation g D input) (E' : LiftedEvaluation g D' input') {z : ℂ}
    (inside : z ∈ D) (inside' : z ∈ D') (same : input z = input' z)
    (germ : SameGermAt g E.lift E'.lift (input z)) (word : List (ComplexDerivativeSlot d)) :
    E.jet word z = E'.jet word z := by
  obtain ⟨parent, jets⟩ := E.representative_at inside rfl rfl
  obtain ⟨target, jets'⟩ := E'.representative_at inside' rfl same.symm
  obtain ⟨there, sameGerm⟩ := germ parent
  have near := sameGerm.trans (representative_germ there target)
  exact (jets word).trans ((complexIndependentJet_eventuallyEq near word).eq_of_nhds.trans (jets' word).symm)

private theorem matchedScale_eq_of_logarithmJet
    {T : PacketTest F n b R} {U : PacketTest F n b Q} (E : PacketEvaluation C T) (native : PacketEvaluation C U)
    (t : TransitionRequest m) {z : ℂ}
    (room : z ∈ (T.geometry.room t.sign t.band).domain)
    (room' : z ∈ (U.geometry.room t.sign t.band).domain)
    (logarithm : (native.logarithm t.sign t.band t.band).jet [] z = (E.logarithm t.sign t.band t.band).jet [] z) :
    (U.geometry.determination t.sign t.band).scale t.band z =
      (T.geometry.determination t.sign t.band).scale t.band z := by
  unfold BandDetermination.scale
  rw [← native.logarithm_identity t.sign t.band t.band z room',
    ← E.logarithm_identity t.sign t.band t.band z room, logarithm]

private theorem matchedScale_eq
    {T : PacketTest F n b R} {U : PacketTest F n b Q} (E : PacketEvaluation C T) (native : PacketEvaluation C U)
    (t : TransitionRequest m) {z : ℂ}
    (room : z ∈ (T.geometry.room t.sign t.band).domain)
    (room' : z ∈ (U.geometry.room t.sign t.band).domain)
    (input : U.input z = T.input z) (lifts : native.lift = E.lift) :
    (U.geometry.determination t.sign t.band).scale t.band z =
      (T.geometry.determination t.sign t.band).scale t.band z := by
  have logarithm :=
    liftedEvaluation_jet_eq (native.logarithm t.sign t.band t.band) (E.logarithm t.sign t.band t.band)
      (by rw [native.logarithm_lift, E.logarithm_lift, lifts]) room' room input []
  exact matchedScale_eq_of_logarithmJet E native t room room' logarithm

/-- A nonterminal step on a matched trial controls the same remainder on
the reply test. The marked logarithm at the common input determines the
scale in the error. Source: `04-calculus.tex:95–109,494–537,839–855`. -/
theorem transitionRemainder_le_of_matchedStep
    {T : PacketTest F n b R} {U : PacketTest F n b Q} (E : PacketEvaluation C T) (native : PacketEvaluation C U)
    (t : TransitionRequest m) (next : t.band.val + 1 < m) {terms : Finset ℝ} {z : ℂ}
    (fringe : z ∈ (T.geometry.room t.sign t.band).fringe)
    (room : z ∈ (U.geometry.room t.sign t.band).domain)
    (parent : z ∈ E.domain t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (children : ∀ a ∈ terms, z ∈ E.domain t.sign (PacketLabel.child t.band t.prefixValues a))
    (input : U.input z = T.input z) (lifts : native.lift = E.lift)
    {order : ℕ} {bound : ℝ}
    (step : StepAt (C.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩)
      (fun a => C.raw t.sign (PacketLabel.child t.band t.prefixValues a)) (C.logarithm t.sign t.band t.band)
      terms (native.lift t.sign t.band) (nextLift native t.sign t.band) (U.input z) order
      (bound * Real.exp (-t.budget * ((U.geometry.determination t.sign t.band).scale t.band z).re)))
    (word : List (ComplexDerivativeSlot (n + k))) (asked : word.length ≤ order) :
    ‖transitionRemainderJet E t terms word z‖ ≤
      bound * Real.exp (-t.budget * ((T.geometry.determination t.sign t.band).scale t.band z).re) := by
  have scale := matchedScale_eq E native t fringe.1 room input lifts
  have nextMark : nextLift native t.sign t.band = nextLift E t.sign t.band := by
    simp only [nextLift, dite_eq_left next, lifts]
  rw [scale, input, nextMark, lifts] at step
  exact transitionRemainder_le_of_stepAt E t fringe parent children step word asked

/-- The native formula controls the same remainder at the reply point
when the owning and child germs agree there. The owning logarithm also
identifies the scale in the bound.
Source: `04-calculus.tex:95–109,494–537,839–855`. -/
theorem transitionRemainder_le_of_sameGerms
    {T : PacketTest F n b R} {U : PacketTest F n b Q} (E : PacketEvaluation C T) (native : PacketEvaluation C U)
    (t : TransitionRequest m) (next : t.band.val + 1 < m) (terms : Finset ℝ) {z : ℂ}
    (room : z ∈ (T.geometry.room t.sign t.band).domain)
    (parent : z ∈ E.domain t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (children : ∀ a ∈ terms, z ∈ E.domain t.sign (PacketLabel.child t.band t.prefixValues a))
    (input : U.input z = T.input z)
    (own : SameGerms C t.sign t.band (E.lift t.sign t.band) (native.lift t.sign t.band) (T.input z))
    (child : SameGerms C t.sign ⟨t.band.val + 1, next⟩ (E.lift t.sign ⟨t.band.val + 1, next⟩)
      (native.lift t.sign ⟨t.band.val + 1, next⟩) (T.input z))
    {D : Set ℂ} (fringe : D ⊆ (U.geometry.room t.sign t.band).fringe) (here : z ∈ D)
    (V : FormulaEvaluation native (PacketFormula.transition t.sign t.band t.prefixValues terms.toList) D)
    (word : List (ComplexDerivativeSlot (n + k))) {bound : ℝ}
    (estimate : ‖V.jet word z‖ ≤
      bound * Real.exp (-t.budget * ((U.geometry.determination t.sign t.band).scale t.band z).re)) :
    ‖transitionRemainderJet E t terms word z‖ ≤
      bound * Real.exp (-t.budget * ((T.geometry.determination t.sign t.band).scale t.band z).re) := by
  have room' := (fringe here).1
  obtain ⟨parent', children'⟩ := transition_paid_domains t terms V here
  have raw (j : Fin m) (p : Space j.val) (w : List (ComplexDerivativeSlot (n + k)))
      (h : z ∈ E.domain t.sign ⟨j.castSucc, p⟩) (h' : z ∈ native.domain t.sign ⟨j.castSucc, p⟩)
      (germs : SameGerms C t.sign j (E.lift t.sign j) (native.lift t.sign j) (T.input z)) :
      (native.raw t.sign ⟨j.castSucc, p⟩).jet w z = (E.raw t.sign ⟨j.castSucc, p⟩).jet w z := by
    symm
    refine liftedEvaluation_jet_eq_of_sameGerm _ _ h h' input.symm ?_ w
    rw [E.raw_lift, native.raw_lift]
    exact germs.raw _ rfl
  have log (w : List (ComplexDerivativeSlot (n + k))) :
      (native.logarithm t.sign t.band t.band).jet w z = (E.logarithm t.sign t.band t.band).jet w z := by
    symm
    refine liftedEvaluation_jet_eq_of_sameGerm _ _ room room' input.symm ?_ w
    rw [E.logarithm_lift, native.logarithm_lift]
    exact own.logarithm _
  have remainder : transitionRemainderJet native t terms word z = transitionRemainderJet E t terms word z := by
    unfold transitionRemainderJet
    congr 1
    · exact raw t.band t.prefixValues word parent parent' own
    · refine Finset.sum_congr rfl fun a mem => congrArg List.sum (List.map_congr_left fun qp _ => ?_)
      exact congrArg₂ (· * ·) (transitionWeightJet_congr_logarithm native E t.sign t.band a qp.1 z log)
        (raw ⟨t.band.val + 1, next⟩ (Fin.snoc t.prefixValues a) qp.2 (children a mem) (children' a mem) child)
  rw [transitionFormula_jet_eq_on t terms fringe V word here, remainder,
    matchedScale_eq_of_logarithmJet E native t room room' (log [])] at estimate
  exact estimate

/-- The native transition formula at a matched trial pays the same
derivative word at the reply point. The formula evaluates its own parent
and retained children, and the reply uses the corresponding marked germs.
Source: `04-calculus.tex:95–109,494–537,839–855`. -/
theorem transitionRemainder_le_of_matchedFormula
    {T : PacketTest F n b R} {U : PacketTest F n b Q} (E : PacketEvaluation C T) (native : PacketEvaluation C U)
    (t : TransitionRequest m) (next : t.band.val + 1 < m) (terms : Finset ℝ) {z : ℂ}
    (room : z ∈ (T.geometry.room t.sign t.band).domain)
    (parent : z ∈ E.domain t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (children : ∀ a ∈ terms, z ∈ E.domain t.sign (PacketLabel.child t.band t.prefixValues a))
    (input : U.input z = T.input z) (lifts : native.lift = E.lift)
    {D : Set ℂ} (fringe : D ⊆ (U.geometry.room t.sign t.band).fringe) (here : z ∈ D)
    (V : FormulaEvaluation native (PacketFormula.transition t.sign t.band t.prefixValues terms.toList) D)
    (word : List (ComplexDerivativeSlot (n + k))) {bound : ℝ}
    (estimate : ‖V.jet word z‖ ≤
      bound * Real.exp (-t.budget * ((U.geometry.determination t.sign t.band).scale t.band z).re)) :
    ‖transitionRemainderJet E t terms word z‖ ≤
      bound * Real.exp (-t.budget * ((T.geometry.determination t.sign t.band).scale t.band z).re) := by
  have germs (j : Fin m) : SameGerms C t.sign j (E.lift t.sign j) (native.lift t.sign j) (T.input z) := by
    rw [lifts]
    exact ⟨fun _ _ => .refl _ _ _, fun _ _ _ => .refl _ _ _, fun _ => .refl _ _ _, fun _ => .refl _ _ _⟩
  exact transitionRemainder_le_of_sameGerms E native t next terms room parent children input
    (germs t.band) (germs ⟨t.band.val + 1, next⟩) fringe here V word estimate

/-- Matched trials on the ready owning fringe give the cleaned transition
of the reply. The existing transition pays the raw domains on that fringe.
Source: `04-calculus.tex:46–77,95–109,494–537,839–855`. -/
theorem cleanedTransition_of_matchedSteps (family : ControlledPacketTests F b R ι)
    {evaluation : ∀ i, PacketEvaluation C (family.test i)}
    (bounds : DifferentiatedPacketBounds family evaluation) {t : TransitionRequest m}
    (ht : t ∈ R.transitions) (next : t.band.val + 1 < m) {far : RateThreshold m}
    (named : ∀ c ∈ far.comparisons, ∃ d ∈ family.threshold.comparisons, c.1 = d.1)
    {depth : ℕ} (words : ∀ word ∈ R.derivatives, word.length ≤ depth) {bound : ℝ}
    (read : ∀ i, ∀ z ∈ (family.test i).admittedRegion far t.sign t.band .fringe,
      ∃ (trial : PacketTest F n b Q) (native : PacketEvaluation C trial),
        z ∈ (trial.geometry.room t.sign t.band).domain ∧
        trial.input z = (family.test i).input z ∧ native.lift = (evaluation i).lift ∧
        StepAt (C.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩)
          (fun a => C.raw t.sign (PacketLabel.child t.band t.prefixValues a)) (C.logarithm t.sign t.band t.band)
          ((bounds.transition t ht).truncation.terms.filter (0 ≤ ·))
          (native.lift t.sign t.band) (nextLift native t.sign t.band) (trial.input z) depth
          (bound * Real.exp (-t.budget * ((trial.geometry.determination t.sign t.band).scale t.band z).re))) :
    ∃ cut : RateThreshold m,
      (∀ c ∈ cut.comparisons, ∃ d ∈ family.threshold.comparisons, c.1 = d.1) ∧
      Cleanup.CleanedTransition family evaluation t (bounds.transition t ht).truncation.terms bound cut := by
  let gate : RateThreshold m := ⟨far.comparisons ++ bounds.threshold.comparisons⟩
  refine ⟨gate, fun c mem => ?_, fun i z ready word asked => ?_⟩
  · rcases List.mem_append.mp mem with left | right
    · exact named c left
    · exact bounds.threshold_expressions c right
  · obtain ⟨rFar, rBounds⟩ := (RateThreshold.ready_append far bounds.threshold).mp ready.2.2
    obtain ⟨parent, children⟩ := transition_paid_domains t _ ((bounds.transition t ht).evaluation i)
      ⟨ready.1, ready.2.1, rBounds⟩
    obtain ⟨trial, native, room, input, lifts, step⟩ := read i z ⟨ready.1, ready.2.1, rFar⟩
    exact transitionRemainder_le_of_matchedStep (evaluation i) native t next ready.1 room parent
      (fun a mem => children a (Finset.mem_filter.mp mem).1) input lifts step word (words word asked)

/-- A family of native formulas with matching owning and child germs
supplies the cleaned transition at the reply marks. The ordinary transition
pays the raw domains on the reply fringe.
Source: `04-calculus.tex:46–77,95–109,494–537,839–855`. -/
theorem cleanedTransition_of_germMatchedFormulas (family : ControlledPacketTests F b R ι)
    {evaluation : ∀ i, PacketEvaluation C (family.test i)}
    (bounds : DifferentiatedPacketBounds family evaluation) {t : TransitionRequest m}
    (ht : t ∈ R.transitions) (next : t.band.val + 1 < m) {far : RateThreshold m}
    (named : ∀ c ∈ far.comparisons, ∃ d ∈ family.threshold.comparisons, c.1 = d.1) {bound : ℝ}
    (read : ∀ i, ∀ z ∈ (family.test i).admittedRegion far t.sign t.band .fringe,
      ∃ (trial : PacketTest F n b Q) (native : PacketEvaluation C trial) (D : Set ℂ),
        trial.input z = (family.test i).input z ∧
        SameGerms C t.sign t.band ((evaluation i).lift t.sign t.band) (native.lift t.sign t.band)
          ((family.test i).input z) ∧
        SameGerms C t.sign ⟨t.band.val + 1, next⟩ ((evaluation i).lift t.sign ⟨t.band.val + 1, next⟩)
          (native.lift t.sign ⟨t.band.val + 1, next⟩) ((family.test i).input z) ∧
        D ⊆ (trial.geometry.room t.sign t.band).fringe ∧ z ∈ D ∧
        ∃ V : FormulaEvaluation native
            (PacketFormula.transition t.sign t.band t.prefixValues
              ((bounds.transition t ht).truncation.terms.filter (0 ≤ ·)).toList) D,
          ∀ word ∈ R.derivatives, ‖V.jet word z‖ ≤
            bound * Real.exp (-t.budget * ((trial.geometry.determination t.sign t.band).scale t.band z).re)) :
    ∃ cut : RateThreshold m,
      (∀ c ∈ cut.comparisons, ∃ d ∈ family.threshold.comparisons, c.1 = d.1) ∧
      Cleanup.CleanedTransition family evaluation t (bounds.transition t ht).truncation.terms bound cut := by
  let gate : RateThreshold m := ⟨far.comparisons ++ bounds.threshold.comparisons⟩
  refine ⟨gate, fun c mem => ?_, fun i z ready word asked => ?_⟩
  · rcases List.mem_append.mp mem with left | right
    · exact named c left
    · exact bounds.threshold_expressions c right
  · obtain ⟨rFar, rBounds⟩ := (RateThreshold.ready_append far bounds.threshold).mp ready.2.2
    obtain ⟨parent, children⟩ := transition_paid_domains t _ ((bounds.transition t ht).evaluation i)
      ⟨ready.1, ready.2.1, rBounds⟩
    obtain ⟨trial, native, D, input, own, child, fringe, here, V, estimate⟩ := read i z ⟨ready.1, ready.2.1, rFar⟩
    exact transitionRemainder_le_of_sameGerms (evaluation i) native t next _ ready.1.1 parent
      (fun a mem => children a (Finset.mem_filter.mp mem).1) input own child fringe here V word (estimate word asked)

/-- A family of matched native transition formulas supplies the cleaned
transition for the words requested by the reply. The ordinary transition
pays the raw domains on the reply fringe.
Source: `04-calculus.tex:46–77,95–109,494–537,839–855`. -/
theorem cleanedTransition_of_matchedFormulas (family : ControlledPacketTests F b R ι)
    {evaluation : ∀ i, PacketEvaluation C (family.test i)}
    (bounds : DifferentiatedPacketBounds family evaluation) {t : TransitionRequest m}
    (ht : t ∈ R.transitions) (next : t.band.val + 1 < m) {far : RateThreshold m}
    (named : ∀ c ∈ far.comparisons, ∃ d ∈ family.threshold.comparisons, c.1 = d.1) {bound : ℝ}
    (read : ∀ i, ∀ z ∈ (family.test i).admittedRegion far t.sign t.band .fringe,
      ∃ (trial : PacketTest F n b Q) (native : PacketEvaluation C trial) (D : Set ℂ),
        trial.input z = (family.test i).input z ∧ native.lift = (evaluation i).lift ∧
        D ⊆ (trial.geometry.room t.sign t.band).fringe ∧ z ∈ D ∧
        ∃ V : FormulaEvaluation native
            (PacketFormula.transition t.sign t.band t.prefixValues
              ((bounds.transition t ht).truncation.terms.filter (0 ≤ ·)).toList) D,
          ∀ word ∈ R.derivatives, ‖V.jet word z‖ ≤
            bound * Real.exp (-t.budget * ((trial.geometry.determination t.sign t.band).scale t.band z).re)) :
    ∃ cut : RateThreshold m,
      (∀ c ∈ cut.comparisons, ∃ d ∈ family.threshold.comparisons, c.1 = d.1) ∧
      Cleanup.CleanedTransition family evaluation t (bounds.transition t ht).truncation.terms bound cut := by
  refine cleanedTransition_of_germMatchedFormulas (Q := Q) family bounds ht next named ?_
  intro i z ready
  obtain ⟨trial, native, D, input, lifts, fringe, here, V, estimate⟩ := read i z ready
  have germs (j : Fin m) : SameGerms C t.sign j ((evaluation i).lift t.sign j)
      (native.lift t.sign j) ((family.test i).input z) := by
    rw [lifts]
    exact ⟨fun _ _ => .refl _ _ _, fun _ _ _ => .refl _ _ _, fun _ => .refl _ _ _, fun _ => .refl _ _ _⟩
  exact ⟨trial, native, D, input, germs t.band, germs ⟨t.band.val + 1, next⟩, fringe, here, V, estimate⟩

/-- A cleaned step read on the longer preparation supplies the cleaned
transition at the reply evaluation. The readiness for the original
transition pays the parent and surviving child domains.
Source: `04-calculus.tex:46–77,95–109,494–537`. -/
theorem cleanedTransition_of_preparedSteps (family : ControlledPacketTests F b Q ι)
    {native : ∀ i, PacketEvaluation C (family.test i)} (nativeBounds : DifferentiatedPacketBounds family native)
    (fit : R.Refines Q) (order : R.taylorOrder = Q.taylorOrder)
    (safe : R.safeIntervalLength = Q.safeIntervalLength) (collar : R.collarWindowConstant = Q.collarWindowConstant)
    {evaluation : ∀ i, PacketEvaluation C ((family.weaken fit order).test i)}
    (bounds : DifferentiatedPacketBounds (family.weaken fit order) evaluation)
    (lifts : ∀ i, (native i).lift = (evaluation i).lift) {t : TransitionRequest m} (ht : t ∈ R.transitions)
    (next : t.band.val + 1 < m)
    (terms : (nativeBounds.transition t ((refines_iff.mp fit).2.transitions t ht)).truncation.terms =
      (bounds.transition t ht).truncation.terms)
    {lead bound : ℝ} (reserve : R.backstep + lead ≤ Q.backstep) {far : RateThreshold m}
    (named : ∀ c ∈ far.comparisons, ∃ d ∈ family.threshold.comparisons, c.1 = d.1)
    {depth : ℕ} (words : ∀ word ∈ Q.derivatives, word.length ≤ depth)
    (read : ∀ i, ∀ z ∈ (family.test i).admittedRegion far t.sign t.band .fringe,
      (family.test i).workingAnchor - Q.backstep + lead ≤ z.re →
      StepAt (C.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩)
        (fun a => C.raw t.sign (PacketLabel.child t.band t.prefixValues a)) (C.logarithm t.sign t.band t.band)
        ((nativeBounds.transition t ((refines_iff.mp fit).2.transitions t ht)).truncation.terms.filter (0 ≤ ·))
        ((native i).lift t.sign t.band) (nextLift (native i) t.sign t.band) ((family.test i).input z) depth
        (bound * Real.exp (-t.budget * (((family.test i).geometry.determination t.sign t.band).scale t.band z).re))) :
    ∃ cut : RateThreshold m,
      (∀ c ∈ cut.comparisons, ∃ d ∈ (family.weaken fit order).threshold.comparisons, c.1 = d.1) ∧
      Cleanup.CleanedTransition (family.weaken fit order) evaluation t (bounds.transition t ht).truncation.terms
        bound cut := by
  let gate : RateThreshold m := ⟨far.comparisons ++ nativeBounds.threshold.comparisons⟩
  have names : ∀ c ∈ gate.comparisons, ∃ d ∈ family.threshold.comparisons, c.1 = d.1 := by
    intro c mem
    rcases List.mem_append.mp mem with left | right
    · exact named c left
    · exact nativeBounds.threshold_expressions c right
  refine cleanedTransition_of_preparedRestriction family nativeBounds fit order safe collar bounds
    lifts ht next terms reserve (far := gate) names ?_
  intro i z ready past word asked
  obtain ⟨rFar, rBounds⟩ := (RateThreshold.ready_append far nativeBounds.threshold).mp ready.2.2
  obtain ⟨parent, children⟩ := transition_paid_domains t _
    ((nativeBounds.transition t ((refines_iff.mp fit).2.transitions t ht)).evaluation i)
    ⟨ready.1, ready.2.1, rBounds⟩
  exact transitionRemainder_le_of_stepAt (native i) t ready.1 parent
    (fun a mem => children a (Finset.mem_filter.mp mem).1)
    (read i z ⟨ready.1, ready.2.1, rFar⟩ past) word (words word asked)

#print axioms transitionRemainder_le_of_stepAt
#print axioms transitionRemainder_le_of_matchedStep
#print axioms liftedEvaluation_jet_eq_of_sameGerm
#print axioms transitionRemainder_le_of_sameGerms
#print axioms transitionRemainder_le_of_matchedFormula
#print axioms cleanedTransition_of_matchedSteps
#print axioms cleanedTransition_of_germMatchedFormulas
#print axioms cleanedTransition_of_matchedFormulas
#print axioms cleanedTransition_of_preparedSteps

end Hilbert16.CleanRoom.PositiveAnalytic
