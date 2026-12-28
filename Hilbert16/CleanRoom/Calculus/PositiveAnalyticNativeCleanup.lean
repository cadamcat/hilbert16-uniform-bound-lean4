import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Cleanup.CleanedTransitionFormula
import Hilbert16.Blueprint.FlagCalculus.FiniteTrialAccess
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakeningData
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
import Hilbert16.CleanRoom.Calculus.MarkReads
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCleanedStep
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialBandReads
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
/-! # Cleaned transitions from a selected angular reply -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q S : PacketRequest m n k b} {ι κ : Type}

private theorem castFormula_jet {T : PacketTest F n b Q} {E : PacketEvaluation C T}
    {f g : Blueprint.PacketFormula C} {D : Set ℂ} (h : f = g) (V : FormulaEvaluation E f D)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (h ▸ V : FormulaEvaluation E g D).jet word z = V.jet word z := by
  subst g
  rfl

/-- At a point of the reading fringe, the longer literal test reaches
below the point's signed height by its own collar.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77,795–812`. -/
theorem referenceLowerCollar_of_literalRead {reading : PacketTest F n b R} {reference : PacketTest F n b Q}
    (fit : R.Refines Q) (literal : reading = reference.weaken fit)
    {sign : Bool} {j : Fin m} {z : ℂ} (fringe : z ∈ (reading.geometry.room sign j).fringe) :
    (reference.geometry.room sign j).good z.re - (reference.geometry.room sign j).collarWidth z.re <
      signedHeight sign z := by
  rw [literal] at fringe
  exact (reference.weaken_fringe_subset fit fringe).2.1

/-- Read the native cleaned formula at a trial with the reply input
and matching germs. The earlier trial cut leaves the prescribed
lead, and the trial places the point strictly above its own good contour.
Source: `04-calculus.tex:46–77,95–109,494–537,839–855`. -/
theorem cleanedTransition_of_germMatchedAngularReply
    (family : ControlledPacketTests F b R ι) {evaluation : ∀ i, PacketEvaluation C (family.test i)}
    (bounds : DifferentiatedPacketBounds family evaluation) {t : TransitionRequest m}
    (ht : t ∈ R.transitions) (next : t.band.val + 1 < m)
    {trials : ControlledPacketTests F b Q κ} {seed : ∀ a, PacketFlagEvaluation C (trials.test a)}
    (O : FlagPacketResponse trials seed) (kept : O.KeepsJoins)
    {cut : CleanupTruncations C S} (asked : t ∈ S.transitions) (zero : t.prefixValues = 0)
    (terms : (cut t asked zero).terms = (bounds.transition t ht).truncation.terms)
    (words : R.derivatives ⊆ S.derivatives) {leads : AngularLeads n k}
    (cleaned : TargetCleanedTransitionsFrom cut leads O)
    (service : RateThreshold m) (serviceCommon : CommonFar family service)
    (place : ∀ far, CommonFar trials far →
      ∀ i, ∀ z ∈ (family.test i).admittedRegion ⟨service.comparisons ++ far.comparisons⟩ t.sign t.band .fringe,
        ∃ a : κ, (trials.test a).input z = (family.test i).input z ∧
          SameGerms C t.sign t.band ((evaluation i).lift t.sign t.band) ((seed a).lift t.sign t.band)
            ((family.test i).input z) ∧
          SameGerms C t.sign ⟨t.band.val + 1, next⟩ ((evaluation i).lift t.sign ⟨t.band.val + 1, next⟩)
            ((seed a).lift t.sign ⟨t.band.val + 1, next⟩) ((family.test i).input z) ∧
          ClearPoint (trials.test a) t.sign t.band z ∧
          ((trials.test a).geometry.room t.sign t.band).good z.re < signedHeight t.sign z ∧
          (trials.test a).workingAnchor - (Q.backstep - leads.lead) < z.re ∧
          RateReady trials.threshold (trials.test a).path z.re ∧ far.Ready (trials.test a).path z.re) :
    ∃ gate : RateThreshold m,
      (∀ c ∈ gate.comparisons, ∃ d ∈ family.threshold.comparisons, c.1 = d.1) ∧
      Cleanup.CleanedTransition family evaluation t (bounds.transition t ht).truncation.terms leads.bound gate := by
  obtain ⟨far, common, started, read⟩ := cleaned
  have named := serviceCommon.append (show CommonFar family far from common)
  refine cleanedTransition_of_germMatchedFormulas (Q := Q) family bounds ht next named.expressions ?_
  intro i z ready
  obtain ⟨a, input, own, child, clear, high, lead, startReady, farReady⟩ := place far common i z ready
  have target : ForwardTargetFrom trials (Q.backstep - leads.lead) far a z :=
    ⟨lead.le, startReady, farReady⟩
  have fringe := (clear.narrow O ((started a z target).1 lead) kept).2 high
  let D : Set ℂ := {w ∈ ((O.family.test a).geometry.room t.sign t.band).fringe |
    ForwardTargetFrom trials (Q.backstep - leads.lead) far a w}
  have here : z ∈ D := ⟨fringe, target⟩
  have sameInput : (O.family.test a).input z = (family.test i).input z :=
    ((O.same_inputs a).input_eq z).symm.trans input
  have sameLift : (O.evaluation a).lift = (seed a).lift := funext fun sign => funext fun j => O.lifts a sign j
  rw [← sameLift] at own child
  obtain ⟨V, estimate⟩ := read t asked zero a
  have formula : cleanedTransitionFormula C t (cut t asked zero).terms =
      Blueprint.PacketFormula.transition t.sign t.band t.prefixValues
        ((bounds.transition t ht).truncation.terms.filter (0 ≤ ·)).toList := by
    simp only [cleanedTransitionFormula, zero, terms]
  refine ⟨O.family.test a, O.evaluation a, D, sameInput, own, child, fun _ h => h.1, here, formula ▸ V, ?_⟩
  intro word mem
  rw [castFormula_jet formula V word z]
  exact estimate word (words mem) z here

/-- Read the native cleaned formula at a trial whose input and band marks
are those of the reply. The earlier trial cut must leave the prescribed
lead, and the trial places the point strictly above its own good contour.
Source: `04-calculus.tex:46–77,95–109,494–537,839–855`. -/
theorem cleanedTransition_of_matchedAngularReply
    (family : ControlledPacketTests F b R ι) {evaluation : ∀ i, PacketEvaluation C (family.test i)}
    (bounds : DifferentiatedPacketBounds family evaluation) {t : TransitionRequest m}
    (ht : t ∈ R.transitions) (next : t.band.val + 1 < m)
    {trials : ControlledPacketTests F b Q κ} {seed : ∀ a, PacketFlagEvaluation C (trials.test a)}
    (O : FlagPacketResponse trials seed) (kept : O.KeepsJoins)
    {cut : CleanupTruncations C S} (asked : t ∈ S.transitions) (zero : t.prefixValues = 0)
    (terms : (cut t asked zero).terms = (bounds.transition t ht).truncation.terms)
    (words : R.derivatives ⊆ S.derivatives) {leads : AngularLeads n k}
    (cleaned : TargetCleanedTransitionsFrom cut leads O)
    (service : RateThreshold m) (serviceCommon : CommonFar family service)
    (place : ∀ far, CommonFar trials far →
      ∀ i, ∀ z ∈ (family.test i).admittedRegion ⟨service.comparisons ++ far.comparisons⟩ t.sign t.band .fringe,
        ∃ a : κ, (trials.test a).input z = (family.test i).input z ∧
          (seed a).lift = (evaluation i).lift ∧ ClearPoint (trials.test a) t.sign t.band z ∧
          ((trials.test a).geometry.room t.sign t.band).good z.re < signedHeight t.sign z ∧
          (trials.test a).workingAnchor - (Q.backstep - leads.lead) < z.re ∧
          RateReady trials.threshold (trials.test a).path z.re ∧ far.Ready (trials.test a).path z.re) :
    ∃ gate : RateThreshold m,
      (∀ c ∈ gate.comparisons, ∃ d ∈ family.threshold.comparisons, c.1 = d.1) ∧
      Cleanup.CleanedTransition family evaluation t (bounds.transition t ht).truncation.terms leads.bound gate := by
  refine cleanedTransition_of_germMatchedAngularReply family bounds ht next O kept asked zero terms words cleaned
    service serviceCommon ?_
  intro far common i z admitted
  obtain ⟨a, input, lifts, clear, high, lead, startReady, farReady⟩ := place far common i z admitted
  have germs (j : Fin m) : SameGerms C t.sign j ((evaluation i).lift t.sign j)
      ((seed a).lift t.sign j) ((family.test i).input z) := by
    rw [lifts]
    exact ⟨fun _ _ => .refl _ _ _, fun _ _ _ => .refl _ _ _, fun _ => .refl _ _ _, fun _ => .refl _ _ _⟩
  exact ⟨a, input, germs t.band, germs ⟨t.band.val + 1, next⟩, clear, high, lead, startReady, farReady⟩

/-- Read the native transition at the served trial for each point of the
original owning fringe. The trial service supplies the earlier physical cut
and places the point above the trial's own good contour, including when
the point lies in the lower part of the original collar.
Source: `04-calculus.tex:42–77,95–109,494–537,839–855`. -/
theorem cleanedTransition_of_servedAngularTrials
    (family : ControlledPacketTests F b R ι) {evaluation : ∀ i, PacketEvaluation C (family.test i)}
    (bounds : DifferentiatedPacketBounds family evaluation) {t : TransitionRequest m}
    (ht : t ∈ R.transitions) (next : t.band.val + 1 < m)
    {context : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ}
    {near : Set (ComplexSpace n)} {order : ℕ} {P : PacketRequest m n k b}
    {reference : ControlledPacketTests F b P κ} {X : FrameTrials context near order reference}
    (serving : FrameServing context mark power Q X) (member : κ → ι)
    {seed : ∀ a, PacketFlagEvaluation C (serving.actual.test a)}
    (O : FlagPacketResponse serving.actual seed) (kept : O.KeepsJoins)
    {cut : CleanupTruncations C S} (asked : t ∈ S.transitions) (zero : t.prefixValues = 0)
    (terms : (cut t asked zero).terms = (bounds.transition t ht).truncation.terms)
    (words : R.derivatives ⊆ S.derivatives) {leads : AngularLeads n k}
    (cleaned : TargetCleanedTransitionsFrom cut leads O)
    (service : RateThreshold m) (serviceCommon : CommonFar family service)
    (cover : ∀ i, ∀ z ∈ (family.test i).admittedRegion service t.sign t.band .fringe,
      ∃ a : κ, member a = i ∧ X.point a = z ∧ X.sign a = t.sign ∧ X.band a = t.band)
    (input : ∀ a, X.input a = (family.test (member a)).input (X.point a))
    (lifts : ∀ a, (seed a).lift = (evaluation (member a)).lift)
    (lower : ∀ a, (X.point a) ∈ ((family.test (member a)).geometry.room (X.sign a) (X.band a)).fringe →
      ((reference.test a).geometry.room (X.sign a) (X.band a)).good (X.point a).re -
        ((reference.test a).geometry.room (X.sign a) (X.band a)).collarWidth (X.point a).re <
      signedHeight (X.sign a) (X.point a))
    (lead : ∀ a, (serving.actual.test a).geometry.commonStart + leads.lead < (X.point a).re)
    (rates : ∀ a e, RateGapExpression e →
      (family.test (member a)).workingAnchor - R.backstep ≤ (X.point a).re →
      e.eval (reference.test a).path (X.point a).re = e.eval (family.test (member a)).path (X.point a).re) :
    ∃ gate : RateThreshold m,
      (∀ c ∈ gate.comparisons, ∃ d ∈ family.threshold.comparisons, c.1 = d.1) ∧
      Cleanup.CleanedTransition family evaluation t (bounds.transition t ht).truncation.terms leads.bound gate := by
  refine cleanedTransition_of_matchedAngularReply family bounds ht next O kept asked zero terms words cleaned
    service serviceCommon ?_
  intro far common i z ready
  obtain ⟨atService, atFar⟩ := (RateThreshold.ready_append service far).mp ready.2.2
  obtain ⟨a, rfl, rfl, sign, band⟩ := cover i z ⟨ready.1, ready.2.1, atService⟩
  have readyRef : far.Ready (reference.test a).path (X.point a).re := by
    intro e mem
    rw [rates a e.1 (common e mem) ready.2.1]
    exact atFar e mem
  have target := serving.target_of_ready common a readyRef
  refine ⟨a, (serving.input_point a).trans (input a), lifts a, ?_, ?_, ?_, target.2⟩
  · simpa only [sign, band] using serving.clearPoint a
  · let inFringe (side : Bool) (j : Fin m) : Prop :=
      X.point a ∈ ((family.test (member a)).geometry.room side j).fringe
    have edge := lower a ((congrArg₂ inFringe sign band).mpr ready.1)
    let above (side : Bool) (j : Fin m) : Prop :=
      ((serving.actual.test a).geometry.room side j).good (X.point a).re < signedHeight side (X.point a)
    exact (congrArg₂ above sign band).mp (serving.above a (X.band a) edge)
  · linarith [(serving.actual.test a).geometry_backstep, lead a]

#print axioms referenceLowerCollar_of_literalRead
#print axioms cleanedTransition_of_germMatchedAngularReply
#print axioms cleanedTransition_of_matchedAngularReply
#print axioms cleanedTransition_of_servedAngularTrials

end Hilbert16.CleanRoom.PositiveAnalytic
