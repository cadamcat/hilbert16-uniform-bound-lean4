import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Cleanup.CleanedTransitionFormula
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
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNativeCleanup
import Hilbert16.CleanRoom.Calculus.PositiveTargetsAfter
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowServingReads
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
/-! # Cleaned transitions on prepared window trials -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q S : PacketRequest m n k b} {ι κ : Type}

/-- Read the native transition at the served trial for each point of the
original owning fringe. The trial service supplies the earlier physical cut
and places the point above the trial's own good contour, including when
the point lies in the lower part of the original collar.
Source: `04-calculus.tex:42–77,95–109,494–537,839–855`. -/
theorem cleanedTransition_of_markedWindowTrials
    (family : ControlledPacketTests F b R ι) {evaluation : ∀ i, PacketEvaluation C (family.test i)}
    (bounds : DifferentiatedPacketBounds family evaluation) {t : TransitionRequest m}
    (ht : t ∈ R.transitions) (next : t.band.val + 1 < m)
    {context : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ}
    {near : Set (ComplexSpace n)} {order : ℕ} {P : PacketRequest m n k b}
    {reference : ControlledPacketTests F b P κ} {X : WindowFrameTrials context near order reference}
    (serving : WindowFrameServing context mark power Q X) (member : κ → ι)
    {seed : ∀ a, PacketFlagEvaluation C (serving.actual.test a)}
    (O : FlagPacketResponse serving.actual seed) (kept : O.KeepsJoins)
    {cut : CleanupTruncations C S} (asked : t ∈ S.transitions) (zero : t.prefixValues = 0)
    (terms : (cut t asked zero).terms = (bounds.transition t ht).truncation.terms)
    (words : R.derivatives ⊆ S.derivatives) {leadCap : ℝ}
    (cleaned : TargetCleanedTransitionsAfter cut leadCap O)
    (service : RateThreshold m) (serviceCommon : CommonFar family service)
    (cover : ∀ i, ∀ z ∈ (family.test i).admittedRegion service t.sign t.band .fringe,
      ∃ a : κ, member a = i ∧ X.point a = z ∧ X.sign a = t.sign ∧ X.band a = t.band)
    (input : ∀ a, X.input a = (family.test (member a)).input (X.point a))
    (marks : ∀ a, (seed a).lift = mark (family.test (member a)).path.freeLog)
    (germGate : RateThreshold m) (germCommon : CommonFar family germGate)
    (germs : ∀ i sign j z, z ∈ ((family.test i).geometry.room sign j).domain →
      germGate.Ready (family.test i).path z.re →
      SameGerms C sign j ((evaluation i).lift sign j) (mark (family.test i).path.freeLog sign j)
        ((family.test i).input z))
    (lower : ∀ a, (X.point a) ∈ ((family.test (member a)).geometry.room (X.sign a) (X.band a)).fringe →
      ((reference.test a).geometry.room (X.sign a) (X.band a)).good (X.point a).re -
        ((reference.test a).geometry.room (X.sign a) (X.band a)).collarWidth (X.point a).re <
      signedHeight (X.sign a) (X.point a))
    (lead : ∀ a, (serving.actual.test a).geometry.commonStart + leadCap < (X.point a).re)
    (rates : ∀ a e, RateGapExpression e →
      (family.test (member a)).workingAnchor - R.backstep ≤ (X.point a).re →
      e.eval (reference.test a).path (X.point a).re = e.eval (family.test (member a)).path (X.point a).re) :
    ∃ (M : ℝ) (gate : RateThreshold m), 0 ≤ M ∧
      (∀ c ∈ gate.comparisons, ∃ d ∈ family.threshold.comparisons, c.1 = d.1) ∧
      Cleanup.CleanedTransition family evaluation t (bounds.transition t ht).truncation.terms M gate := by
  obtain ⟨M, gate, measured, positive, nonnegative, within, named, started, read⟩ := cleaned
  let leads : AngularLeads n k := {
    lead := measured
    bound := M
    decay := 1
    limitLead := fun _ _ => 0
    freeLead := fun _ _ _ _ => 0
    lead_nonneg := nonnegative
    bound_pos := positive
    decay_pos := one_pos
    limitLead_nonneg := fun _ _ => le_rfl
    freeLead_nonneg := fun _ _ _ _ => le_rfl }
  have exactReply : TargetCleanedTransitionsFrom cut leads O := ⟨gate, named, started, read⟩
  refine ⟨M, ?_⟩
  suffices ready : ∃ H, (∀ c ∈ H.comparisons, ∃ d ∈ family.threshold.comparisons, c.1 = d.1) ∧
      Cleanup.CleanedTransition family evaluation t (bounds.transition t ht).truncation.terms M H by
    obtain ⟨H, Hnamed, bound⟩ := ready
    exact ⟨H, positive.le, Hnamed, bound⟩
  let total : RateThreshold m := ⟨service.comparisons ++ germGate.comparisons⟩
  refine cleanedTransition_of_germMatchedAngularReply family bounds ht next O kept asked zero terms words exactReply
    total (serviceCommon.append germCommon) ?_
  intro far common i z ready
  obtain ⟨atTotal, atFar⟩ := (RateThreshold.ready_append total far).mp ready.2.2
  obtain ⟨atService, atMarks⟩ := (RateThreshold.ready_append service germGate).mp atTotal
  obtain ⟨a, rfl, rfl, sign, band⟩ := cover i z ⟨ready.1, ready.2.1, atService⟩
  have readyRef : far.Ready (reference.test a).path (X.point a).re := by
    intro e mem
    rw [rates a e.1 (common e mem) ready.2.1]
    exact atFar e mem
  have target := serving.target_of_ready common a readyRef
  have own := germs (member a) t.sign t.band (X.point a) ready.1.1 atMarks
  have childDomain := (family.test (member a)).geometry.fringe_overlap t.sign t.band next ready.1
  have child := germs (member a) t.sign ⟨t.band.val + 1, next⟩ (X.point a) childDomain atMarks
  rw [← marks a] at own child
  refine ⟨a, (serving.input_point a).trans (input a), own, child, ?_, ?_, ?_, target.2⟩
  · simpa only [sign, band] using serving.clearPoint a
  · let inFringe (side : Bool) (j : Fin m) : Prop :=
      X.point a ∈ ((family.test (member a)).geometry.room side j).fringe
    have edge := lower a ((congrArg₂ inFringe sign band).mpr ready.1)
    let above (side : Bool) (j : Fin m) : Prop :=
      ((serving.actual.test a).geometry.room side j).good (X.point a).re < signedHeight side (X.point a)
    exact (congrArg₂ above sign band).mp (serving.above a (X.band a) edge)
  · change (serving.actual.test a).workingAnchor - (Q.backstep - measured) < (X.point a).re
    linarith [(serving.actual.test a).geometry_backstep, lead a]

#print axioms cleanedTransition_of_markedWindowTrials

end Hilbert16.CleanRoom.PositiveAnalytic
