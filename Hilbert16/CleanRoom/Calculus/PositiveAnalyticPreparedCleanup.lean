import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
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
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReadingCleaned
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyInputs
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyPremises
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWeaken
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.InversePackets.ImplicitTrial.OriginalRawChildTail.Loss
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-! # Cleaned transitions from a longer preparation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial Hilbert16.CleanRoom.JointGrowth
open Hilbert16.AnalyticOperations Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q : PacketRequest m n k b} {ι : Type}

/-- The native cleaned read of a longer preparation gives the cleaned
transition of the reply evaluation at its own cut. Its backstep covers the
lead, and the two evaluations use the same band lifts and retained terms.
Source: `04-calculus.tex:46–77,494–537`. -/
theorem cleanedTransition_of_preparedRestriction (family : ControlledPacketTests F b Q ι)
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
    (read : ∀ i, ∀ z ∈ (family.test i).admittedRegion far t.sign t.band .fringe,
      (family.test i).workingAnchor - Q.backstep + lead ≤ z.re →
      ∀ word ∈ Q.derivatives,
        ‖transitionRemainderJet (native i) t
          ((nativeBounds.transition t ((refines_iff.mp fit).2.transitions t ht)).truncation.terms.filter (0 ≤ ·))
          word z‖ ≤ bound * Real.exp (-t.budget * (((family.test i).geometry.determination t.sign t.band).scale t.band z).re)) :
    ∃ cut : RateThreshold m,
      (∀ c ∈ cut.comparisons, ∃ d ∈ (family.weaken fit order).threshold.comparisons, c.1 = d.1) ∧
      Cleanup.CleanedTransition (family.weaken fit order) evaluation t (bounds.transition t ht).truncation.terms
        bound cut := by
  let weakened := Hilbert16.InversePackets.DifferentiatedPacketBounds.weaken nativeBounds fit order safe collar
  exact cleanedTransition_of_aligned_bounds (family.weaken fit order) weakened bounds lifts ht next terms named
    (cleanedTransition_of_earlierCut family native fit order reserve read)

#print axioms cleanedTransition_of_preparedRestriction

/-- Decay of the deleted children past the lead of the longer preparation
gives the cleaned transition on the restricted reply. The angles and the
finite negative exponents pay the same decay comparison as on the longer
family. Source: `04-calculus.tex:494–537`. -/
theorem cleanedTransition_of_preparedChildDecay (family : ControlledPacketTests F b Q ι)
    {native : ∀ i, PacketEvaluation C (family.test i)} (nativeBounds : DifferentiatedPacketBounds family native)
    (fit : R.Refines Q) (order : R.taylorOrder = Q.taylorOrder)
    (safe : R.safeIntervalLength = Q.safeIntervalLength) (collar : R.collarWindowConstant = Q.collarWindowConstant)
    {evaluation : ∀ i, PacketEvaluation C ((family.weaken fit order).test i)}
    (bounds : DifferentiatedPacketBounds (family.weaken fit order) evaluation)
    (lifts : ∀ i, (native i).lift = (evaluation i).lift) {t : TransitionRequest m} (ht : t ∈ R.transitions)
    (next : t.band.val + 1 < m)
    (terms : (nativeBounds.transition t ((refines_iff.mp fit).2.transitions t ht)).truncation.terms =
      (bounds.transition t ht).truncation.terms)
    {lead c₀ K₀ θ κ : ℝ} (reserve : R.backstep + lead ≤ Q.backstep) {far : RateThreshold m}
    (rate : 0 ≤ c₀) (constant : 0 ≤ K₀)
    (named : ∀ c ∈ far.comparisons, ∃ d ∈ family.threshold.comparisons, c.1 = d.1)
    (decay : ∀ i, ∀ z ∈ (family.test i).admittedRegion far t.sign t.band .fringe,
      (family.test i).workingAnchor - Q.backstep + lead ≤ z.re →
      ∀ a ∈ (bounds.transition t ht).truncation.terms, a < 0 → ∀ word ∈ Q.derivatives,
        ‖((native i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet word z‖ ≤
          K₀ * Real.exp (-c₀ * (family.test i).path.joinCost t.band z.re))
    (budget : ∀ a ∈ (bounds.transition t ht).truncation.terms, a < 0 → t.budget + 1 - a ≤ κ)
    (angles : ∀ i, (family.test i).geometry.epsilon t.band ≤ θ) (rateRoom : 2 * θ * κ ≤ c₀) :
    ∃ (K : ℝ) (cut : RateThreshold m), 0 ≤ K ∧
      (∀ c ∈ cut.comparisons, ∃ d ∈ (family.weaken fit order).threshold.comparisons, c.1 = d.1) ∧
      Cleanup.CleanedTransition (family.weaken fit order) evaluation t (bounds.transition t ht).truncation.terms
        K cut := by
  let restricted := family.weaken fit order
  let weakened := Hilbert16.InversePackets.DifferentiatedPacketBounds.weaken nativeBounds fit order safe collar
  have same : (weakened.transition t ht).truncation.terms = (bounds.transition t ht).truncation.terms := terms
  have shortDecay : Cleanup.ZeroSubtreeChildDecay restricted (fun i => (native i).weaken fit) t
      (weakened.transition t ht).truncation.terms c₀ K₀ far := by
    rw [same]
    intro i z hz a present negative word asked
    have past : (family.test i).workingAnchor - R.backstep ≤ z.re := hz.2.1
    exact decay i z (admittedRegion_weaken fit (fun _ ready => ready) t.sign t.band .fringe hz)
      (by linarith) a present negative word ((refines_iff.mp fit).2.words asked)
  have shortBudget : ∀ a ∈ (weakened.transition t ht).truncation.terms, a < 0 → t.budget + 1 - a ≤ κ := by
    rw [same]
    exact budget
  obtain ⟨K, cut, nonnegative, expressions, cleaned⟩ :=
    Cleanup.cleanedTransition_of_childDecay weakened ht rate constant named shortDecay shortBudget angles rateRoom
  obtain ⟨readCut, uses, aligned⟩ :=
    cleanedTransition_of_aligned_bounds restricted weakened bounds lifts ht next same expressions cleaned
  exact ⟨K, readCut, nonnegative, uses, aligned⟩

#print axioms cleanedTransition_of_preparedChildDecay

/-- A transition with nonnegative terms already gives the cleaned
estimate at its own threshold. Source: `04-calculus.tex:494–499`. -/
theorem cleanedTransition_of_nonnegativeTerms (family : ControlledPacketTests F b R ι)
    {evaluation : ∀ i, PacketEvaluation C (family.test i)}
    (bounds : DifferentiatedPacketBounds family evaluation) {t : TransitionRequest m} (ht : t ∈ R.transitions)
    (nonnegative : ∀ a ∈ (bounds.transition t ht).truncation.terms, 0 ≤ a) :
    Cleanup.CleanedTransition family evaluation t (bounds.transition t ht).truncation.terms
      bounds.constant bounds.threshold := by
  intro i z ready word asked
  rw [Finset.filter_true_of_mem nonnegative]
  exact SourceAlgebra.uniformTransition_remainder_estimate (bounds.transition t ht) i word asked ready.1 ready.2

section Member

variable {s : ℕ} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}
  (H : RegularOperation A B) (O S : PacketRequest m n k b) (e : Fin s) (t : TransitionRequest m)

/-- At an output transition the member demand reads the canonical cleaned
transition. The longer preparation supplies the decay of the deleted
terms. The reply's contour ceiling pays their exponential weights.
Source: `04-calculus.tex:46–77,494–537,540–557`. -/
theorem cleanedTransition_of_memberChildDecay (ht : t ∈ S.transitions) (next : t.band.val + 1 < m)
    (family : ControlledPacketTests F b Q ι) {native : ∀ i, PacketEvaluation (A.core e) (family.test i)}
    (nativeBounds : DifferentiatedPacketBounds family native) :
    let memberR := memberDemand H O S
    let memberStep : TransitionRequest m := ⟨t.sign, t.band, 0, memberBudget A t⟩
    let childTerms := (sourcePrefixTruncation (A.core e).tree t.sign t.band 0 (memberBudget A t)).terms
    ∀ (fit : memberR.Refines Q) (order : memberR.taylorOrder = Q.taylorOrder)
    (_safe : memberR.safeIntervalLength = Q.safeIntervalLength)
    (_collar : memberR.collarWindowConstant = Q.collarWindowConstant)
    {evaluation : ∀ i, PacketEvaluation (A.core e) ((family.weaken fit order).test i)}
    (bounds : DifferentiatedPacketBounds (family.weaken fit order) evaluation)
    (_lifts : ∀ i, (native i).lift = (evaluation i).lift)
    (_nativeCut : ∀ h : memberStep ∈ Q.transitions, (nativeBounds.transition memberStep h).truncation.terms = childTerms)
    (_replyCut : ∀ h : memberStep ∈ memberR.transitions, (bounds.transition memberStep h).truncation.terms = childTerms)
    {rate : Fin m → ℝ} (_ratePositive : 0 < rate t.band)
    (_ceiling : O.maximumJoinEpsilon t.band ≤ analyticBandCeiling (cleanupCeiling A rate) S t.band)
    {lead K₀ : ℝ} (_reserve : memberR.backstep + lead ≤ Q.backstep) {far : RateThreshold m}
    (_constant : 0 ≤ K₀) (_named : ∀ c ∈ far.comparisons, ∃ d ∈ family.threshold.comparisons, c.1 = d.1)
    (_decay : ∀ i, ∀ z ∈ (family.test i).admittedRegion far t.sign t.band .fringe,
      (family.test i).workingAnchor - Q.backstep + lead ≤ z.re →
      ∀ a ∈ childTerms, a < 0 → ∀ word ∈ Q.derivatives,
        ‖((native i).raw t.sign (PacketLabel.child t.band 0 a)).jet word z‖ ≤
          K₀ * Real.exp (-rate t.band * (family.test i).path.joinCost t.band z.re)),
    ∃ (K : ℝ) (cut : RateThreshold m), 0 ≤ K ∧
      (∀ c ∈ cut.comparisons, ∃ d ∈ (family.weaken fit order).threshold.comparisons, c.1 = d.1) ∧
      Cleanup.CleanedTransition (family.weaken fit order) evaluation memberStep childTerms K cut := by
  intro memberR memberStep childTerms fit order safe collar evaluation bounds lifts nativeCut replyCut
    rate ratePositive ceiling lead K₀ reserve far constant named decay
  let ht' : memberStep ∈ memberR.transitions :=
    memberDemand_transitions H O S ht (zero_mem_memberTransitions t)
  have canonical : (bounds.transition memberStep ht').truncation.terms = childTerms := replyCut ht'
  have same : (nativeBounds.transition memberStep ((refines_iff.mp fit).2.transitions _ ht')).truncation.terms =
      (bounds.transition memberStep ht').truncation.terms :=
    (nativeCut _).trans canonical.symm
  have angles (i : ι) :
      (family.test i).geometry.epsilon t.band ≤ O.maximumJoinEpsilon t.band :=
    ((family.test i).join_epsilon_guard t.band).trans ((refines_iff.mp fit).1.angle t.band)
  obtain ⟨K, cut, nonnegative, expressions, cleaned⟩ :=
    cleanedTransition_of_preparedChildDecay family nativeBounds fit order safe collar bounds lifts ht' next same
      (θ := O.maximumJoinEpsilon t.band) (κ := cleanupBudget A t) reserve ratePositive.le constant named
      (fun i z inside past a term => decay i z inside past a (canonical ▸ term))
      (fun a term _ => cleanupBudget_le_bound A t e (by
        change a ∈ childTerms
        rwa [← canonical]))
      angles (cleanupRateRoom_of_bandCeiling A ht ceiling)
  exact ⟨K, cut, nonnegative, expressions, canonical ▸ cleaned⟩

#print axioms cleanedTransition_of_nonnegativeTerms
#print axioms cleanedTransition_of_memberChildDecay

end Member

end Hilbert16.CleanRoom.PositiveAnalytic
