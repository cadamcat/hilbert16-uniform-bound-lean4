import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.ComplexPathJet
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawLowerProfileTaylor
import Hilbert16.CleanRoom.Tools.JointLawOperationProducers
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPolynomialNumericalAnchors
import Hilbert16.CleanRoom.Tools.JointLawProfiledAnchorTaylor
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
/-! # The profiled native anchors at a weaker finite request -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b}
  {targets : PacketTargets C W} {targets' : PacketTargets C R} {names : List (RateExpression m)}

/-- Read the native anchors on a weaker finite request through the same
subsequence, points and determinations. The family retains its numerical
comparison inventory even if the native plan chose a higher Taylor order.
Source: 03-separation.tex:91–112,1335–1392; 04-calculus.tex:46–77,717–785. -/
def nativeAnchorsOnWeakerRequest (I : IndependentAnchorTests targets names)
    (fit : R.Refines W)
    (point : targets'.point = targets.point) (band : targets'.firstBand = targets.firstBand)
    (lifts : targets'.lift = targets.lift) : IndependentAnchorTests targets' names where
  subsequence := I.subsequence
  strictMono := I.strictMono
  family := fullRoomWeakenFamily I.family fit I.family.commonBound le_rfl
  evaluation := fun q => (I.evaluation q).weaken fit
  comparisons := I.comparisons
  coverage := I.coverage_weaken fit
  anchor_input := fun q => by rw [point]; exact I.anchor_input q
  anchor_room := fun q sign => by
    rw [band]
    exact (I.family.test q).mem_weaken_domain fit (I.anchor_room q sign)
      (by change (I.family.test q).workingAnchor - R.backstep < ((I.family.test q).workingAnchor : ℂ).re
          rw [Complex.ofReal_re]; linarith [R.backstep_positive])
  anchor_lift := fun q sign => by
    change (I.evaluation q).lift sign targets'.firstBand = targets'.lift (I.subsequence q)
    rw [band, lifts]
    exact I.anchor_lift q sign
  anchors_far := I.anchors_far
  threshold_clockFree := I.threshold_clockFree

/-- The selected native scalar profile pays the lower finite order on the
same retained test, and the original angular and affine controls remain
available under the later backstep start.
Source: 03-separation.tex:91–112,1335–1392; 04-calculus.tex:46–77,717–785. -/
theorem nativeAnchorsOnWeakerRequest_profile (I : IndependentAnchorTests targets names)
    (fit : R.Refines W) (point : targets'.point = targets.point)
    (band : targets'.firstBand = targets.firstBand) (lifts : targets'.lift = targets.lift)
    (profile : OrdinaryAnchorProfileData I) (geometry : UniformAnchorGeometry I)
    (forward : I.family.UniformForwardThresholds)
    {rate : ℝ} (rates : ∀ q j u, (I.family.test q).geometry.commonStart < u →
      (I.family.test q).path.referenceLog j u ≤ rate * (I.family.test q).path.rate j u)
    {d : ℕ} (M : Fin d → Fin n → ℝ)
    (ordinary : ∀ q z, OrdinaryConstraint b M ((I.family.test q).ordinary.value z)) :
    let J := nativeAnchorsOnWeakerRequest I fit point band lifts
    Nonempty (OrdinaryAnchorProfileData J) ∧ Nonempty (UniformAnchorGeometry J) ∧
      J.family.UniformForwardThresholds ∧
      (∀ q j u, (J.family.test q).geometry.commonStart < u →
        (J.family.test q).path.referenceLog j u ≤ rate * (J.family.test q).path.rate j u) ∧
      ∀ q z, OrdinaryConstraint b M ((J.family.test q).ordinary.value z) := by
  intro J
  have jet : R.jetOrder ≤ W.jetOrder := fit.2.2.2.2.2.2.2.2.1
  have taylor : R.taylorOrder ≤ W.taylorOrder := fit.2.2.2.2.2.2.2.2.2.1
  have back : R.backstep ≤ W.backstep := fit.2.2.2.2.2.2.2.2.2.2.1
  have past (q : ℕ) : (I.family.test q).workingAnchor - W.backstep ≤
      (J.family.test q).workingAnchor - R.backstep :=
    sub_le_sub_left back _
  have sub (q : ℕ) (sign : Bool) (j : Fin m) :
      ((J.family.test q).geometry.room sign j).domain ⊆ ((I.family.test q).geometry.room sign j).domain :=
    fun _ hz => (I.family.test q).weaken_domain_subset fit hz
  have near (q : ℕ) (sign : Bool) (j : Fin m) (z : ℂ)
      (inside : z ∈ ((I.family.test q).geometry.room sign j).domain) :
      (z.re : ℂ) ∈ (profile.scalar q).domain := by
    apply (profile.scalar q).forward_domain
    · simpa using (profile.start q).trans_lt ((I.family.test q).cut_lt_re_of_mem_room inside)
    · simpa using (profile.scalar q).halfWidth_positive
  let lower := ordinaryTaylorProfile_lower profile.control (max_le_max jet taylor) (I.family.commonBound ^ 2)
    (controlledFamily_height_square I.family I.family.commonBound le_rfl) near
  refine ⟨⟨{
    scalar := fun q => (profile.scalar q).weaken jet
    domain := fun q sign j => (sub q sign j).trans (profile.domain q sign j)
    start := fun q => (profile.start q).trans (past q)
    anchor := profile.anchor
    range := fun q sign j z hz => profile.range q sign j z (sub q sign j hz)
    values := fun q z i => by
      change (I.family.test q).ordinary.value z i = _
      rw [point]
      exact profile.values q z i
    control := {
      constant := lower.constant
      constant_positive := lower.constant_positive
      smallJets := lower.smallJets
      real_jet_bound := fun q j a ha u hu hf => lower.real_jet_bound q j a ha u hu ((past q).trans hf)
      positive_jet_small := fun L q j a pos ha u hu hf close =>
        lower.positive_jet_small L q j a pos ha u hu ((past q).trans hf) close
      comparison := fun q sign j l u v hu hf =>
        lower.comparison q sign j l u v (sub q sign j hu) ((past q).trans hf) }
    scalar_taylor := fun M => (profile.scalar_taylor M).restrict id
      (fun _ => rfl) (fun _ => rfl) sub le_rfl
    scalar_deriv := ?_
    scalar_complex_jets := ?_ }⟩, ?_, ?_, ?_, ordinary⟩
  · obtain ⟨K, bound⟩ := profile.scalar_deriv
    exact ⟨K, fun q sign j z hz hf => bound q sign j z (sub q sign j hz) ((past q).trans hf)⟩
  · obtain ⟨K, positive, bound⟩ := profile.scalar_complex_jets
    exact ⟨K, positive, fun a ha q sign j z hz hf =>
      bound a (ha.trans (Nat.add_le_add_right jet 1)) q sign j z (sub q sign j hz) ((past q).trans hf)⟩
  · exact ⟨{
      start := geometry.start
      path_bound := fun q => (geometry.path_bound q).trans (max_le_max (past q) le_rfl)
      polylogPower := geometry.polylogPower
      polylog_bound := geometry.polylog_bound
      bufferPower := geometry.bufferPower
      buffer_bound := geometry.buffer_bound
      sideWeight := geometry.sideWeight
      side_weight_bound := geometry.side_weight_bound
      epsilon := geometry.epsilon
      epsilon_positive := geometry.epsilon_positive
      epsilon_fixed := geometry.epsilon_fixed }⟩
  · intro H names B small
    exact forward H names B (small.trans (add_le_add back le_rfl))
  · intro q j u after
    exact rates q j u (((I.family.test q).commonStart_le_weakenCut fit).trans_lt after)

#print axioms nativeAnchorsOnWeakerRequest_profile
#print axioms nativeAnchorsOnWeakerRequest
end Hilbert16.CleanRoom.JointGrowth
