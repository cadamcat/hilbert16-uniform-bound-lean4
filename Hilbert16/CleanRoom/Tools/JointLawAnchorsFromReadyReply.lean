import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Tools.JointLawAnchorReplies
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPolynomialNumericalAnchors
/-! # Profiled anchor states from a ready finite reply -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {source : PacketTargets C R} {target : PacketTargets K R}
  {names outputNames : List (RateExpression m)}

set_option maxHeartbeats 1300000 in
/-- The selected numerical reply gives exact profiled anchor states on
one tail. Original paths, rooms, determinations, rate comparison and
affine ordinary values are read on these same states.
Source: 03-separation.tex:91–112,142–147,1335–1392; 04-calculus.tex:46–77,95–127,717–785. -/
theorem profiledAnchorsFromReadyReply_with_family
    (I : IndependentAnchorTests source names) (point : target.point = source.point)
    (profile : OrdinaryAnchorProfileData I) (geometry : UniformAnchorGeometry I)
    (forward : I.family.UniformForwardThresholds)
    (rates : ∀ e ∈ outputNames, RateGapExpression e)
    {flags : ∀ i, PacketFlagEvaluation K (I.family.test i)} (O : FlagPacketResponse I.family flags)
    (seedLifts : ∀ i sign, (flags i).lift sign target.firstBand = target.lift (I.subsequence i))
    (marks : ∀ i, (flags i).lift = (I.evaluation i).lift)
    (keeps : O.KeepsJoins)
    {far : RateThreshold m} (numeric : CommonFar I.family far) (ready : ResponseAtTargets O far)
    {rate : ℝ} (rateBound : ∀ q j u, (I.family.test q).geometry.commonStart < u →
      (I.family.test q).path.referenceLog j u ≤ rate * (I.family.test q).path.rate j u)
    {d : ℕ} (M : Fin d → Fin n → ℝ)
    (ordinary : ∀ q z, OrdinaryConstraint b M ((I.family.test q).ordinary.value z))
    (g : PacketRequest m n k b → ℝ)
    (growth : ∀ L, L.Refines R → PacketLabelGrowth O.family O.evaluation L (g L)) :
    ∃ (N : ℕ) (J : IndependentAnchorTests target outputNames)
      (B : DifferentiatedPacketBounds J.family J.evaluation),
      J.subsequence = (fun q => I.subsequence (q + N)) ∧
      (∀ q, SamePacketPath (I.family.test (q + N)) (J.family.test q) ∧
        (J.family.test q).workingAnchor = (I.family.test (q + N)).workingAnchor) ∧
      (∀ q sign band, ((J.family.test q).geometry.room sign band).domain ⊆
        ((I.family.test (q + N)).geometry.room sign band).domain) ∧
      PolynomialAnchorDeterminations I J N ∧
      Nonempty (OrdinaryAnchorProfileData J) ∧
      (∀ q z, OrdinaryConstraint b M ((J.family.test q).ordinary.value z)) ∧
      Nonempty (UniformAnchorGeometry J) ∧ J.family.UniformForwardThresholds ∧
      (∀ q j u, (J.family.test q).geometry.commonStart < u →
        (J.family.test q).path.referenceLog j u ≤ rate * (J.family.test q).path.rate j u) ∧
      J.family = O.family.reindex (fun q => q + N) ∧
      ∀ L, L.Refines R → PacketLabelGrowth J.family J.evaluation L (g L) ∧
        ∀ q, PacketLabelGrowth (polynomialAnchorState J B q).family (polynomialAnchorState J B q).evaluation L (g L) := by
  obtain ⟨N, J, subsequence, sameFamily, time, ⟨B⟩, uniform, profiles, geometries, grows, kept⟩ :=
    independentAnchors_of_numerical_reply_with_profile I point rates O keeps seedLifts numeric ready forward
  have samePaths (q : ℕ) : SamePacketPath (I.family.test (q + N)) (J.family.test q) := by
    have path : SamePacketPath (I.family.test (q + N)) (O.family.test (q + N)) := O.same_inputs (q + N)
    simpa only [sameFamily, ControlledPacketTests.reindex] using path
  have domains (q : ℕ) (sign : Bool) (band : Fin m) :
      ((J.family.test q).geometry.room sign band).domain ⊆
        ((I.family.test (q + N)).geometry.room sign band).domain := by
    rw [sameFamily]
    exact O.domain_subset (q + N) sign band
  refine ⟨N, J, B, subsequence, fun q => ⟨samePaths q, time q⟩, domains, ?_,
    profiles profile, ?_, geometries geometry, uniform, ?_, sameFamily, ?_⟩
  · refine ⟨fun q => (kept q).trans (marks (q + N)), ?_, ?_⟩
    · intro q j
      have read := congrArg (fun A => (A.test q).geometry.epsilon j) sameFamily
      exact read.trans (keeps.1 (q + N) j)
    · intro q sign j u later earlier
      have newStart : ((O.family.test (q + N)).geometry.room sign j).start < u := by
        rw [(O.family.test (q + N)).geometry.common_start]
        exact (congrArg (fun A => (A.test q).geometry.commonStart) sameFamily) ▸ later
      have oldStart : ((I.family.test (q + N)).geometry.room sign j).start < u :=
        ((I.family.test (q + N)).geometry.common_start sign j).trans_lt earlier
      have read := congrArg (fun A => ((A.test q).geometry.room sign j).good u) sameFamily
      exact read.trans (keeps.2 (q + N) sign j u newStart oldStart)
  · intro q z
    rw [← (samePaths q).2.2.2.2.2]
    exact ordinary (q + N) z
  · intro q j u past
    have starts : (J.family.test q).geometry.commonStart = (I.family.test (q + N)).geometry.commonStart := by
      rw [(J.family.test q).geometry_backstep, (I.family.test (q + N)).geometry_backstep, time q]
    unfold FreePath.rate
    rw [← (samePaths q).2.1]
    exact rateBound (q + N) j u (starts ▸ past)
  · intro L support
    have family := grows L _ (growth L support)
    exact ⟨family, fun q => polynomialAnchorState_growth J B q L _ family⟩

/-- Read the profiled estimates and determinations on the selected anchor tail. -/
theorem profiledAnchorsFromReadyReply
    (I : IndependentAnchorTests source names) (point : target.point = source.point)
    (profile : OrdinaryAnchorProfileData I) (geometry : UniformAnchorGeometry I)
    (forward : I.family.UniformForwardThresholds)
    (rates : ∀ e ∈ outputNames, RateGapExpression e)
    {flags : ∀ i, PacketFlagEvaluation K (I.family.test i)} (O : FlagPacketResponse I.family flags)
    (seedLifts : ∀ i sign, (flags i).lift sign target.firstBand = target.lift (I.subsequence i))
    (marks : ∀ i, (flags i).lift = (I.evaluation i).lift)
    (keeps : O.KeepsJoins)
    {far : RateThreshold m} (numeric : CommonFar I.family far) (ready : ResponseAtTargets O far)
    {rate : ℝ} (rateBound : ∀ q j u, (I.family.test q).geometry.commonStart < u →
      (I.family.test q).path.referenceLog j u ≤ rate * (I.family.test q).path.rate j u)
    {d : ℕ} (M : Fin d → Fin n → ℝ)
    (ordinary : ∀ q z, OrdinaryConstraint b M ((I.family.test q).ordinary.value z))
    (g : PacketRequest m n k b → ℝ)
    (growth : ∀ L, L.Refines R → PacketLabelGrowth O.family O.evaluation L (g L)) :
    ∃ (N : ℕ) (J : IndependentAnchorTests target outputNames)
      (B : DifferentiatedPacketBounds J.family J.evaluation),
      J.subsequence = (fun q => I.subsequence (q + N)) ∧
      (∀ q, SamePacketPath (I.family.test (q + N)) (J.family.test q) ∧
        (J.family.test q).workingAnchor = (I.family.test (q + N)).workingAnchor) ∧
      (∀ q sign band, ((J.family.test q).geometry.room sign band).domain ⊆
        ((I.family.test (q + N)).geometry.room sign band).domain) ∧
      PolynomialAnchorDeterminations I J N ∧
      Nonempty (OrdinaryAnchorProfileData J) ∧
      (∀ q z, OrdinaryConstraint b M ((J.family.test q).ordinary.value z)) ∧
      Nonempty (UniformAnchorGeometry J) ∧ J.family.UniformForwardThresholds ∧
      (∀ q j u, (J.family.test q).geometry.commonStart < u →
        (J.family.test q).path.referenceLog j u ≤ rate * (J.family.test q).path.rate j u) ∧
      ∀ L, L.Refines R → PacketLabelGrowth J.family J.evaluation L (g L) ∧
        ∀ q, PacketLabelGrowth (polynomialAnchorState J B q).family (polynomialAnchorState J B q).evaluation L (g L) := by
  obtain ⟨N, J, B, subsequence, paths, domains, determinations, profiles, values, geometries, forwardJ,
    rateJ, _, grows⟩ :=
    profiledAnchorsFromReadyReply_with_family I point profile geometry forward rates O seedLifts marks
      keeps numeric ready rateBound M ordinary g growth
  exact ⟨N, J, B, subsequence, paths, domains, determinations, profiles, values, geometries, forwardJ, rateJ, grows⟩

#print axioms profiledAnchorsFromReadyReply_with_family
#print axioms profiledAnchorsFromReadyReply

end Hilbert16.CleanRoom.JointGrowth
