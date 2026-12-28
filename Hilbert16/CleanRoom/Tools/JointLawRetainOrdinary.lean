import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ControlledResponse.Family
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ControlledResponse.FamilyCertificate
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.RestrictedBounds.Differentiated
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.RestrictedBounds.Evaluation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.RestrictedBounds.LabelGrowth
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.RestrictedBounds.Uniform
/-! # The original ordinary tests in a narrowed packet reply -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates.ControlledResponse

open Hilbert16.Blueprint Hilbert16.CleanRoom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
  {O : FlagPacketResponse A seed}

/-- Convert a narrower family and its transported differentiated bounds to
an actual flag response at the original seed. Source: 03-separation.tex:91–112;
04-calculus.tex:46–77,95–127. -/
def NarrowedResponse.toFlagResponse (W : NarrowedResponse O)
    {U : NarrowedUniformBounds W O.bounds.toUniformPacketBounds}
    (D : NarrowedDifferentiatedBounds O.bounds U) : FlagPacketResponse A seed where
  family := W.family
  evaluation := W.restrictedEvaluation
  bounds := D.bounds
  same_inputs := by
    intro i
    obtain ⟨free, logs, back, start, anchor, _⟩ := O.same_inputs i
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [W.path i]; exact free
    · rw [W.path i]; exact logs
    · rw [W.path i]; exact back
    · rw [W.path i]; exact start
    · rw [W.path i]; exact anchor
    · rw [W.ordinary i]
  domain_subset := fun i sign j => (W.domains i sign j).trans (O.domain_subset i sign j)
  side_weight := fun i => (W.sideWeight i).trans (O.side_weight i)
  side_power := fun i => (W.sidePower i).trans (O.side_power i)
  epsilon := fun i j => ⟨(congrFun (W.epsilon i) j).le.trans (O.epsilon i j).1,
    fun h => (congrFun (W.epsilon i) j).trans ((O.epsilon i j).2 h)⟩
  contours := by
    intro i sign j u past original
    have later : ((O.family.test i).geometry.room sign j).start < u := by
      rw [(W.family.test i).geometry.common_start, W.start i] at past
      rw [(O.family.test i).geometry.common_start]
      exact (le_max_left _ _).trans_lt past
    have h := O.contours i sign j u later original
    exact ⟨⟨h.1.1.trans (congrFun (W.good i sign j) u).ge, fun hj => (congrFun (W.good i sign j) u).trans (h.1.2 hj)⟩,
      (congrFun (W.side i sign j) u).trans h.2⟩
  side_defining := fun i sign j z hz => by
    rw [W.sideDefining i]
    exact O.side_defining i sign j z (W.domains i sign j hz)
  cutoff_overlap := fun i c word z hz hseed => O.cutoff_overlap i c word z hz hseed
  seed_coverage := fun i z good =>
    PacketTest.coverAt_mono (W.ownerRegion_subset i) (O.seed_coverage i z good)
  threshold := O.threshold
  threshold_expressions := O.threshold_expressions
  retained_threshold_expressions := by
    intro e he
    obtain ⟨t, ht, eq⟩ := O.retained_threshold_expressions e he
    exact ⟨t, W.threshold.symm ▸ ht, eq⟩
  family_threshold_expressions := fun e he => O.family_threshold_expressions e (W.threshold ▸ he)
  family_ready := fun i u ready => O.family_ready i u (by simpa only [W.threshold, W.path i] using ready)
  family_logarithm := fun i sign j z hz => by
    rw [determination_logarithm (W.path i) (W.determination i) sign j j z]
    exact O.family_logarithm i sign j z (W.domains i sign j hz)
  full_forward_ray := by
    intro i u past ready sign
    apply (W.family.test i).geometry.root_ray C.firstBand C.firstBand_zero sign u
    rw [(W.family.test i).geometry.common_start, W.start i]
    apply max_lt
    · have h := (O.full_forward_ray i u past ready sign).1
      simpa only [(O.family.test i).geometry.common_start, Complex.ofReal_re] using h
    · exact (A.test i).geometry_backstep.le.trans_lt past
  lifts := O.lifts

/-- The narrowed response keeps every join its response keeps: the narrower family has the same angles and good
contours. Source: `03-separation.tex:1211–1218`; `04-calculus.tex:528–537`. -/
theorem NarrowedResponse.toFlagResponse_keepsJoins (W : NarrowedResponse O)
    {U : NarrowedUniformBounds W O.bounds.toUniformPacketBounds}
    (D : NarrowedDifferentiatedBounds O.bounds U) (keeps : O.KeepsJoins) : (W.toFlagResponse D).KeepsJoins := by
  refine ⟨fun i j => (congrFun (W.epsilon i) j).trans (keeps.1 i j), fun i sign j u past original => ?_⟩
  change ((W.family.test i).geometry.room sign j).start < u at past
  have later : ((O.family.test i).geometry.room sign j).start < u := by
    rw [(W.family.test i).geometry.common_start, W.start i] at past
    rw [(O.family.test i).geometry.common_start]
    exact (le_max_left _ _).trans_lt past
  exact (congrFun (W.good i sign j) u).trans (keeps.2 i sign j u later original)

/-- At the original numerical targets the narrowed tests retain both the
old response's starts and its bound threshold. -/
theorem NarrowedResponse.targets (W : NarrowedResponse O)
    {U : NarrowedUniformBounds W O.bounds.toUniformPacketBounds}
    (D : NarrowedDifferentiatedBounds O.bounds U) {far : RateThreshold m}
    (old : ResponseAtTargets O far) : ResponseAtTargets (W.toFlagResponse D) far := by
  intro i z target
  obtain ⟨oldStart, ready⟩ := old i z target
  refine ⟨fun past sign j => ?_, ?_⟩
  · change ((W.family.test i).geometry.room sign j).start < z.re
    rw [(W.family.test i).geometry.common_start, W.start i]
    apply max_lt
    · exact ((O.family.test i).geometry.common_start sign j).symm.le.trans_lt (oldStart past sign j)
    · exact (A.test i).geometry_backstep.le.trans_lt past
  · change D.bounds.threshold.Ready (W.family.test i).path z.re
    rw [W.path i]
    change D.bounds.toUniformPacketBounds.threshold.Ready (O.family.test i).path z.re
    rw [D.uniform, U.threshold]
    exact ready

/-- The narrowed response keeps the original fixed source losses at the
same numerical thresholds. Source: 03-separation.tex:174–204;
04-calculus.tex:110–122,407–429. -/
theorem NarrowedResponse.numerical_losses (W : NarrowedResponse O)
    {U : NarrowedUniformBounds W O.bounds.toUniformPacketBounds}
    (D : NarrowedDifferentiatedBounds O.bounds U) (losses : ResponseSourceLosses O) :
    ResponseSourceLosses (W.toFlagResponse D) := by
  intro ε positive
  obtain ⟨K, H, nonnegative, numeric, loss⟩ := losses ε positive
  refine ⟨K, H, nonnegative, numeric, ?_⟩
  change NumericalSourceLossBounds W.family W.restrictedEvaluation D.bounds.toUniformPacketBounds
    D.bounds.fixedSourceLossData ε K
      ⟨D.bounds.toUniformPacketBounds.threshold.comparisons ++ H.comparisons⟩
  have cut : D.bounds.toUniformPacketBounds.threshold = O.bounds.threshold :=
    (congrArg (fun B => B.threshold) D.uniform).trans U.threshold
  rw [cut]
  exact D.losses ε K _ loss

/-- Keep a chosen response's actual ordinary tests and Taylor bounds, and
preserve every original main and background truncation. Growth is preserved
for every smaller request at its original constant.
Source: 03-separation.tex:91–112,132–147; 04-calculus.tex:46–77,223–241. -/
theorem flagResponse_retains_ordinary (O : FlagPacketResponse A seed) {M : ℕ}
    (taylor : OrdinaryTaylorControl A M) :
    ∃ out : FlagPacketResponse A seed,
      (∀ i, (out.family.test i).ordinary = (A.test i).ordinary) ∧
      (∀ i, (A.test i).workingAnchor ≤ (out.family.test i).workingAnchor) ∧
      Nonempty (OrdinaryTaylorControl out.family M) ∧
      (∀ t ht, (out.bounds.transition t ht).truncation = (O.bounds.transition t ht).truncation) ∧
      (∀ l sign j t ht matchAt, (out.bounds.background_transition l sign j t ht matchAt).truncation =
        (O.bounds.background_transition l sign j t ht matchAt).truncation) ∧
      (∀ L K, PacketLabelGrowth O.family O.evaluation L K → PacketLabelGrowth out.family out.evaluation L K) ∧
      (∀ far, ResponseAtTargets O far → ResponseAtTargets out far) ∧
      (ResponseSourceLosses O → ResponseSourceLosses out) ∧ (O.KeepsJoins → out.KeepsJoins) := by
  obtain ⟨W⟩ := narrowedResponse_exists O
  obtain ⟨U⟩ := W.uniformBounds_exists O.bounds.toUniformPacketBounds
  obtain ⟨D⟩ := W.differentiatedBounds_exists O.bounds U
  exact ⟨W.toFlagResponse D, W.ordinary, W.anchor_later, ⟨W.taylor taylor⟩,
    D.transition_cuts, D.background_cuts, W.labelGrowth, fun _ => W.targets D, W.numerical_losses D,
    W.toFlagResponse_keepsJoins D⟩

#print axioms NarrowedResponse.toFlagResponse
#print axioms NarrowedResponse.targets
#print axioms NarrowedResponse.numerical_losses
#print axioms flagResponse_retains_ordinary

end Hilbert16.InversePackets.DatumEstimates.ControlledResponse
