import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Taylor
import Hilbert16.OrdinaryPacketPackages.Affine.Bounds
import Hilbert16.OrdinaryPacketPackages.Affine.Coefficients
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Data
import Hilbert16.OrdinaryPacketPackages.Affine.DatumSource
import Hilbert16.OrdinaryPacketPackages.Affine.DifferentiatedData
import Hilbert16.OrdinaryPacketPackages.Affine.Evaluation
import Hilbert16.OrdinaryPacketPackages.Affine.Growth
import Hilbert16.OrdinaryPacketPackages.Affine.Push
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Responses
import Hilbert16.OrdinaryPacketPackages.Affine.Tests
import Hilbert16.OrdinaryPacketPackages.Pending.AffineSourceLoss
/-! # Forward estimates for the datum of an affine ordinary change -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OrdinaryPacketPackages Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b c : Space n}
  (L : Space n ≃L[ℝ] Space n) {C : PacketCore Tag F n b}
  {W : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F c (pullRequest b c L W) ι}
  {seed : ∀ i, PacketFlagEvaluation (affineCore b c L C) (A.test i)}
  (O : FlagPacketResponse (pushControlled b c L A) (fun i => pushFlagEvaluation b c L (seed i)))

/-- The extra logarithm floor used by the affine expansions is a rate inequality. -/
theorem commonFar_withLogFloor {b' : Space n} {R : PacketRequest m n k b'}
    {T : ControlledPacketTests F b' R ι} {H : RateThreshold m} (h : CommonFar T H) (K : ℝ) :
    CommonFar T (withLogFloor H K) := by
  intro e he
  rcases List.mem_append.mp he with left | right
  · exact h e left
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp right
    exact Or.inl ⟨j, rfl⟩

/-- At every old ready target the only additional inequalities are the logarithm floor. -/
theorem pull_responseAtTargets {H : RateThreshold m} (h : ResponseAtTargets O H) :
    ResponseAtTargets (pullResponse b c L O) (withLogFloor H (logFloor O.family)) := by
  intro i z hz
  have actual := h i z ⟨hz.1, hz.2.1, (withLogFloor_ready hz.2.2).1⟩
  refine ⟨actual.1, ?_⟩
  intro e he
  rcases List.mem_append.mp he with original | floor
  · exact actual.2 e original
  · have same := O.same_inputs i
    exact (RateThreshold.ready_congr same.2.1 same.2.2.2.2.1 hz.2.2) e
      (List.mem_append_right _ floor)

private theorem numericalSourceLoss_mono {R : PacketRequest m n k b}
    {T : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (T.test i)}
    {B : UniformPacketBounds T E} {D : FixedSourceLossData T E B} {ε K : ℝ}
    {H H' : RateThreshold m} (h : NumericalSourceLossBounds T E B D ε K H)
    (fields : ∀ e ∈ H.comparisons, e ∈ H'.comparisons) : NumericalSourceLossBounds T E B D ε K H' := by
  have ready (i u) (h : H'.Ready (T.test i).path u) : H.Ready (T.test i).path u :=
    fun e he => h e (fields e he)
  exact
    { cost_large := fun src z hz hr => h.cost_large src z hz (ready _ _ hr)
      cutoff_raw_loss := fun src hn sign α word hw z hz hr dem dom =>
        h.cutoff_raw_loss src hn sign α word hw z hz (ready _ _ hr) dem dom
      cutoff_background_raw_loss := fun src hn sign j α l hl word hw z hz hr dem dom =>
        h.cutoff_background_raw_loss src hn sign j α l hl word hw z hz (ready _ _ hr) dem dom
      cutoff_background_loss := fun src hn l word hw z hz hr =>
        h.cutoff_background_loss src hn l word hw z hz (ready _ _ hr)
      cutoff_rule_loss := fun src q j hq hd hl cos hc hs word hw z hz hr =>
        h.cutoff_rule_loss src q j hq hd hl cos hc hs word hw z hz (ready _ _ hr)
      cutoff_normalization_loss := fun src hn r hr band word hw z hz hready =>
        h.cutoff_normalization_loss src hn r hr band word hw z hz (ready _ _ hready)
      cutoff_scale_loss := fun src hn sign j l hjl z hz hready dom =>
        h.cutoff_scale_loss src hn sign j l hjl z hz (ready _ _ hready) dom
      join_normalization_loss := fun src j hj r hr band word hw z hz hready hn =>
        h.join_normalization_loss src j hj r hr band word hw z hz (ready _ _ hready) hn
      later_join_normalization_loss := fun src j hj r hr band word hw z hz hready hn =>
        h.later_join_normalization_loss src j hj r hr band word hw z hz (ready _ _ hready) hn
      join_factor_loss := fun src j hj z hz hready => h.join_factor_loss src j hj z hz (ready _ _ hready) }

open private Hilbert16.OrdinaryPacketPackages.pull_numerical_bounds
  from Hilbert16.OrdinaryPacketPackages.Pending.AffineSourceLoss

/-- The numerical source loss on the actual affine response preserves the old rate/gap tail. -/
theorem pull_responseSourceLosses (h : ResponseSourceLosses O) :
    ResponseSourceLosses (pullResponse b c L O) := by
  intro ε hε
  obtain ⟨K, H, Kpos, far, loss⟩ := h ε hε
  let δ := Real.log (coeffBound L (pullRequest b c L W).derivatives)
  have delta : 0 ≤ δ := Real.log_nonneg (one_le_coeffBound L _)
  refine ⟨K + δ, H, add_nonneg Kpos delta, far, ?_⟩
  have pulled := Hilbert16.OrdinaryPacketPackages.pull_numerical_bounds b c L O.bounds hε Kpos
    (rfl : K + δ = K + δ) loss
  apply numericalSourceLoss_mono pulled
  intro e he
  rcases List.mem_append.mp he with old | extra
  · exact List.mem_append_left _ (List.mem_append_left _ old)
  · exact List.mem_append_right _ extra

/-- The affine datum's own plans, admitted families and selected responses retain full forward
readiness. Source: `04-calculus.tex:46–77,95–109,185–241`. -/
theorem fullForwardDatum_affine (P : AffineDatumSource Tag F n b) (h : FullForwardData P.data) :
    FullForwardData (pullDatum b c L P) := by
  refine ⟨fun R => h.1 (pushRequest b c L R), ?_⟩
  intro R ι A covers rooms seed caps taylor
  let Q := pushRequest b c L R
  let B := pushControlled b c L A
  let seeds := fun i => pushFlagEvaluation b c L (seed i)
  let O := P.data.planned_response Q ι B covers rooms seeds
  obtain ⟨T⟩ := taylor
  have taylorOld := affinePushTaylorControl L A P.core.firstBand P.core.firstBand_zero _ T
  obtain ⟨H, far, targets, losses⟩ := h.2 Q ι B covers rooms seeds caps ⟨taylorOld⟩
  exact ⟨withLogFloor H (logFloor O.family), commonFar_withLogFloor far _,
    pull_responseAtTargets L O targets, pull_responseSourceLosses L O losses⟩

theorem fullForwardData_affine (P : RealPacketField Tag F n b) (h : FullForwardData P.data) :
    FullForwardData (pullData b c L P) := fullForwardDatum_affine L (AffineDatumSource.ofReal P) h

#print axioms fullForwardData_affine

end Hilbert16.CleanRoom
