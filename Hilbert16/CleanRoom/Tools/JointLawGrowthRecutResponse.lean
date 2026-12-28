import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.Tools.JointLawAppendRecut
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
import Hilbert16.OrdinaryPacketPackages.Restriction.Bounds
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OrdinaryPacketPackages.Restriction.Evaluation
import Hilbert16.OrdinaryPacketPackages.Restriction.UniformBounds
/-! # Joint responses on a smaller product room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages

open private restrict_numericalSourceLoss from Hilbert16.CleanRoom.Tools.JointLawAppendRecut
open private recut_cross_at from Hilbert16.CleanRoom.Tools.JointLawGrowthRecut

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b}
  {ι : Type} {A : ControlledPacketTests F b W ι}

private def productResponse (D : ProductRoom C)
    {seed : ∀ i, PacketFlagEvaluation D.core (A.test i)}
    (O : FlagPacketResponse A (fun i => D.ofFlagEval (seed i))) :
    FlagPacketResponse A seed where
  family := O.family
  evaluation i := D.toEval (O.evaluation i)
  bounds := D.toDifferentiatedBounds O.bounds
  same_inputs := O.same_inputs
  domain_subset := O.domain_subset
  side_weight := O.side_weight
  side_power := O.side_power
  epsilon := O.epsilon
  contours := O.contours
  side_defining := O.side_defining
  cutoff_overlap := O.cutoff_overlap
  threshold := O.threshold
  threshold_expressions := O.threshold_expressions
  seed_coverage := O.seed_coverage
  retained_threshold_expressions := O.retained_threshold_expressions
  family_threshold_expressions := O.family_threshold_expressions
  family_ready := O.family_ready
  family_logarithm := O.family_logarithm
  full_forward_ray := O.full_forward_ray
  lifts := O.lifts

private theorem product_bounds_heq (D : ProductRoom C)
    {T T' : ControlledPacketTests F b W ι}
    {E : ∀ i, PacketEvaluation C (T.test i)} {E' : ∀ i, PacketEvaluation C (T'.test i)}
    {B : DifferentiatedPacketBounds T E} {B' : DifferentiatedPacketBounds T' E'}
    (family : T = T') (evaluation : HEq E E') (bounds : HEq B B') :
    HEq (fun i => D.toEval (E i)) (fun i => D.toEval (E' i)) ∧
      HEq (D.toDifferentiatedBounds B) (D.toDifferentiatedBounds B') := by
  subst T'
  obtain rfl := eq_of_heq evaluation
  obtain rfl := eq_of_heq bounds
  exact ⟨HEq.rfl, HEq.rfl⟩

/-- On the same tests, all targets and losses of a joint response survive real room restriction. -/
theorem product_jointResponse {Y : Fin s → FrameAtom C} (D : ProductRoom C)
    (room : ∀ e, ProductRoom (Y e).core) (free : ∀ e, (room e).free = D.free)
    {seed : ∀ e i, PacketFlagEvaluation (room e).core (A.test i)} {far : RateThreshold m}
    {L : PacketRequest m n k b} (h : R.Refines L)
    {G : Fin s → PacketRequest m n k b → ℝ}
    (old : JointResponse A Y (fun e i => (room e).ofFlagEval (seed e i)) far L G) :
    JointResponse A (fun e => productAtom (Y e) D (room e) (free e)) seed far R G := by
  obtain ⟨T, base, J, O, member, ready, cross, growth⟩ := old
  let J' := product_frame J D room free
  let O' := fun e => productResponse (room e) (O e)
  refine ⟨T, fun e i => (room e).toEval (base e i), J', O', ?_, ready, ?_, ?_⟩
  · intro e
    obtain ⟨family, evaluation, bounds, targets, losses⟩ := member e
    obtain ⟨ev, bd⟩ := product_bounds_heq (room e) (B := (O e).bounds) (B' := J.bounds e)
      family evaluation bounds
    refine ⟨family, ev, bd, targets, ?_⟩
    intro η positive
    obtain ⟨c, H, hc, hfar, hloss⟩ := losses η positive
    exact ⟨c, H, hc, hfar, restrict_numericalSourceLoss (room e) (O e).bounds hloss⟩
  · intro η positive
    obtain ⟨c, H, hc, hfar, hloss⟩ := cross η positive
    refine ⟨c, H, hc, hfar, fun e e' src => ?_⟩
    exact recut_cross_at (room e) (room e') (J.bounds e) (J.bounds e') src
      (hloss e e' ((room e').ofIndex src))
  · intro e req refined
    exact (room e).toLabelGrowth (growth e req (refined.trans (PacketRequest.frameOverlay_mono_left W h)))

#print axioms product_jointResponse

end Hilbert16.CleanRoom.JointGrowth
