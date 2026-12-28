import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFiniteExtension
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveFiniteExtension
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerFiniteExtension
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteExtension
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableFiniteExtension
/-! # Original independent primitive transfers at finite limits -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Every original admitted primitive has an actual old-independent
analytic transfer extension at a finite argument limit. The retained working
room constructs the limiting ODE trajectory for its actual model.
Source: 10-terminal.tex:973–1029; 11-counting.tex:772–789. -/
theorem primitive_finite_corner_extension {a : ℕ} (P : AdmittedPrimitive a)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ P.kernel.domain)
    (limit : Space a) (converges : Tendsto sequence atTop (𝓝 limit)) :
    ∃ (U : Set (Space a)) (f : Space a → ℝ), IsOpen U ∧ limit ∈ U ∧
      AnalyticOnNhd ℝ f U ∧ EqOn f P.kernel.transfer (U ∩ P.kernel.domain) := by
  cases hm : P.model with
  | stable S C =>
      have hw : (PrimitiveCertificate.stable S C).WorkingRoom := by
        have h := P.working_room
        rwa [hm] at h
      exact stable_finite_corner_extension C hw sequence admitted limit converges
  | layer S C =>
      have hw : (PrimitiveCertificate.layer S C).WorkingRoom := by
        have h := P.working_room
        rwa [hm] at h
      exact layer_finite_corner_extension C hw sequence admitted limit converges
  | mixed S C =>
      have hw : (PrimitiveCertificate.mixed S C).WorkingRoom := by
        have h := P.working_room
        rwa [hm] at h
      exact mixed_finite_corner_extension C hw sequence admitted limit converges
  | additiveB S C =>
      have hw : (PrimitiveCertificate.additiveB S C).WorkingRoom := by
        have h := P.working_room
        rwa [hm] at h
      exact additive_finite_corner_extension C hw sequence admitted limit converges
  | additiveA S C =>
      have hw : (PrimitiveCertificate.additiveA S C).WorkingRoom := by
        have h := P.working_room
        rwa [hm] at h
      exact additiveA_finite_corner_extension C hw sequence admitted limit converges

end Hilbert16.RawPackets
