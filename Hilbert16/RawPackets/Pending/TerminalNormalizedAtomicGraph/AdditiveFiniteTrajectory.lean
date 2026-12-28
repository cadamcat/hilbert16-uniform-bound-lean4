import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.CompactReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveFiniteRoom
/-! # Original additive trajectories at finite clock limits -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- The original working-state bound constructs the full limiting flow
at a finite independent clock corner. Source: 10-terminal.tex:973–1029. -/
theorem additive_finite_corner_trajectory {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) (working : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (limit : Space a) (converges : Tendsto sequence atTop (𝓝 limit)) :
    ∃ z : ℝ → ℝ, z 0 = (C.layout limit).2.2.2.2.2.2.1 - S.stateCenter ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt z (additiveFiniteField C (limit, t, z t)) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, |z t| < S.stateRadius := by
  have hworking := working
  obtain ⟨ρ, r, hρ, hρS, hr, hrS, hb⟩ := hworking
  let R := (r + S.stateRadius) / 2
  have hrR : r < R := by dsimp [R]; linarith only [hrS]
  have hRS : R < S.stateRadius := by dsimp [R]; linarith only [hrS]
  have hl := C.layout.continuous.tendsto limit |>.comp converges
  have hinput := hl.snd_nhds.snd_nhds.snd_nhds.snd_nhds.snd_nhds.snd_nhds.fst_nhds
  have hi : Tendsto (fun n => K.solution (sequence n) 0 - S.stateCenter) atTop
      (𝓝 ((C.layout limit).2.2.2.2.2.2.1 - S.stateCenter)) := by
    have hid (n : ℕ) : K.solution (sequence n) 0 = (C.layout (sequence n)).2.2.2.2.2.2.1 :=
      (K.solution_initial _ (admitted n)).trans (C.input_identity _ (admitted n))
    simpa only [hid, Function.comp_def] using hinput.sub_const S.stateCenter
  have hroom (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (u : ℝ) (hu : u ∈ Icc (-R) R) :
      (limit, t, u) ∈ additiveFiniteDomain C :=
    additive_finite_limit_room C working sequence admitted limit converges t ht u
      ((abs_le.mpr hu).trans_lt hRS)
  obtain ⟨z, hz0, hz⟩ := AdditiveBActionNormalization.compact_scalar_reference
    (additiveFiniteDomain C) (additiveFiniteField C) (additiveFiniteDomain_open C)
    (additiveFiniteField_analytic C) limit sequence converges
    (fun n t => K.solution (sequence n) t - S.stateCenter)
    ((C.layout limit).2.2.2.2.2.2.1 - S.stateCenter) 0 r R hr.le hrR
    (by simpa only [zero_sub, zero_add] using hroom)
    (fun n t ht => additiveFiniteField_original_derivative C _ (admitted n) t ht) hi
    (Eventually.of_forall fun n t ht => by
      simpa only [sub_zero] using (hb _ (admitted n) t ht).2.2.2)
  exact ⟨z, hz0, fun t ht => (hz t ht).1,
    fun t ht => (by simpa only [sub_zero] using (hz t ht).2 : |z t| ≤ r).trans_lt hrS⟩

end Hilbert16.RawPackets
