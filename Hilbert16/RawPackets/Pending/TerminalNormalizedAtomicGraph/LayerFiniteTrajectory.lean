import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CompactScalarLimit
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerFiniteField
/-! # Limiting original trajectories at finite layer-clock corners -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint
open scoped Topology

theorem layerFiniteField_original_derivative {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (x : Space a) (hx : x ∈ K.domain)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s => K.solution x s - S.base.stateCenter)
      (layerFiniteField S (C.layout x, t, K.solution x t - S.base.stateCenter)) t := by
  have heq : K.field (x, t, K.solution x t) =
      layerFiniteField S (C.layout x, t, K.solution x t - S.base.stateCenter) := by
    simpa only [layerFiniteField, layerFiniteBaseArgument, layerFiniteArgument, sub_add_cancel]
      using C.field_identity x t (K.solution x t) (K.solution_room x hx t ht) hx
  exact heq ▸ (K.solution_derivative x hx t ht).sub_const S.base.stateCenter

/-- The original layer working room supplies the limiting trajectory for
each finite independent clock corner. The centered state stays strictly
inside the original larger analytic state tube.
Source: 10-terminal.tex:973–1029; 11-counting.tex:772–789. -/
theorem layer_finite_corner_trajectory {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (working : (PrimitiveCertificate.layer S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (limit : Space a) (converges : Tendsto sequence atTop (𝓝 limit)) :
    ∃ z : ℝ → ℝ, z 0 = (C.layout limit).2.2.2.1 - S.base.stateCenter ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt z (layerFiniteField S (C.layout limit, t, z t)) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, |z t| < S.base.stateBound := by
  obtain ⟨ρ, r, hρ, hρS, hr, hrS, hworking⟩ := working
  let R := (r + S.base.stateBound) / 2
  have hrR : r < R := by dsimp [R]; linarith
  have hRS : R < S.base.stateBound := by dsimp [R]; linarith
  let M := |(C.layout limit).1| + 1
  have hlayout := C.layout.continuous.tendsto limit |>.comp converges
  have hclock := (continuous_fst.tendsto (C.layout limit)).comp hlayout
  have htail : ∀ᶠ n in atTop, |(C.layout (sequence n)).1| < M :=
    hclock.abs.eventually (gt_mem_nhds (by dsimp [M]; linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  let p := fun n => C.layout (sequence (n + N))
  let B := layerFiniteParameterBox S M C.amplitude C.inputRadius C.parameterSlack
  have hp (n : ℕ) : p n ∈ B := by
    have hn := (C.admitted _).mp (admitted (n + N))
    refine ⟨⟨C.threshold_positive.le.trans hn.1.le,
      (le_abs_self _).trans (hN (n + N) (by omega)).le⟩, ?_, ?_, ?_, ?_⟩
    · simpa [p, mem_closedBall, dist_zero_right] using hn.2.1.le
    · simpa [p, mem_closedBall, dist_zero_right] using hn.2.2.1.le
    · simpa [p, mem_closedBall, Real.dist_eq] using hn.2.2.2.1.le
    · simpa [p, mem_closedBall, dist_eq_norm] using hn.2.2.2.2.le
  have hplim : Tendsto p atTop (𝓝 (C.layout limit)) :=
    hlayout.comp (tendsto_add_atTop_nat N)
  have hp₀ : C.layout limit ∈ B :=
    (layerFiniteParameterBox_compact S M C.amplitude C.inputRadius C.parameterSlack).isClosed.mem_of_tendsto
      hplim (Eventually.of_forall hp)
  have hinput := ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).tendsto
    (C.layout limit)).comp hlayout
  have hilim : Tendsto (fun n => K.solution (sequence (n + N)) 0 - S.base.stateCenter)
      atTop (𝓝 ((C.layout limit).2.2.2.1 - S.base.stateCenter)) := by
    have hi (n : ℕ) : K.solution (sequence (n + N)) 0 =
        (C.layout (sequence (n + N))).2.2.2.1 :=
      (K.solution_initial _ (admitted _)).trans (C.input_identity _ (admitted _))
    simpa only [hi, Function.comp_def] using
      (hinput.sub_const S.base.stateCenter).comp (tendsto_add_atTop_nat N)
  obtain ⟨L, bound, hbound, hL, hb⟩ := layerFiniteField_bounds S M C.amplitude
    C.inputRadius C.parameterSlack R C.amplitude_small C.parameterSlack_small hRS
  obtain ⟨z, hz, hd, hs, _⟩ := Hilbert16.RawPackets.scalar_compact_trajectory_limit
    (layerFiniteField S) B L bound r R hr.le hrR hbound hL hb p (C.layout limit) hp hp₀ hplim
    (fun n t => K.solution (sequence (n + N)) t - S.base.stateCenter)
    ((C.layout limit).2.2.2.1 - S.base.stateCenter) hilim
    (fun n t ht => layerFiniteField_original_derivative C _ (admitted _) t ht)
    (fun n t ht => (hworking _ (admitted _) t ht).2.2)
  exact ⟨z, hz, hd, fun t ht => (hs t ht).trans_lt hrS⟩

end Hilbert16.RawPackets
