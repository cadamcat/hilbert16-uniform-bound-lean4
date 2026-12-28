import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ApproximateCompactScalarLimit
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerGrowingCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerGrowingInput
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleOriginal
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleUnforcedError
/-! # The unforced base trajectory as a limit of original middle trajectories -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

/-- Uniformly vanishing middle forcing and the original working-state
margin construct the full unforced base trajectory. An existing base flow
at the limiting input state is not assumed.
Source: 07-regular.tex:68–81; 10-terminal.tex:973–1029. -/
theorem layer_growing_middle_base_trajectory {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (r : ℝ) (hr : 0 < r) (hrS : r < S.base.stateBound)
    (state : ∀ x ∈ K.domain, ∀ t ∈ Icc (0 : ℝ) 1,
      |K.solution x t - S.base.stateCenter| ≤ r)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (η : Space S.ordinaryDimension)
    (η_limit : Tendsto (fun n => (C.layout (sequence n)).2.2.2.2) atTop (𝓝 η))
    (v : ℝ) (input_limit : Tendsto (fun n => K.solution (sequence n)
      (layerGrowingCut (C.layout (sequence n)).1 / (C.layout (sequence n)).1) - S.base.stateCenter)
      atTop (𝓝 v)) :
    ∃ b : ℝ → ℝ, b 0 = v ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt b
        (S.base.field.realValue (Fin.append (Fin.append (fun _ : Fin 1 => s)
          (fun _ : Fin 1 => b s + S.base.stateCenter)) η)) s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, |b s| ≤ r) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, Tendsto
        (fun n => layerMiddleOriginalTrajectory C (layerGrowingCut (C.layout (sequence n)).1) (sequence n) s)
        atTop (𝓝 (b s)) := by
  let R := (r + S.base.stateBound) / 2
  have hrR : r < R := by dsimp [R]; linarith
  have hRS : R < S.base.stateBound := by dsimp [R]; linarith
  obtain ⟨hU, hδ, hright, hsmall, hsafe⟩ :=
    layerGrowingCut_limits (fun n => (C.layout (sequence n)).1) large
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsafe
  let x := fun n => sequence (n + N)
  let A := fun n => layerGrowingCut (C.layout (x n)).1
  let p : ℕ → LayerBaseParameters S := fun n => ((C.layout (x n)).2.2.2.2, A n / (C.layout (x n)).1)
  let z := fun n => layerMiddleOriginalTrajectory C (A n) (x n)
  have hs (n : ℕ) : 0 ≤ A n ∧ 2 * A n ≤ (C.layout (x n)).1 := hN (n + N) (by omega)
  have hp (n : ℕ) : p n ∈ layerBaseParameterBox S C.parameterSlack := by
    refine ⟨?_, layerMiddleShift_mem (hs n).1
      (show 0 < (C.layout (x n)).1 from C.threshold_positive.trans ((C.admitted _).mp (admitted _)).1) (hs n).2⟩
    simpa only [p, x, mem_closedBall, dist_eq_norm] using! ((C.admitted _).mp (admitted (n + N))).2.2.2.2.le
  have hpl : Tendsto p atTop (𝓝 (η, (0 : ℝ))) := by
    simpa only [p, x, A, Function.comp_def] using
      (η_limit.prodMk_nhds hδ).comp (tendsto_add_atTop_nat N)
  have hp₀ : (η, (0 : ℝ)) ∈ layerBaseParameterBox S C.parameterSlack :=
    ((isCompact_closedBall _ _).prod isCompact_Icc).isClosed.mem_of_tendsto hpl (Eventually.of_forall hp)
  obtain ⟨L, M, hM, hL, hb⟩ := layerBaseField_bounds S C.parameterSlack R C.parameterSlack_small hRS
  obtain ⟨D, hD, herror⟩ := layer_middle_unforced_error C r hr hrS
  let dz := fun n s => layerMiddleField S (layerMiddleOriginalParameters C (A n) (x n), s, z n s)
  let ε := fun n => D * ((C.layout (x n)).1 * Real.exp (-A n))
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, x, A, mul_zero, Function.comp_def] using
      ((tendsto_const_nhds (x := D)).mul hsmall).comp (tendsto_add_atTop_nat N)
  have hstate (n : ℕ) (s : ℝ) (ht : s ∈ Icc (0 : ℝ) 1) : |z n s| ≤ r :=
    state (x n) (admitted (n + N)) _ (layerMiddleTime_original_mem C (A n) (hs n).1
      (x n) (admitted (n + N)) (hs n).2 s ht)
  have hi : Tendsto (fun n => z n 0) atTop (𝓝 v) := by
    simpa only [z, layerMiddleOriginalTrajectory, layerMiddleTime, mul_zero, add_zero, A, x, Function.comp_def]
      using input_limit.comp (tendsto_add_atTop_nat N)
  obtain ⟨b, hb₀, hbd, hbs, hbc⟩ := scalar_compact_approximate_trajectory_limit
    (layerBaseField S) (layerBaseParameterBox S C.parameterSlack) L M r R hr.le hrR hM hL hb
    p (η, 0) hp hp₀ hpl z v hi dz ε hε
    (fun n s ht => layerMiddle_original_derivative C (A n) (hs n).1
      (x n) (admitted (n + N)) (hs n).2 s ht)
    (fun n s ht => herror (x n) (admitted (n + N)) (A n) (hs n).1 (hs n).2 s ht (z n s) (hstate n s ht))
    hstate
  refine ⟨b, hb₀, ?_, hbs, ?_⟩
  · intro s ht
    simpa only [layerBaseField_formula, layerMiddleTime, mul_zero, zero_mul, sub_zero, one_mul, zero_add]
      using hbd s ht
  · intro s ht
    exact (tendsto_add_atTop_iff_nat N).mp (hbc s ht)

end Hilbert16.RawPackets
