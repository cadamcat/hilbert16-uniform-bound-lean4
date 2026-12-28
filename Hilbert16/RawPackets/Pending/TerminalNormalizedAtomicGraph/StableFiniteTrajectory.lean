import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CompactScalarLimit
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableFiniteField
import Hilbert16.TerminalModels.StableKernel
/-! # Limiting stable trajectories at bounded independent clock corners -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

def stableFiniteParameters {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (x : Space a) : ℝ × Space S.ordinaryDimension :=
  ((C.layout x).1, (C.layout x).2.2)

theorem stableFiniteParameters_analytic {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (x : Space a) : AnalyticAt ℝ (stableFiniteParameters C) x :=
  (analyticAt_fst.comp (C.layout.toContinuousLinearMap.analyticAt x)).prod
    (analyticAt_snd.comp (analyticAt_snd.comp (C.layout.toContinuousLinearMap.analyticAt x)))

theorem stableFiniteField_original_derivative {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (x : Space a) (hx : x ∈ K.domain)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (K.solution x)
      (stableFiniteField S (stableFiniteParameters C x, t, K.solution x t)) t := by
  have heq : K.field (x, t, K.solution x t) =
      stableFiniteField S (stableFiniteParameters C x, t, K.solution x t) := by
    simpa only [stableFiniteField, stableFiniteParameters, stableFiniteArgument,
      stableSlowArgument_nested] using
      C.field_identity x t (K.solution x t) (K.solution_room x hx t ht) hx
  exact heq ▸ K.solution_derivative x hx t ht

/-- The original stable working-state margin produces a full-interval
limiting trajectory, even when the original strict domain margins vanish.
No extension is inferred from positive-margin domain completeness.
Source: 10-terminal.tex:973–1029; 11-counting.tex:772–789. -/
theorem stable_finite_corner_trajectory {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (working : (PrimitiveCertificate.stable S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (limit : Space a) (converges : Tendsto sequence atTop (𝓝 limit)) :
    ∃ z : ℝ → ℝ, z 0 = (C.layout limit).2.1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt z (stableFiniteField S (stableFiniteParameters C limit, t, z t)) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, |z t| < S.stateRadius := by
  obtain ⟨r, hr, hrS, hstate⟩ := working
  let R := (r + S.stateRadius) / 2
  have hrR : r < R := by dsimp [R]; linarith
  have hRS : R < S.stateRadius := by dsimp [R]; linarith
  have hR : 0 ≤ R := hr.le.trans hrR.le
  let M := |(C.layout limit).1| + 1
  have hM : 0 ≤ M := (abs_nonneg _).trans (by dsimp [M]; linarith)
  have hlayout := C.layout.continuous.tendsto limit |>.comp converges
  have hclock := (continuous_fst.tendsto (C.layout limit)).comp hlayout
  have hparam := ((continuous_snd.comp continuous_snd).tendsto (C.layout limit)).comp hlayout
  have hinput := ((continuous_fst.comp continuous_snd).tendsto (C.layout limit)).comp hlayout
  have htail : ∀ᶠ n in atTop, |(C.layout (sequence n)).1| < M :=
    hclock.abs.eventually (gt_mem_nhds (by dsimp [M]; linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  let p := fun n => stableFiniteParameters C (sequence (n + N))
  let B := closedBall (0 : ℝ) M ×ˢ closedBall S.parameterCenter C.parameterSlack
  have hp (n : ℕ) : p n ∈ B := by
    constructor
    · rw [mem_closedBall, Real.dist_eq, sub_zero]
      exact (hN (n + N) (by omega)).le
    · rw [mem_closedBall, dist_eq_norm]
      exact ((C.admitted _).mp (admitted (n + N))).2.2.le
  have hp₀ : stableFiniteParameters C limit ∈ B := by
    constructor
    · rw [mem_closedBall, Real.dist_eq, sub_zero]
      dsimp [stableFiniteParameters, M]
      linarith
    · rw [mem_closedBall, dist_eq_norm]
      exact le_of_tendsto (hparam.sub_const S.parameterCenter |>.norm)
        (Eventually.of_forall fun n => ((C.admitted _).mp (admitted n)).2.2.le)
  have hplim : Tendsto p atTop (𝓝 (stableFiniteParameters C limit)) :=
    ((stableFiniteParameters_analytic C limit).continuousAt.tendsto.comp converges).comp
      (tendsto_add_atTop_nat N)
  have hilim : Tendsto (fun n => K.solution (sequence (n + N)) 0) atTop
      (𝓝 (C.layout limit).2.1) := by
    have hi (n : ℕ) : K.solution (sequence (n + N)) 0 =
        (C.layout (sequence (n + N))).2.1 :=
      (K.solution_initial _ (admitted _)).trans (C.input_identity _ (admitted _))
    simpa only [hi, Function.comp_def] using hinput.comp (tendsto_add_atTop_nat N)
  obtain ⟨L, hL⟩ := stableFiniteField_lipschitz S M C.parameterSlack R C.parameterSlack_small hRS
  obtain ⟨z, hz, hd, hb, _⟩ := scalar_compact_trajectory_limit
    (stableFiniteField S) B L (M * R + S.field.bound) r R hr.le hrR
    (add_nonneg (mul_nonneg hM hR) S.field.bound_positive.le) hL
    (fun w hw => stableFiniteField_bound S M C.parameterSlack R hR C.parameterSlack_small hRS w hw)
    p (stableFiniteParameters C limit) hp hp₀ hplim
    (fun n => K.solution (sequence (n + N))) (C.layout limit).2.1 hilim
    (fun n t ht => stableFiniteField_original_derivative C _ (admitted _) t ht)
    (fun n t ht => hstate _ (admitted _) t ht)
  exact ⟨z, hz, hd, fun t ht => (hb t ht).trans_lt hrS⟩

end Hilbert16.RawPackets
