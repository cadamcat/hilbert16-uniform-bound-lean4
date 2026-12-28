import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Basic.ENNReal.Basic
import Mathlib.Topology.ContinuousMap.Compact
/-!
# Analytic superposition on compact path spaces

A real analytic map induces an analytic map on continuous paths near a constant path, by applying
its convergent multilinear series pointwise.
-/
-- Contains passages from `OAI/Geometry/SplitTangent/TensorVanishing.lean` (openai/math, Apache-2.0), changed.
noncomputable section

open Set
open scoped Topology

namespace Hilbert16.Flows.AnalyticPathMap

universe uK uE uF

variable {K : Type uK} [TopologicalSpace K] [CompactSpace K]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Apply a continuous multilinear map pointwise to continuous paths. -/
def pointwiseMultilinear {n : ℕ}
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F) :
    MultilinearMap ℝ (fun _ : Fin n => C(K, E)) C(K, F) where
  toFun v := ⟨fun s => p (fun i => v i s), p.cont.comp (continuous_pi fun i => (v i).continuous)⟩
  map_update_add' v i a b := by
    ext s
    have he (w : C(K, E)) :
        (fun j => Function.update v i w j s) = Function.update (fun j => v j s) i (w s) := by
      funext j
      by_cases h : j = i <;> simp [h]
    simpa only [ContinuousMap.coe_mk, ContinuousMap.add_apply, he] using
      p.map_update_add (fun j => v j s) i (a s) (b s)
  map_update_smul' v i a b := by
    ext s
    have he (w : C(K, E)) :
        (fun j => Function.update v i w j s) = Function.update (fun j => v j s) i (w s) := by
      funext j
      by_cases h : j = i <;> simp [h]
    simpa only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, he] using
      p.map_update_smul (fun j => v j s) i a (b s)

private lemma pointwiseMultilinear_bound {n : ℕ}
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F)
    (v : Fin n → C(K, E)) :
    ‖pointwiseMultilinear (K := K) p v‖ ≤ ‖p‖ * ∏ i, ‖v i‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro s
  change ‖p (fun i => v i s)‖ ≤ _
  exact p.le_opNorm _ |>.trans (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => (v i).norm_coe_le_norm s))
    (norm_nonneg p))

/-- The bounded pointwise extension of a multilinear map to continuous paths. -/
def pointwiseCoefficient {n : ℕ}
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => C(K, E)) C(K, F) :=
  (pointwiseMultilinear (K := K) p).mkContinuous ‖p‖ (pointwiseMultilinear_bound p)

@[simp] theorem pointwiseCoefficient_apply {n : ℕ}
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F)
    (v : Fin n → C(K, E)) (s : K) :
    pointwiseCoefficient (K := K) p v s = p (fun i => v i s) := rfl

private lemma pointwiseCoefficient_norm {n : ℕ}
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F) :
    ‖pointwiseCoefficient (K := K) p‖ ≤ ‖p‖ :=
  (pointwiseMultilinear (K := K) p).mkContinuous_norm_le (norm_nonneg p)
    (pointwiseMultilinear_bound p)

/-- Lift a formal multilinear series to a series on continuous paths. -/
def pointwiseSeries (p : FormalMultilinearSeries ℝ E F) :
    FormalMultilinearSeries ℝ C(K, E) C(K, F) :=
  fun n => pointwiseCoefficient (K := K) (p n)

private lemma pointwiseSeries_radius (p : FormalMultilinearSeries ℝ E F) :
    p.radius ≤ (pointwiseSeries (K := K) p).radius := by
  apply iSup_le
  intro r
  apply iSup_le
  intro C
  apply iSup_le
  intro h
  apply FormalMultilinearSeries.le_radius_of_bound _ C
  intro n
  exact (mul_le_mul_of_nonneg_right
    (pointwiseCoefficient_norm (K := K) (p n)) (by positivity)).trans (h n)

private lemma pointwiseSeries_sum [CompleteSpace F]
    {p : FormalMultilinearSeries ℝ E F} {v : C(K, E)}
    (hv : v ∈ Metric.eball 0 p.radius) (s : K) :
    (pointwiseSeries (K := K) p).sum v s = p.sum (v s) := by
  have hv' : v ∈ Metric.eball 0 (pointwiseSeries (K := K) p).radius :=
    Metric.eball_subset_eball (pointwiseSeries_radius (K := K) p) hv
  have h := ((pointwiseSeries (K := K) p).hasSum hv').mapL
    (ContinuousMap.evalCLM ℝ s)
  simpa only [ContinuousMap.evalCLM_apply, pointwiseSeries, pointwiseCoefficient_apply,
    FormalMultilinearSeries.sum] using h.tsum_eq.symm

variable [CompleteSpace F]

/-- A real analytic map acts analytically on continuous paths near a constant path. -/
theorem exists_analytic_path_map {f : E → F} {x₀ : E} (hf : AnalyticAt ℝ f x₀) :
    ∃ N : C(K, E) → C(K, F), AnalyticAt ℝ N 0 ∧
      ∀ᶠ v in 𝓝 (0 : C(K, E)), ∀ s, N v s = f (x₀ + v s) := by
  obtain ⟨p, r, hp⟩ := hf
  let N : C(K, E) → C(K, F) := (pointwiseSeries (K := K) p).sum
  have hr : 0 < (pointwiseSeries (K := K) p).radius :=
    hp.r_pos.trans_le (hp.r_le.trans (pointwiseSeries_radius (K := K) p))
  refine ⟨N, (pointwiseSeries (K := K) p).hasFPowerSeriesOnBall hr |>.analyticAt, ?_⟩
  filter_upwards [Metric.eball_mem_nhds (0 : C(K, E)) hp.r_pos] with v hv
  intro (s : K)
  have hvs : v s ∈ Metric.eball (0 : E) r := by
    simp only [Metric.mem_eball, edist_zero_right] at hv ⊢
    have hn : ‖v s‖₊ ≤ ‖v‖₊ := v.norm_coe_le_norm s
    have hn' : (‖v s‖₊ : ENNReal) ≤ (‖v‖₊ : ENNReal) := ENNReal.coe_le_coe.mpr hn
    exact lt_of_le_of_lt hn' hv
  exact (pointwiseSeries_sum (K := K) (p := p)
    (Metric.eball_subset_eball hp.r_le hv) s).trans (hp.sum hvs).symm

end Hilbert16.Flows.AnalyticPathMap
