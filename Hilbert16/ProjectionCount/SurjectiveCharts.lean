import Hilbert16.Blueprint.Systems
import Hilbert16.ProjectionCount.ChartCriticalValues
import Hilbert16.ProjectionCount.LevelDerivative
import Hilbert16.ProjectionCount.RetainedProjection
import Hilbert16.ProjectionCount.SurjectiveLevelChart
/-!
# Euclidean charts for regular equation levels

Surjective equation derivatives give charts with a fixed Euclidean base of
the complementary dimension. A countable family covers the regular level.
-/

noncomputable section

namespace Hilbert16.ProjectionCount

open Hilbert16.Blueprint Set MeasureTheory
open scoped ContDiff Topology

/-- The kernel of a surjective rectangular map has the complementary dimension. -/
theorem finrank_kernel_of_surjective {r m : ℕ}
    (A : Space (r + m) →L[ℝ] Space m) (hA : Function.Surjective A) :
    Module.finrank ℝ A.ker = r := by
  have h := A.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hA, finrank_top] at h
  simp only [Space, Module.finrank_fin_fun] at h
  change m + Module.finrank ℝ A.ker = r + m at h
  omega

/-- A smooth zero-level chart with a linear inverse projection and regular
augmented derivative throughout the source. -/
structure SurjectiveLevelChart {r m : ℕ} (F : Space (r + m) → Space m)
    (U : Set (Space (r + m))) where
  projection : Space (r + m) →L[ℝ] Space r
  source : Set (Space (r + m))
  base : Set (Space r)
  parametrize : Space r → Space (r + m)
  source_open : IsOpen source
  source_subset : source ⊆ U
  base_open : IsOpen base
  smooth : ContDiffOn ℝ ∞ parametrize base
  map_base : ∀ q ∈ base,
    parametrize q ∈ source ∧ projection (parametrize q) = q ∧ F (parametrize q) = 0
  cover_source : ∀ z ∈ source, F z = 0 →
    projection z ∈ base ∧ parametrize (projection z) = z
  regular : ∀ z ∈ source,
    Function.Bijective (fderiv ℝ (fun w => (projection w, F w)) z)

/-- Every regular zero belongs to a Euclidean zero-level chart. -/
theorem exists_surjectiveLevelChart {r m : ℕ} {U : Set (Space (r + m))}
    (hU : IsOpen U) (F : Space (r + m) → Space m)
    (hF : ContDiffOn ℝ ∞ F U) (x : Space (r + m)) (hx : x ∈ U)
    (hzero : F x = 0) (hreg : Function.Surjective (fderiv ℝ F x)) :
    ∃ C : SurjectiveLevelChart F U, x ∈ C.source := by
  obtain ⟨R, W, V, ψ, hW, hxW, hWU, hV, _, hψ, _, hmap, hcover, hregular⟩ :=
    exists_surjective_zero_level_chart hU F hF x hx hzero hreg
  let e : Space r ≃L[ℝ] (fderiv ℝ F x).ker :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_kernel_of_surjective _ hreg]
      simp [Space])
  let Q : Space (r + m) →L[ℝ] Space r := e.symm.toContinuousLinearMap.comp R
  let T := e.symm.prodCongr (ContinuousLinearEquiv.refl ℝ (Space m))
  refine ⟨{
    projection := Q
    source := W
    base := e ⁻¹' V
    parametrize := ψ ∘ e
    source_open := hW
    source_subset := hWU
    base_open := hV.preimage e.continuous
    smooth := hψ.comp e.contDiff.contDiffOn (fun _ hq => hq)
    map_base := ?_
    cover_source := ?_
    regular := ?_ }, hxW⟩
  · intro q hq
    obtain ⟨hsource, hproj, hzero⟩ := hmap (e q) hq
    refine ⟨hsource, ?_, hzero⟩
    change e.symm (R (ψ (e q))) = q
    rw [hproj, e.symm_apply_apply]
  · intro z hz hzF
    obtain ⟨hbase, hparam⟩ := hcover z hz hzF
    constructor
    · change e (e.symm (R z)) ∈ V
      simpa only [e.apply_symm_apply] using hbase
    · change ψ (e (e.symm (R z))) = z
      simpa only [e.apply_symm_apply] using hparam
  · intro z hz
    have hFAt : DifferentiableAt ℝ F z :=
      (hF.contDiffAt (hU.mem_nhds (hWU hz))).differentiableAt (by simp)
    exact (derivative_postcomp_equiv_bijective_iff T (fun w => (R w, F w)) z
      (R.differentiableAt.prodMk hFAt)).mpr (hregular z hz)

/-- A regular rectangular zero locus has a countable cover by Euclidean charts. -/
theorem exists_countable_surjective_level_charts {r m : ℕ}
    {U : Set (Space (r + m))} (hU : IsOpen U)
    (F : Space (r + m) → Space m) (hF : ContDiffOn ℝ ∞ F U)
    (hreg : ∀ z ∈ U, F z = 0 → Function.Surjective (fderiv ℝ F z)) :
    ∃ (ι : Type) (_ : Countable ι) (C : ι → SurjectiveLevelChart F U),
      ∀ z ∈ U, F z = 0 → ∃ i, z ∈ (C i).source := by
  classical
  let Z : Set (Space (r + m)) := {z | z ∈ U ∧ F z = 0}
  have hcharts : ∀ z : Z, ∃ C : SurjectiveLevelChart F U,
      (z : Space (r + m)) ∈ C.source := by
    intro z
    exact exists_surjectiveLevelChart hU F hF z z.2.1 z.2.2
      (hreg z z.2.1 z.2.2)
  choose C hC using hcharts
  have hcover : Z ⊆ ⋃ z : Z, (C z).source := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hC ⟨z, hz⟩⟩
  obtain ⟨c, hcount, hsubcover⟩ :=
    (HereditarilyLindelofSpace.isLindelof Z).elim_countable_subcover
      (fun z : Z => (C z).source) (fun z => (C z).source_open) hcover
  refine ⟨c, hcount.to_subtype, (fun i => C i.1), ?_⟩
  intro z hz hzF
  have hzZ : z ∈ Z := ⟨hz, hzF⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hsubcover hzZ)
  obtain ⟨hic, hzi⟩ := Set.mem_iUnion.mp hi
  exact ⟨⟨i, hic⟩, hzi⟩

/-- The combined Jacobian detects critical points in any regular level chart. -/
theorem SurjectiveLevelChart.combined_derivative_bijective_iff {r m : ℕ}
    {U : Set (Space (r + m))} {F : Space (r + m) → Space m}
    (C : SurjectiveLevelChart F U) (P : Space (r + m) → Space r)
    (q : Space r) (hq : q ∈ C.base)
    (hF : DifferentiableAt ℝ F (C.parametrize q))
    (hP : DifferentiableAt ℝ P (C.parametrize q)) :
    Function.Bijective (fderiv ℝ (fun z => (F z, P z)) (C.parametrize q)) ↔
      Function.Bijective (fderiv ℝ (P ∘ C.parametrize) q) := by
  let z := C.parametrize q
  let R := C.projection
  let A := fderiv ℝ F z
  let B := fderiv ℝ P z
  let D := fderiv ℝ C.parametrize q
  have hψ : DifferentiableAt ℝ C.parametrize q :=
    (C.smooth.contDiffAt (C.base_open.mem_nhds hq)).differentiableAt (by simp)
  have hprefixEq : R ∘ C.parametrize =ᶠ[𝓝 q] id := by
    filter_upwards [C.base_open.mem_nhds hq] with p hp
    exact (C.map_base p hp).2.1
  have hzeroEq : F ∘ C.parametrize =ᶠ[𝓝 q] (fun _ => (0 : Space m)) := by
    filter_upwards [C.base_open.mem_nhds hq] with p hp
    exact (C.map_base p hp).2.2
  have hRD : R.comp D = ContinuousLinearMap.id ℝ (Space r) :=
    (R.hasFDerivAt.comp q hψ.hasFDerivAt).unique
      ((hasFDerivAt_id q).congr_of_eventuallyEq hprefixEq)
  have hAD : A.comp D = 0 :=
    (hF.hasFDerivAt.comp q hψ.hasFDerivAt).unique
      ((hasFDerivAt_const (0 : Space m) q).congr_of_eventuallyEq hzeroEq)
  have haug : fderiv ℝ (fun w => (R w, F w)) z = R.prod A :=
    (R.hasFDerivAt.prodMk hF.hasFDerivAt).fderiv
  have hRA : Function.Bijective (R.prod A) := by
    rw [← haug]
    exact C.regular z (C.map_base q hq).1
  have hfull : fderiv ℝ (fun y => (F y, P y)) z = A.prod B :=
    (hF.hasFDerivAt.prodMk hP.hasFDerivAt).fderiv
  have hproj : fderiv ℝ (P ∘ C.parametrize) q = B.comp D :=
    (hP.hasFDerivAt.comp q hψ.hasFDerivAt).fderiv
  rw [hfull, hproj]
  exact bijective_equations_projection_iff R.toLinearMap A.toLinearMap
    B.toLinearMap D.toLinearMap hRA
    (congrArg ContinuousLinearMap.toLinearMap hRD)
    (congrArg ContinuousLinearMap.toLinearMap hAD)

/-- The critical values of a smooth projection from a regular rectangular
equation level have measure zero. -/
theorem surjective_level_critical_values_null {r m : ℕ}
    {U : Set (Space (r + m))} (hU : IsOpen U)
    (F : Space (r + m) → Space m) (hF : ContDiffOn ℝ ∞ F U)
    (hreg : ∀ z ∈ U, F z = 0 → Function.Surjective (fderiv ℝ F z))
    (P : Space (r + m) → Space r) (hP : ContDiffOn ℝ ∞ P U)
    (s : Set (Space (r + m))) (hs : ∀ z ∈ s, z ∈ U ∧ F z = 0)
    (hsing : ∀ z ∈ s,
      ¬ Function.Bijective (fderiv ℝ (fun y => (F y, P y)) z)) :
    volume (P '' s) = 0 := by
  obtain ⟨ι, hcount, C, hcover⟩ :=
    exists_countable_surjective_level_charts hU F hF hreg
  letI : Countable ι := hcount
  apply image_null_of_countable_critical_parametrizations P s
    (fun i => (C i).base) (fun i => (C i).parametrize)
  · intro z hz
    obtain ⟨i, hi⟩ := hcover z (hs z hz).1 (hs z hz).2
    obtain ⟨hq, hψq⟩ := (C i).cover_source z hi (hs z hz).2
    exact Set.mem_iUnion.mpr ⟨i, (C i).projection z, hq, hψq⟩
  · intro i q hq
    have hzU : (C i).parametrize q ∈ U :=
      (C i).source_subset ((C i).map_base q hq).1
    have hPAt := hP.contDiffAt (hU.mem_nhds hzU)
    have hψAt := (C i).smooth.contDiffAt ((C i).base_open.mem_nhds hq)
    exact (hPAt.comp q hψAt).differentiableAt (by simp)
  · intro i q hq hqs hsurj
    have hzU : (C i).parametrize q ∈ U :=
      (C i).source_subset ((C i).map_base q hq).1
    have hFAt : DifferentiableAt ℝ F ((C i).parametrize q) :=
      (hF.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
    have hPAt : DifferentiableAt ℝ P ((C i).parametrize q) :=
      (hP.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
    have hchartBij : Function.Bijective (fderiv ℝ (P ∘ (C i).parametrize) q) :=
      ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
    exact hsing _ hqs
      (((C i).combined_derivative_bijective_iff P q hq hFAt hPAt).mpr hchartBij)

end Hilbert16.ProjectionCount

#print axioms Hilbert16.ProjectionCount.finrank_kernel_of_surjective
#print axioms Hilbert16.ProjectionCount.exists_surjectiveLevelChart
#print axioms Hilbert16.ProjectionCount.exists_countable_surjective_level_charts
#print axioms Hilbert16.ProjectionCount.SurjectiveLevelChart.combined_derivative_bijective_iff
#print axioms Hilbert16.ProjectionCount.surjective_level_critical_values_null
