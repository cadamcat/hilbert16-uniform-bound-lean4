import Hilbert16.Challenge
import Hilbert16.Flows.Basic
import Hilbert16.Rotation.CompactFamily
import Hilbert16.Rotation.CrossingWindows
import Hilbert16.Rotation.ReturnChart
import Hilbert16.Rotation.ReturnGeometry
import Hilbert16.Rotation.Section
/-! # Uniform transverse crossings near a periodic trajectory -/

noncomputable section

namespace Hilbert16.Rotation

open Hilbert16.Blueprint Set Filter
open scoped Topology

namespace AnalyticRotationReturn

variable {V : PolynomialVectorField} {z : ℝ → Plane} {T : ℝ}

/-- The start and return crossings are uniformly monotone, while the compact middle of the
trajectory stays a positive distance from the section base point. -/
theorem exists_uniform_crossing_geometry (R : AnalyticRotationReturn V z T)
    (hz : IsSolution V z) (hT : 0 < T) (hperiodic : Function.Periodic z T)
    (hinj : InjOn z (Ico 0 T)) :
    ∃ δ β : ℝ, 0 < δ ∧ δ < T / 2 ∧ 0 < β ∧
      ∀ᶠ q in 𝓝 (0, 0),
        (q.2, R.transversal.parametrize (z 0) q.1) ∈ R.domain ∧
        R.returnTime q ∈ Ioo (T - δ) (T + δ) ∧
        StrictMonoOn (fun t => R.normalCoordinate (R.trajectoryFamily (q, t))) (Icc 0 δ) ∧
        StrictMonoOn (fun t => R.normalCoordinate (R.trajectoryFamily (q, t)))
          (Icc (T - δ) (T + δ)) ∧
        ∀ t ∈ Icc δ (T - δ), β < dist (R.trajectoryFamily (q, t)) (z 0) := by
  let a : ℝ := R.transversal.normal (V.toFun (z 0))
  let b : ℝ → ℝ := fun t => a * R.transversal.normal (V.toFun (z t))
  have hzc : Continuous z := Hilbert16.Flows.IsSolution.continuous hz
  have hbc : Continuous b := continuous_const.mul
    (R.transversal.normal.continuous.comp
      ((Hilbert16.Flows.PolynomialVectorField.contDiff V).continuous.comp hzc))
  have hb0 : 0 < b 0 := mul_self_pos.mpr R.transversal.transverse
  have hzT : z T = z 0 := by simpa using hperiodic 0
  have hbT : 0 < b T := by simpa only [b, hzT] using hb0
  obtain ⟨δ, hδ, hδT, hstart, hend⟩ := exists_positive_crossing_windows hT hbc hb0 hbT
  obtain ⟨β, hβ, hmiddle⟩ := exists_middle_separation hzc hinj hδ hδT
  have hstartSub : Icc (0 : ℝ) δ ⊆ Icc (0 : ℝ) (2 * T) := by
    intro t ht
    exact ⟨ht.1, by linarith [ht.2]⟩
  have hendSub : Icc (T - δ) (T + δ) ⊆ Icc (0 : ℝ) (2 * T) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hmiddleSub : Icc δ (T - δ) ⊆ Icc (0 : ℝ) (2 * T) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hpos (K : Set ℝ) (hK : IsCompact K) (hsub : K ⊆ Icc (0 : ℝ) (2 * T))
      (hbase : ∀ t ∈ K, 0 < b t) :
      ∀ᶠ q in 𝓝 ((0, 0) : ℝ × ℝ), ∀ t ∈ K, 0 < R.normalVelocity (q, t) := by
    apply eventually_forall_mem_of_compact_fiber (f := R.normalVelocity) hK isOpen_Ioi
    · intro t ht
      exact R.continuousAt_normalVelocity (hsub ht)
    · intro t ht
      simpa only [R.normalVelocity_base (hsub ht), b, a, Set.mem_Ioi] using hbase t ht
  have hstartPos := hpos (Icc 0 δ) isCompact_Icc hstartSub hstart
  have hendPos := hpos (Icc (T - δ) (T + δ)) isCompact_Icc hendSub hend
  have hsep : ∀ᶠ q in 𝓝 ((0, 0) : ℝ × ℝ),
      ∀ t ∈ Icc δ (T - δ), β < dist (R.trajectoryFamily (q, t)) (z 0) := by
    apply eventually_forall_mem_of_compact_fiber (f := R.trajectoryFamily)
      isCompact_Icc (isOpen_lt continuous_const (continuous_id.dist continuous_const))
    · intro t ht
      have hmem : ((0 : ℝ), R.transversal.parametrize (z 0) 0) ∈ R.domain := by
        simpa only [LinearTransversal.section_zero] using R.domain_base
      exact (R.analyticAt_trajectoryFamily (q := ((0, 0) : ℝ × ℝ)) hmem (hmiddleSub ht)).continuousAt
    · intro t ht
      simpa [trajectoryFamily, R.flow_base t (hmiddleSub ht)] using hmiddle t ht
  have hτwindow : ∀ᶠ q in 𝓝 ((0, 0) : ℝ × ℝ), R.returnTime q ∈ Ioo (T - δ) (T + δ) :=
    R.returnTime_analytic.continuousAt.eventually
      (Ioo_mem_nhds (by rw [R.returnTime_base]; linarith) (by rw [R.returnTime_base]; linarith))
  refine ⟨δ, β, hδ, hδT, hβ, ?_⟩
  filter_upwards [R.initial_mem, hτwindow, hstartPos, hendPos, hsep] with q hq hτ hsp hep hsepq
  exact ⟨hq, hτ, R.strictMonoOn_normalCoordinate hq hstartSub hsp,
    R.strictMonoOn_normalCoordinate hq hendSub hep, hsepq⟩

end AnalyticRotationReturn

end Hilbert16.Rotation
