import Mathlib.Topology.MetricSpace.Thickening
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Interfaces.StrongUnitComplexExtension
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.ComplexUnitBounds
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
/-! # Complex strong units with reality on their entire real domain -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (argumentCube PreparedFamily StrongUnitComplexExtension)

/-- A real neighborhood of the closed argument cube contains a strictly
larger concentric cube. -/
theorem argumentCube_dilation_room {n : ℕ} {W : Set (Space n)}
    (hW : IsOpen W) (hcube : argumentCube n ⊆ W) :
    ∃ R : ℝ, 1 < R ∧ ∀ x ∈ argumentCube n, R • x ∈ W := by
  obtain ⟨δ, hδ, hsub⟩ := (argumentCube_isCompact n).exists_thickening_subset_open hW hcube
  let R : ℝ := 1 + δ / 2
  have hR : 1 < R := by dsimp [R]; linarith
  refine ⟨R, hR, fun x hx => hsub ?_⟩
  apply Metric.mem_thickening_iff.mpr
  refine ⟨x, hx, ?_⟩
  have hxnorm : ‖x‖ ≤ 1 := by
    apply pi_norm_le_iff_of_nonneg zero_le_one |>.mpr
    intro k
    simpa only [Real.norm_eq_abs] using hx k
  have hdiff : R • x - x = (R - 1) • x := by
    rw [sub_smul, one_smul]
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ R - 1)]
  have hle := mul_le_mul_of_nonneg_left hxnorm (by linarith : 0 ≤ R - 1)
  dsimp [R] at hle ⊢
  linarith

/-- In addition to matching the units on the cube, the extensions match
them at every real point of their common complex domain. -/
structure RealComplexStrongUnits {n N : ℕ} (U : Fin N → Space n → ℝ)
    extends ComplexStrongUnits U where
  all_real_eq : ∀ i x, complexify x ∈ domain → value i (complexify x) = (U i x : ℂ)

/-- Rescaling before complexification retains the real identity throughout
the real part of the extension domain, with common reciprocal bounds.
Source: 09-subdivision.tex:69–76. -/
theorem realComplexStrongUnits_of_extension (hExt : StrongUnitComplexExtension)
    {n N : ℕ} (U : Fin N → Space n → ℝ) {W : Set (Space n)}
    (hW : IsOpen W) (hcube : argumentCube n ⊆ W)
    (ha : ∀ i, AnalyticOnNhd ℝ (U i) W)
    (hp : ∀ i x, x ∈ W → 0 < U i x) : Nonempty (RealComplexStrongUnits U) := by
  classical
  obtain ⟨R, hR, hroom⟩ := argumentCube_dilation_room hW hcube
  have hRpos : 0 < R := zero_lt_one.trans hR
  obtain ⟨E⟩ := complexStrongUnits_of_extension hExt (fun i x => U i (R • x))
    (fun i x hx => (ha i _ (hroom x hx)).comp (analyticAt_id.const_smul (c := R)))
    (fun i x hx => hp i _ (hroom x hx))
  let S : ComplexSpace n → ComplexSpace n := fun z => (R : ℂ)⁻¹ • z
  have hSa (z : ComplexSpace n) : AnalyticAt ℂ S z := by
    change AnalyticAt ℂ (fun z : ComplexSpace n => (R : ℂ)⁻¹ • z) z
    exact analyticAt_id.const_smul (c := (R : ℂ)⁻¹)
  have hSc : Continuous S := by
    change Continuous (fun z : ComplexSpace n => (R : ℂ)⁻¹ • z)
    exact (continuous_id : Continuous (fun z : ComplexSpace n => z)).const_smul (R : ℂ)⁻¹
  have hSreal (x : Space n) : S (complexify x) = complexify (R⁻¹ • x) := by
    ext k
    simp [S, complexify, Complex.ofReal_inv]
  have hrec (x : Space n) : R • (R⁻¹ • x) = x := by
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hRpos), one_smul]
  have hsmall (x : Space n) (hx : argumentCube n x) : R⁻¹ • x ∈ argumentCube n := by
    intro k
    change |R⁻¹ * x k| ≤ 1
    rw [abs_mul, abs_inv, abs_of_pos hRpos, ← div_eq_inv_mul]
    apply (div_le_iff₀ hRpos).mpr
    simpa only [one_mul] using (hx k).trans hR.le
  let Ω : Set (ComplexSpace n) := S ⁻¹' E.domain ∩ ⋂ k, {z | |(z k).re| < R}
  have hΩ : IsOpen Ω := (E.domain_open.preimage hSc).inter
    (isOpen_iInter_of_finite fun k => isOpen_lt
      ((Complex.continuous_re.comp (continuous_apply k)).abs) continuous_const)
  have hcubeΩ : complexify '' argumentCube n ⊆ Ω := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, mem_iInter.mpr fun k => ?_⟩
    · change S (complexify x) ∈ E.domain
      rw [hSreal]
      exact E.cube ⟨_, hsmall x hx, rfl⟩
    · exact (hx k).trans_lt hR
  let V : Fin N → ComplexSpace n → ℂ := fun i z => E.value i (S z)
  have hVa (i : Fin N) : AnalyticOnNhd ℂ (V i) Ω :=
    fun z hz => (E.analytic i _ hz.1).comp (hSa z)
  have hVn (i : Fin N) (z : ComplexSpace n) (hz : z ∈ Ω) : V i z ≠ 0 :=
    E.nonzero i _ hz.1
  have hreal (i : Fin N) (x : Space n) (hx : complexify x ∈ Ω) :
      V i (complexify x) = (U i x : ℂ) := by
    have hsmallx : R⁻¹ • x ∈ argumentCube n := by
      intro k
      change |R⁻¹ * x k| ≤ 1
      rw [abs_mul, abs_inv, abs_of_pos hRpos, ← div_eq_inv_mul]
      apply (div_le_iff₀ hRpos).mpr
      have hk : |x k| < R := mem_iInter.mp hx.2 k
      simpa only [one_mul] using hk.le
    dsimp only [V]
    rw [hSreal, E.real_eq i _ hsmallx, hrec]
  obtain ⟨D, hD, hcubeD, hDΩ, K, hK, hb⟩ := finite_complex_units_bounded
    (complex_argumentCube_isCompact n) hcubeΩ hΩ V hVa hVn
  exact ⟨{
    domain := D
    domain_open := hD
    cube := hcubeD
    value := V
    analytic := fun i => (hVa i).mono hDΩ
    nonzero := fun i z hz => hVn i z (hDΩ hz)
    real_eq := fun i x hx => hreal i x (hcubeΩ ⟨x, hx, rfl⟩)
    bound := K
    bound_one := hK
    bounded := hb
    all_real_eq := fun i x hx => hreal i x (hDΩ hx) }⟩

theorem PreparedFamily.realComplexStrongUnits {a N : ℕ} {C : Set (Space (a + 1))}
    {data : Fin N → Space (a + 1) → ℝ} (Q : PreparedFamily C data) :
    Nonempty (RealComplexStrongUnits Q.unit) := by
  obtain ⟨W, hW, hcube, hu⟩ := Q.unitNeighborhood
  exact realComplexStrongUnits_of_extension
    Hilbert16.Blueprint.Packages.strong_unit_complex_extension Q.unit hW hcube
    (fun i => (hu i).1) (fun i => (hu i).2)

#print axioms argumentCube_dilation_room
#print axioms realComplexStrongUnits_of_extension
#print axioms PreparedFamily.realComplexStrongUnits

end Hilbert16.ScalarSubdivision
