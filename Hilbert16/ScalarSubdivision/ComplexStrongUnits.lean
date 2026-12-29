import Hilbert16.Blueprint.Interfaces.StrongUnitComplexExtension
import Hilbert16.ScalarSubdivision.ComplexUnitBounds
/-! # Simultaneous bounded complex extensions of prepared strong units -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (argumentCube PreparedFamily StrongUnitComplexExtension)

/-- All units share one bounded nonvanishing holomorphic neighborhood
of the closed real argument cube, including their reciprocals.
Source: 09-subdivision.tex:69–76. -/
structure ComplexStrongUnits {n N : ℕ} (U : Fin N → Space n → ℝ) where
  domain : Set (ComplexSpace n)
  domain_open : IsOpen domain
  cube : complexify '' argumentCube n ⊆ domain
  value : Fin N → ComplexSpace n → ℂ
  analytic : ∀ i, AnalyticOnNhd ℂ (value i) domain
  nonzero : ∀ i z, z ∈ domain → value i z ≠ 0
  real_eq : ∀ i x, x ∈ argumentCube n → value i (complexify x) = (U i x : ℂ)
  bound : ℝ
  bound_one : 1 ≤ bound
  bounded : ∀ i z, z ∈ domain → ‖value i z‖ ≤ bound ∧ ‖(value i z)⁻¹‖ ≤ bound

theorem complexStrongUnits_of_extension (hExt : StrongUnitComplexExtension)
    {n N : ℕ} (U : Fin N → Space n → ℝ)
    (ha : ∀ i, AnalyticOnNhd ℝ (U i) (argumentCube n))
    (hp : ∀ i x, x ∈ argumentCube n → 0 < U i x) : Nonempty (ComplexStrongUnits U) := by
  classical
  choose W V hW hcube hV hn hm using (fun i => hExt n (U i) (ha i) (hp i))
  let Ω : Set (ComplexSpace n) := ⋂ i, W i
  have hΩ : IsOpen Ω := isOpen_iInter_of_finite hW
  have hSΩ : complexify '' argumentCube n ⊆ Ω := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_iInter.mpr (fun i => hcube i x hx)
  have hsub (i : Fin N) : Ω ⊆ W i := iInter_subset _ i
  obtain ⟨D, hD, hSD, hDΩ, K, hK, hb⟩ := finite_complex_units_bounded
    (complex_argumentCube_isCompact n) hSΩ hΩ V
    (fun i => (hV i).mono (hsub i)) (fun i z hz => hn i z (hsub i hz))
  exact ⟨{
    domain := D
    domain_open := hD
    cube := hSD
    value := V
    analytic := fun i => (hV i).mono (hDΩ.trans (hsub i))
    nonzero := fun i z hz => hn i z (hsub i (hDΩ hz))
    real_eq := hm
    bound := K
    bound_one := hK
    bounded := hb }⟩

variable {n N : ℕ} {U : Fin N → Space n → ℝ}

theorem ComplexStrongUnits.quotient_bound (E : ComplexStrongUnits U) (i j : Fin N)
    (z : ComplexSpace n) (hz : z ∈ E.domain) :
    ‖E.value i z / E.value j z‖ ≤ E.bound ^ 2 := by
  rw [div_eq_mul_inv, norm_mul, pow_two]
  exact mul_le_mul (E.bounded i z hz).1 (E.bounded j z hz).2 (norm_nonneg _)
    (zero_le_one.trans E.bound_one)

end Hilbert16.ScalarSubdivision
