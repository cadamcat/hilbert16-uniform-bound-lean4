import Hilbert16.Blueprint.Dynamics
import Hilbert16.Challenge
import Hilbert16.Rotation.Basic
import Hilbert16.Rotation.Displacement
/-!
# Local hyperbolic orbit counts for the two rotation signs

An analytic displacement and its orbit correspondence give finite orbit selections for the two
signs whose total cardinality is at least two.
-/

noncomputable section

namespace Hilbert16.Rotation

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- Local return data for the constant rotation family, including the correspondence from simple
displacement zeros to distinct hyperbolic orbit images in a prescribed region. -/
structure RotationReturnData (V : PolynomialVectorField) (U : Set Plane) where
  radius : ℝ
  radius_pos : 0 < radius
  displacement : ℝ × ℝ → ℝ
  displacement_analytic : AnalyticAt ℝ displacement (0, 0)
  parameter_deriv_ne_zero : deriv (fun μ => displacement (0, μ)) 0 ≠ 0
  zeroGraph : ℝ → ℝ
  zeroGraph_analytic : AnalyticAt ℝ zeroGraph 0
  zeroGraph_zero : zeroGraph 0 = 0
  zeroGraph_equation : ∀ᶠ r in 𝓝 (0 : ℝ), displacement (r, zeroGraph r) = 0
  isolated : ¬ ∀ᶠ r in 𝓝 (0 : ℝ), displacement (r, 0) = 0
  orbit : ℝ → ℝ → Set Plane
  simple_root : ∀ μ r, |μ| < radius → |r| < radius →
    displacement (r, μ) = 0 → deriv (fun s => displacement (s, μ)) r ≠ 0 →
      orbit μ r ∈ hyperbolicCyclesInSquare (rotate V μ) ∧ orbit μ r ⊆ U
  root_injective : ∀ μ r s, |μ| < radius → |r| < radius → |s| < radius →
    displacement (r, μ) = 0 → displacement (s, μ) = 0 →
      orbit μ r = orbit μ s → r = s

/-- For each sufficiently small positive magnitude, the two signs together realize at least two
hyperbolic orbit images in the prescribed region. -/
theorem two_sign_local_orbit_count {V : PolynomialVectorField} {U : Set Plane}
    (R : RotationReturnData V U) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, 0 < t → t < η →
      ∃ A B : Finset (Set Plane), 2 ≤ A.card + B.card ∧
        (∀ C ∈ A, C ∈ hyperbolicCyclesInSquare (rotate V t) ∧ C ⊆ U) ∧
        (∀ C ∈ B, C ∈ hyperbolicCyclesInSquare (rotate V (-t)) ∧ C ⊆ U) := by
  classical
  obtain ⟨m, hm, q, η, a, hq, hqR, hη, ha, hroots⟩ :=
    analytic_displacement_simple_zeros R.displacement_analytic R.parameter_deriv_ne_zero
      R.zeroGraph_analytic R.zeroGraph_zero R.zeroGraph_equation R.isolated R.radius_pos
  let σ : ℝ := min η R.radius
  have hσ : 0 < σ := lt_min hη R.radius_pos
  have hradius {r : ℝ} (hrL : -q < r) (hrR : r < q) : |r| < R.radius := by
    rw [abs_lt]
    constructor <;> linarith
  have hsimple {μ r : ℝ} (hμ : |μ| < σ) (hrL : -q < r) (hrR : r < q)
      (hroot : R.displacement (r, μ) = 0)
      (hslope : deriv (fun s => R.displacement (s, μ)) r ≠ 0) :
      R.orbit μ r ∈ hyperbolicCyclesInSquare (rotate V μ) ∧ R.orbit μ r ⊆ U :=
    R.simple_root μ r (hμ.trans_le (min_le_right _ _)) (hradius hrL hrR) hroot hslope
  have hone {μ : ℝ} (hμ : μ ≠ 0) (hμsmall : |μ| < σ) (hodd : Odd m) :
      ∃ A : Finset (Set Plane), 1 ≤ A.card ∧
        ∀ C ∈ A, C ∈ hyperbolicCyclesInSquare (rotate V μ) ∧ C ⊆ U := by
    obtain ⟨r, hrL, hrR, hroot, hslope⟩ :=
      (hroots μ hμ (hμsmall.trans_le (min_le_left _ _))).1 hodd
    refine ⟨{R.orbit μ r}, by simp, ?_⟩
    intro C hC
    have hCeq : C = R.orbit μ r := by simpa using hC
    subst C
    exact hsimple hμsmall hrL hrR hroot hslope
  have htwo {μ : ℝ} (hμ : μ ≠ 0) (hμsmall : |μ| < σ) (heven : Even m)
      (hμa : 0 < μ * a) :
      ∃ A : Finset (Set Plane), 2 ≤ A.card ∧
        ∀ C ∈ A, C ∈ hyperbolicCyclesInSquare (rotate V μ) ∧ C ⊆ U := by
    obtain ⟨r₁, r₂, hr₁L, hr₁R, hr₂L, hr₂R, hroot₁, hroot₂, hslope₁, hslope₂⟩ :=
      (hroots μ hμ (hμsmall.trans_le (min_le_left _ _))).2 heven hμa
    have hr₁q : r₁ < q := lt_trans hr₁R hq
    have hr₂q : -q < r₂ := lt_trans (neg_neg_of_pos hq) hr₂L
    have hne : R.orbit μ r₁ ≠ R.orbit μ r₂ := by
      intro heq
      have hrEq := R.root_injective μ r₁ r₂ (hμsmall.trans_le (min_le_right _ _))
        (hradius hr₁L hr₁q) (hradius hr₂q hr₂R) hroot₁ hroot₂ heq
      linarith
    refine ⟨{R.orbit μ r₁, R.orbit μ r₂}, by simp [hne], ?_⟩
    intro C hC
    rcases (show C = R.orbit μ r₁ ∨ C = R.orbit μ r₂ by simpa using hC) with hC | hC
    · subst C
      exact hsimple hμsmall hr₁L hr₁q hroot₁ hslope₁
    · subst C
      exact hsimple hμsmall hr₂q hr₂R hroot₂ hslope₂
  refine ⟨σ, hσ, ?_⟩
  intro t ht htσ
  have hpos : |t| < σ := by simpa [abs_of_pos ht] using htσ
  have hneg : |(-t)| < σ := by simpa [abs_of_pos ht] using htσ
  rcases Nat.even_or_odd m with heven | hodd
  · by_cases haPos : 0 < a
    · obtain ⟨A, hAcard, hA⟩ := htwo ht.ne' hpos heven (mul_pos ht haPos)
      exact ⟨A, ∅, by simpa using hAcard, hA, by simp⟩
    · have haNeg : a < 0 := lt_of_le_of_ne (le_of_not_gt haPos) ha
      obtain ⟨B, hBcard, hB⟩ :=
        htwo (neg_ne_zero.mpr ht.ne') hneg heven (mul_pos_of_neg_of_neg (neg_neg_of_pos ht) haNeg)
      exact ⟨∅, B, by simpa using hBcard, by simp, hB⟩
  · obtain ⟨A, hAcard, hA⟩ := hone ht.ne' hpos hodd
    obtain ⟨B, hBcard, hB⟩ := hone (neg_ne_zero.mpr ht.ne') hneg hodd
    exact ⟨A, B, by omega, hA, hB⟩

end Hilbert16.Rotation
