import Mathlib.Data.Set.Finite.Lemmas
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ComplexRootGraphs
import Hilbert16.ScalarSubdivision.PolynomialRoots
import Hilbert16.ScalarSubdivision.RootBranches
/-! # Nearest poles and pole-free comparison disks -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

theorem real_distance_le_pole_distance (x : ℝ) (pole : ℂ) :
    |x - pole.re| ≤ ‖(x : ℂ) - pole‖ := by
  simpa only [Complex.sub_re, Complex.ofReal_re] using
    Complex.abs_re_le_norm ((x : ℂ) - pole)

/-- A horizontally nearest root branch controls the distance to every
complex pole, including nonreal poles. Source: 09-subdivision.tex:158–170. -/
theorem exists_nearest_root_branch {n : ℕ} {f : MvPolynomial (Fin (n + 1)) ℝ}
    (G : ComplexAnalyticRootGraphs f) (p : Space n) (x : ℝ)
    (hp : p ∈ polynomialNonzeroBase f) (hne : ∃ j, p ∈ G.base j) :
    ∃ j, p ∈ G.base j ∧ ∀ pole : ℂ,
      MvPolynomial.eval₂ Complex.ofRealHom (Fin.snoc (fun i => (p i : ℂ)) pole) f = 0 →
        |x - (G.value j p).re| ≤ ‖(x : ℂ) - pole‖ := by
  classical
  obtain ⟨j, hj, hmin⟩ := Set.exists_min_image {j | p ∈ G.base j}
    (fun j => |x - G.realPart j p|) (Set.toFinite _) hne
  refine ⟨j, hj, ?_⟩
  intro pole hpole
  obtain ⟨k, hk, hvalue⟩ := G.covers_value p hp pole hpole
  rw [G.value_re]
  calc
    |x - G.realPart j p| ≤ |x - G.realPart k p| := hmin k hk
    _ = |x - pole.re| := by rw [hvalue, G.value_re]
    _ ≤ ‖(x : ℂ) - pole‖ := real_distance_le_pole_distance x pole

theorem positive_signed_state_eq_abs (σ x c : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hu : 0 < σ * (x - c)) : σ * (x - c) = |x - c| := by
  rw [← abs_of_pos hu, abs_mul]
  rcases hσ with rfl | rfl <;> simp

theorem translated_pole_distance (σ x c : ℝ) (pole : ℂ) (hσ : σ = 1 ∨ σ = -1) :
    ‖((σ * (x - c) : ℝ) : ℂ) - (σ : ℂ) * (pole - (c : ℂ))‖ =
      ‖(x : ℂ) - pole‖ := by
  have heq : ((σ * (x - c) : ℝ) : ℂ) - (σ : ℂ) * (pole - (c : ℂ)) =
      (σ : ℂ) * ((x : ℂ) - pole) := by push_cast; ring
  rw [heq, norm_mul, Complex.norm_real]
  rcases hσ with rfl | rfl <;> simp

theorem upper_radius_ratio {K H s ρ u : ℝ}
    (hK : 0 < K) (hH : 0 < H) (hs : 0 < s)
    (hρ : ρ ≤ K * s) (hfar : H * s < u) : ρ / u < K / H := by
  have hu : 0 < u := (mul_pos hH hs).trans hfar
  apply (div_lt_div_iff₀ hu hH).mpr
  nlinarith

theorem lower_radius_ratio {K H s ρ u : ℝ}
    (hK : 0 < K) (hH : 0 < H) (hs : 0 < s)
    (hρ : s ≤ K * ρ) (hfar : H * u < s) : u / ρ < K / H := by
  have hρpos : 0 < ρ := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hK.le h
    linarith
  apply (div_lt_div_iff₀ hρpos hH).mpr
  nlinarith

theorem pole_factor_large (u pole : ℂ) (hu : u ≠ 0) :
    u - pole = u * (1 - pole / u) := by
  field_simp
  <;> ring

theorem pole_factor_small (u pole : ℂ) (hpole : pole ≠ 0) :
    u - pole = -pole * (1 - u / pole) := by
  field_simp
  <;> ring

/-- A pole-distance bound at an actual real point supplies a lower bound on
the larger disk around its bin center. Source: 09-subdivision.tex:265–289. -/
theorem pole_free_larger_disk {x center pole z : ℂ} {r δ : ℝ}
    (hr : 0 < r) (hδ : δ < r / 8) (hx : ‖x - center‖ < δ)
    (hpole : r ≤ ‖x - pole‖) (hz : ‖z - center‖ < 2 * δ) :
    r / 2 < ‖z - pole‖ := by
  have htri : ‖x - pole‖ ≤ ‖x - center‖ + ‖z - center‖ + ‖z - pole‖ := by
    calc
      ‖x - pole‖ ≤ ‖x - center‖ + ‖center - pole‖ := by
        simpa only [dist_eq_norm] using dist_triangle x center pole
      _ ≤ ‖x - center‖ + (‖center - z‖ + ‖z - pole‖) := by
        have hdist := dist_triangle center z pole
        simp only [dist_eq_norm] at hdist
        linarith
      _ = ‖x - center‖ + ‖z - center‖ + ‖z - pole‖ := by
        rw [norm_sub_rev center z]
        ring
  linarith

#print axioms exists_nearest_root_branch
#print axioms pole_free_larger_disk

end Hilbert16.ScalarSubdivision
