import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-!
# Slow variation of the sweep speed over a lattice period

With `x` as a coordinate, `d/dx log (1/x') = -x''/(x')² = O(1/x)`.
Far out the speed therefore changes by at most a factor two while `x`
moves by a fixed amount. Source: 02-flags.tex:879–886.
-/

noncomputable section

namespace Hilbert16.PackageProofs.CommonSafeColumns

open Set

/-- Curvature control bounds the logarithmic change of the speed by the
logarithmic change of the sweep. -/
theorem log_deriv_sub_le_of_curvature {x : ℝ → ℝ} {C T : ℝ}
    (hx : Differentiable ℝ x) (hx' : Differentiable ℝ (deriv x))
    (hpos : ∀ u, T ≤ u → 0 < x u ∧ 0 < deriv x u)
    (hcurv : ∀ u, T ≤ u → |deriv (deriv x) u / (deriv x u) ^ 2| ≤ C / x u)
    {s t : ℝ} (ht : T ≤ t) (hts : t ≤ s) :
    Real.log (deriv x s) - Real.log (deriv x t) ≤
        C * (Real.log (x s) - Real.log (x t)) ∧
      Real.log (deriv x t) - Real.log (deriv x s) ≤
        C * (Real.log (x s) - Real.log (x t)) := by
  have hder : ∀ u, T ≤ u →
      HasDerivAt (fun v => Real.log (deriv x v))
        (deriv (deriv x) u / deriv x u) u ∧
      HasDerivAt (fun v => Real.log (x v)) (deriv x u / x u) u := by
    intro u hu
    exact ⟨(hx' u).hasDerivAt.log (hpos u hu).2.ne', (hx u).hasDerivAt.log (hpos u hu).1.ne'⟩
  have hbound : ∀ u, T ≤ u →
      |deriv (deriv x) u / deriv x u| ≤ C * (deriv x u / x u) := by
    intro u hu
    have hd := (hpos u hu).2
    have heq : deriv (deriv x) u / deriv x u =
        deriv (deriv x) u / (deriv x u) ^ 2 * deriv x u := by
      field_simp
    rw [heq, abs_mul, abs_of_pos hd]
    calc |deriv (deriv x) u / deriv x u ^ 2| * deriv x u ≤ C / x u * deriv x u :=
          mul_le_mul_of_nonneg_right (hcurv u hu) hd.le
      _ = C * (deriv x u / x u) := by ring
  have hφ : AntitoneOn (fun v => Real.log (deriv x v) - C * Real.log (x v)) (Ici T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici T) ?_ ?_ ?_
    · intro u hu
      exact (((hder u hu).1.sub ((hder u hu).2.const_mul C)).continuousAt).continuousWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      exact ((hder u (le_of_lt hu)).1.sub
        ((hder u (le_of_lt hu)).2.const_mul C)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      rw [((hder u (le_of_lt hu)).1.fun_sub ((hder u (le_of_lt hu)).2.const_mul C)).deriv]
      have := (abs_le.mp (hbound u (le_of_lt hu))).2
      linarith
  have hψ : MonotoneOn (fun v => Real.log (deriv x v) + C * Real.log (x v)) (Ici T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici T) ?_ ?_ ?_
    · intro u hu
      exact (((hder u hu).1.add ((hder u hu).2.const_mul C)).continuousAt).continuousWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      exact ((hder u (le_of_lt hu)).1.add
        ((hder u (le_of_lt hu)).2.const_mul C)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      rw [((hder u (le_of_lt hu)).1.fun_add ((hder u (le_of_lt hu)).2.const_mul C)).deriv]
      have := (abs_le.mp (hbound u (le_of_lt hu))).1
      linarith
  have hs : T ≤ s := ht.trans hts
  have h1 := hφ (show t ∈ Ici T from ht) (show s ∈ Ici T from hs) hts
  have h2 := hψ (show t ∈ Ici T from ht) (show s ∈ Ici T from hs) hts
  simp only at h1 h2
  constructor <;> linarith

/-- Far out, the speed changes by at most a factor two while the sweep
moves by at most `h`. -/
theorem deriv_le_two_mul_of_curvature {x : ℝ → ℝ} {C T X h : ℝ} (hC : 0 ≤ C)
    (hx : Differentiable ℝ x) (hx' : Differentiable ℝ (deriv x))
    (hpos : ∀ u, T ≤ u → 0 < x u ∧ 0 < deriv x u)
    (hX : ∀ u, T ≤ u → X ≤ x u) (hX0 : 0 < X)
    (hcurv : ∀ u, T ≤ u → |deriv (deriv x) u / (deriv x u) ^ 2| ≤ C / x u)
    (hsmall : C * h ≤ X * Real.log 2)
    {s t : ℝ} (hs : T ≤ s) (ht : T ≤ t) (hst : |x s - x t| ≤ h) :
    deriv x s ≤ 2 * deriv x t := by
  -- the logarithmic change of the sweep is at most `h / X`
  have hlog : ∀ p q, T ≤ p → p ≤ q → |x q - x p| ≤ h →
      C * (Real.log (x q) - Real.log (x p)) ≤ Real.log 2 := by
    intro p q hp hpq hxpq
    have hxp := (hpos p hp).1
    have hxq := (hpos q (hp.trans hpq)).1
    have hle : Real.log (x q) - Real.log (x p) ≤ (x q - x p) / x p := by
      rw [← Real.log_div hxq.ne' hxp.ne']
      have := Real.log_le_sub_one_of_pos (div_pos hxq hxp)
      have e : x q / x p - 1 = (x q - x p) / x p := by field_simp
      linarith
    have hle2 : (x q - x p) / x p ≤ h / X := by
      have h0 : 0 ≤ h := (abs_nonneg _).trans hxpq
      rw [div_le_div_iff₀ hxp hX0]
      have := (abs_le.mp hxpq).2
      have := hX p hp
      nlinarith
    have hle3 : C * (h / X) ≤ Real.log 2 := by
      rw [mul_div_assoc', div_le_iff₀ hX0]; linarith
    calc C * (Real.log (x q) - Real.log (x p)) ≤ C * (h / X) :=
          mul_le_mul_of_nonneg_left (hle.trans hle2) hC
      _ ≤ Real.log 2 := hle3
  have hds := (hpos s hs).2
  have hdt := (hpos t ht).2
  have key : Real.log (deriv x s) - Real.log (deriv x t) ≤ Real.log 2 := by
    rcases le_total t s with hts | hst'
    · exact ((log_deriv_sub_le_of_curvature hx hx' hpos hcurv ht hts).1).trans
        (hlog t s ht hts hst)
    · have := (log_deriv_sub_le_of_curvature hx hx' hpos hcurv hs hst').2
      exact this.trans (hlog s t hs hst' (by rw [abs_sub_comm]; exact hst))
  have : Real.log (deriv x s) ≤ Real.log (2 * deriv x t) := by
    rw [Real.log_mul (by norm_num) hdt.ne']; linarith
  exact (Real.log_le_log_iff hds (by positivity)).mp this

end Hilbert16.PackageProofs.CommonSafeColumns
