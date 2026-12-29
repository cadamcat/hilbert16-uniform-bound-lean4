import Hilbert16.SafeColumns.Lattice
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
noncomputable section

namespace Hilbert16.MixedLayers

open Set

private theorem log_deriv_sub_le_on_Icc {x : ℝ → ℝ} {C a b : ℝ}
    (hx : Differentiable ℝ x) (hx' : Differentiable ℝ (deriv x))
    (hpos : ∀ u ∈ Icc a b, 0 < x u ∧ 0 < deriv x u)
    (hcurv : ∀ u ∈ Icc a b,
      |deriv (deriv x) u / (deriv x u) ^ 2| ≤ C / x u)
    {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (hts : t ≤ s) :
    Real.log (deriv x s) - Real.log (deriv x t) ≤
        C * (Real.log (x s) - Real.log (x t)) ∧
      Real.log (deriv x t) - Real.log (deriv x s) ≤
        C * (Real.log (x s) - Real.log (x t)) := by
  have hder : ∀ u, u ∈ Icc a b →
      HasDerivAt (fun v => Real.log (deriv x v))
        (deriv (deriv x) u / deriv x u) u ∧
      HasDerivAt (fun v => Real.log (x v)) (deriv x u / x u) u := by
    intro u hu
    exact ⟨(hx' u).hasDerivAt.log (hpos u hu).2.ne',
      (hx u).hasDerivAt.log (hpos u hu).1.ne'⟩
  have hbound : ∀ u, u ∈ Icc a b →
      |deriv (deriv x) u / deriv x u| ≤ C * (deriv x u / x u) := by
    intro u hu
    have hd := (hpos u hu).2
    have heq : deriv (deriv x) u / deriv x u =
        deriv (deriv x) u / (deriv x u) ^ 2 * deriv x u := by
      field_simp
    rw [heq, abs_mul, abs_of_pos hd]
    calc |deriv (deriv x) u / deriv x u ^ 2| * deriv x u ≤
          C / x u * deriv x u :=
          mul_le_mul_of_nonneg_right (hcurv u hu) hd.le
      _ = C * (deriv x u / x u) := by ring
  have hφ : AntitoneOn (fun v => Real.log (deriv x v) - C * Real.log (x v))
      (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ ?_
    · intro u hu
      exact (((hder u hu).1.sub ((hder u hu).2.const_mul C)).continuousAt).continuousWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have huI : u ∈ Icc a b := ⟨le_of_lt hu.1, le_of_lt hu.2⟩
      exact ((hder u huI).1.sub ((hder u huI).2.const_mul C)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have huI : u ∈ Icc a b := ⟨le_of_lt hu.1, le_of_lt hu.2⟩
      rw [((hder u huI).1.fun_sub ((hder u huI).2.const_mul C)).deriv]
      have := (abs_le.mp (hbound u huI)).2
      linarith
  have hψ : MonotoneOn (fun v => Real.log (deriv x v) + C * Real.log (x v))
      (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
    · intro u hu
      exact (((hder u hu).1.add ((hder u hu).2.const_mul C)).continuousAt).continuousWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have huI : u ∈ Icc a b := ⟨le_of_lt hu.1, le_of_lt hu.2⟩
      exact ((hder u huI).1.add ((hder u huI).2.const_mul C)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have huI : u ∈ Icc a b := ⟨le_of_lt hu.1, le_of_lt hu.2⟩
      rw [((hder u huI).1.fun_add ((hder u huI).2.const_mul C)).deriv]
      have := (abs_le.mp (hbound u huI)).1
      linarith
  have h1 := hφ ht hs hts
  have h2 := hψ ht hs hts
  simp only at h1 h2
  constructor <;> linarith

private theorem deriv_le_two_mul_of_curvature_on_Icc {x : ℝ → ℝ} {C X h a b : ℝ}
    (hC : 0 ≤ C) (hx : Differentiable ℝ x) (hx' : Differentiable ℝ (deriv x))
    (hpos : ∀ u ∈ Icc a b, 0 < x u ∧ 0 < deriv x u)
    (hX : ∀ u ∈ Icc a b, X ≤ x u) (hX0 : 0 < X)
    (hcurv : ∀ u ∈ Icc a b,
      |deriv (deriv x) u / (deriv x u) ^ 2| ≤ C / x u)
    (hsmall : C * h ≤ X * Real.log 2) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (hst : |x s - x t| ≤ h) :
    deriv x s ≤ 2 * deriv x t := by
  have hlog : ∀ p q, p ∈ Icc a b → q ∈ Icc a b → p ≤ q →
      |x q - x p| ≤ h →
      C * (Real.log (x q) - Real.log (x p)) ≤ Real.log 2 := by
    intro p q hp hq hpq hxpq
    have hxp := (hpos p hp).1
    have hxq := (hpos q hq).1
    have hle : Real.log (x q) - Real.log (x p) ≤ (x q - x p) / x p := by
      rw [← Real.log_div hxq.ne' hxp.ne']
      have := Real.log_le_sub_one_of_pos (div_pos hxq hxp)
      have e : x q / x p - 1 = (x q - x p) / x p := by field_simp
      linarith
    have hle2 : (x q - x p) / x p ≤ h / X := by
      rw [div_le_div_iff₀ hxp hX0]
      have habs := abs_le.mp hxpq
      have hh0 : 0 ≤ h := le_trans (abs_nonneg _) hxpq
      have h1 : (x q - x p) * X ≤ h * X :=
        mul_le_mul_of_nonneg_right habs.2 hX0.le
      have h2 : h * X ≤ h * x p := mul_le_mul_of_nonneg_left (hX p hp) hh0
      exact h1.trans h2
    have hle3 : C * (h / X) ≤ Real.log 2 := by
      rw [mul_div_assoc', div_le_iff₀ hX0]
      linarith
    calc C * (Real.log (x q) - Real.log (x p)) ≤ C * (h / X) :=
          mul_le_mul_of_nonneg_left (hle.trans hle2) hC
      _ ≤ Real.log 2 := hle3
  have hds := (hpos s hs).2
  have hdt := (hpos t ht).2
  have key : Real.log (deriv x s) - Real.log (deriv x t) ≤ Real.log 2 := by
    rcases le_total t s with hts | hst'
    · exact ((log_deriv_sub_le_on_Icc hx hx' hpos hcurv ht hs hts).1).trans
        (hlog t s ht hs hts hst)
    · have := (log_deriv_sub_le_on_Icc hx hx' hpos hcurv hs ht hst').2
      exact this.trans (hlog s t hs ht hst' (by rw [abs_sub_comm]; exact hst))
  have hlogmul : Real.log (deriv x s) ≤ Real.log (2 * deriv x t) := by
    rw [Real.log_mul (by norm_num) hdt.ne']
    linarith
  exact (Real.log_le_log_iff hds (by positivity)).mp hlogmul

/-- Common detuning on one finite interval under numerical value, speed and curvature bounds.
Source: `02-flags.tex:879–899`; `08-mixed.tex:1285–1297,1510–1528`.

Localize the proof of SafeColumns.log_deriv_sub_le_of_curvature to the convex interval
Icc a (a + length). Its two monotone functions are log x' minus or plus C log x.
Then localize SafeColumns.deriv_le_two_mul_of_curvature: X>0 and C*period<=X*log 2
bound the speed ratio by two whenever the sweep values differ by at most one period.
Pass this local speed comparison and hspeed to SafeColumns.exists_common_lattice_safe.
All lower bounds and curvature bounds are needed only on this interval; no assertion on a
forward ray or a later return time occurs. At most 220 proof lines using those existing proofs.
Constants: choose delta for the finite spacings first; then X and M satisfy the displayed
numerical inequalities. The slack32*(r+1) absorbs the finite union and incomplete periods. -/
theorem exists_window_detuned_column {r : ℕ} (x : Fin r → ℝ → ℝ)
    (offset period : Fin r → ℝ) (a length delta M X C : ℝ)
    (hlength : 0 < length) (hdelta : 0 < delta) (hM : 0 < M) (hX : 0 < X) (hC : 0 ≤ C)
    (hspacing : ∀ i, 32 * ((r : ℝ) + 1) * delta ≤ period i)
    (hspeedLength : 32 * ((r : ℝ) + 1) * delta ≤ M * length)
    (hcurvatureLength : ∀ i, C * period i ≤ X * Real.log 2)
    (hfirst : ∀ i, Differentiable ℝ (x i))
    (hsecond : ∀ i, Differentiable ℝ (deriv (x i)))
    (hvalue : ∀ i u, u ∈ Set.Icc a (a + length) → X ≤ x i u)
    (hspeed : ∀ i u, u ∈ Set.Icc a (a + length) → M ≤ deriv (x i) u)
    (hcurvature : ∀ i u, u ∈ Set.Icc a (a + length) →
      |deriv (deriv (x i)) u / (deriv (x i) u) ^ 2| ≤ C / x i u) :
    ∃ u ∈ Set.Icc a (a + length),
      ∀ i (q : ℤ), 2 * delta ≤ |x i u - (offset i + period i * q)| := by
  have hpos : ∀ i u, u ∈ Icc a (a + length) →
      0 < x i u ∧ 0 < deriv (x i) u := by
    intro i u hu
    exact ⟨lt_of_lt_of_le hX (hvalue i u hu), lt_of_lt_of_le hM (hspeed i u hu)⟩
  have hslow : ∀ i, ∀ s ∈ Icc a (a + length), ∀ t ∈ Icc a (a + length),
      |x i s - x i t| ≤ period i → deriv (x i) s ≤ 2 * deriv (x i) t := by
    intro i s hs t ht hst
    exact deriv_le_two_mul_of_curvature_on_Icc hC (hfirst i) (hsecond i)
      (hpos i) (fun u hu => hvalue i u hu) hX
      (fun u hu => hcurvature i u hu) (hcurvatureLength i) hs ht hst
  exact SafeColumns.exists_common_lattice_safe x offset period hlength hdelta hM
    hspacing hspeedLength hfirst hspeed hslow

end Hilbert16.MixedLayers
