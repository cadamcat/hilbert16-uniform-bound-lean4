import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Separation.BackwardWindows
import Hilbert16.Separation.JoinSlopeRatios
import Hilbert16.Separation.SourceWindows
/-!
Second-order dynamics of the outer rate and the outer gap on the real ray:
both vary by bounded factors over short windows, and `e^g/g'` increases
once the gap is large. Source: §3, lines 556–616.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

/-- The second real jet of a smooth real function is its second derivative. -/
theorem realJet_two_ofReal {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) (u : ℝ) :
    realJet 2 (fun v => (h v : ℂ)) u = ((deriv (deriv h) u : ℝ) : ℂ) := by
  have hd : Differentiable ℝ h := hh.differentiable (by simp)
  have hdd : Differentiable ℝ (deriv h) := by
    have := hh.differentiable_iteratedDeriv 1 (by simp)
    simpa [iteratedDeriv_one] using this
  have h1 : deriv (fun v => (h v : ℂ)) = fun v => ((deriv h v : ℝ) : ℂ) :=
    funext fun v => ((hd v).hasDerivAt.ofReal_comp).deriv
  simp only [realJet, Function.iterate_succ, Function.iterate_zero, Function.comp, id]
  rw [h1]
  exact ((hdd u).hasDerivAt.ofReal_comp).deriv

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

theorem rate_eq_deriv (P : FreePath F) (i : Fin m) : P.rate i = deriv (P.referenceLog i) := rfl

/-- The rate changes at most at polynomial-logarithmic multiples of the logarithm. -/
theorem abs_deriv_rate_le (geometry : AngularGeometry P) (i : Fin m)
    (horder : 2 ≤ geometry.jetOrder) {u : ℝ} (hu : geometry.commonStart < u) :
    |deriv (P.rate i) u| ≤ geometry.constant * P.referenceLog i u *
      (1 + Real.log (P.referenceLog i u)) ^ geometry.polylogPower := by
  have h := geometry.reference_jet_bounds true i i 2 u (by norm_num) horder
    (by rw [geometry.common_start]; exact hu)
  rw [realJet_two_ofReal (P.referenceLog_smooth i), Complex.norm_real, Real.norm_eq_abs] at h
  exact h

/-- The gap speed changes at most at polynomial-logarithmic multiples of the gap. -/
theorem abs_deriv_gapSpeed_le (geometry : AngularGeometry P) {i l : Fin m} (hil : i < l)
    (horder : 2 ≤ geometry.jetOrder) {u : ℝ} (hu : geometry.commonStart < u) :
    |deriv (fun v => P.rate i v - P.rate l v) u| ≤
      geometry.constant * (P.referenceLog i u - P.referenceLog l u) *
        (1 + Real.log (P.referenceLog i u - P.referenceLog l u)) ^ geometry.polylogPower := by
  have h := geometry.gap_jet_bounds true i i l 2 u hil (by norm_num) horder
    (by rw [geometry.common_start]; exact hu)
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun v => P.referenceLog i v - P.referenceLog l v) :=
    (P.referenceLog_smooth i).sub (P.referenceLog_smooth l)
  rw [realJet_two_ofReal hsmooth, Complex.norm_real, Real.norm_eq_abs] at h
  have hderiv : deriv (fun v => P.referenceLog i v - P.referenceLog l v) =
      fun v => P.rate i v - P.rate l v := by
    funext v
    exact (((P.referenceLog_smooth i).differentiable (by simp) v).hasDerivAt.sub
      ((P.referenceLog_smooth l).differentiable (by simp) v).hasDerivAt).deriv
  rw [hderiv] at h
  exact h

theorem hasDerivAt_rate (P : FreePath F) (i : Fin m) (u : ℝ) :
    HasDerivAt (P.rate i) (deriv (P.rate i) u) u := by
  have hdd : Differentiable ℝ (deriv (P.referenceLog i)) := by
    have := (P.referenceLog_smooth i).differentiable_iteratedDeriv 1 (by simp)
    simpa [iteratedDeriv_one] using this
  exact (hdd u).hasDerivAt

/-- Over a window the logarithm of a rate moves at most by a polynomial
logarithm of the reference logarithm times the window length. -/
theorem abs_log_rate_sub_le (geometry : AngularGeometry P) (i : Fin m)
    (horder : 2 ≤ geometry.jetOrder) {s u : ℝ} (hs : geometry.commonStart < s) (hsu : s ≤ u) :
    |Real.log (P.rate i u) - Real.log (P.rate i s)| ≤
      geometry.constant ^ 2 * (1 + Real.log (P.referenceLog i u)) ^ geometry.polylogPower *
        (u - s) := by
  have hC := geometry.constant_positive
  have hmono := referenceLog_strictMonoOn geometry i
  have hpos (v : ℝ) (hv : v ∈ Icc s u) : 0 < P.rate i v :=
    rate_pos_of_commonStart_lt geometry i (hs.trans_le hv.1)
  have hderiv (v : ℝ) (hv : v ∈ Icc s u) :
      HasDerivWithinAt (fun w => Real.log (P.rate i w))
        (deriv (P.rate i) v / P.rate i v) (Icc s u) v :=
    ((hasDerivAt_rate P i v).log (hpos v hv).ne').hasDerivWithinAt
  have hbound (v : ℝ) (hv : v ∈ Ico s u) :
      ‖deriv (P.rate i) v / P.rate i v‖ ≤
        geometry.constant ^ 2 * (1 + Real.log (P.referenceLog i u)) ^ geometry.polylogPower := by
    have hv0 : geometry.commonStart < v := hs.trans_le hv.1
    have hd := abs_deriv_rate_le geometry i horder hv0
    have hlow := (geometry.real_rate_bounds true i i v (by rw [geometry.common_start]; exact hv0)).1
    have hf1 := geometry.reference_positive true i i v (by rw [geometry.common_start]; exact hv0)
    have hfle : P.referenceLog i v ≤ P.referenceLog i u :=
      (hmono.monotoneOn hv0 (hs.trans_le hsu) hv.2.le)
    have hlog := Real.log_le_log (by linarith) hfle
    have hlog0 := Real.log_nonneg hf1.le
    have hpow : (1 + Real.log (P.referenceLog i v)) ^ geometry.polylogPower ≤
        (1 + Real.log (P.referenceLog i u)) ^ geometry.polylogPower :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hpos v ⟨hv.1, hv.2.le⟩), div_le_iff₀ (hpos v ⟨hv.1, hv.2.le⟩)]
    have hr : P.referenceLog i v ≤ geometry.constant * P.rate i v := by
      rw [div_le_iff₀ hC] at hlow; linarith
    calc |deriv (P.rate i) v| ≤ geometry.constant * P.referenceLog i v *
          (1 + Real.log (P.referenceLog i v)) ^ geometry.polylogPower := hd
      _ ≤ geometry.constant * (geometry.constant * P.rate i v) *
          (1 + Real.log (P.referenceLog i u)) ^ geometry.polylogPower := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hr hC.le) hpow (pow_nonneg (by linarith) _)
          exact mul_nonneg hC.le (mul_nonneg hC.le (hpos v ⟨hv.1, hv.2.le⟩).le)
      _ = _ := by ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound u ⟨hsu, le_rfl⟩
  rwa [Real.norm_eq_abs] at h

/-- Over a window where the gap is at least one, the logarithm of the gap
speed moves at most by a polynomial logarithm of the gap times the length. -/
theorem abs_log_gapSpeed_sub_le (geometry : AngularGeometry P) {i l : Fin m} (hil : i < l)
    (horder : 2 ≤ geometry.jetOrder) {s u : ℝ} (hs : geometry.commonStart < s) (hsu : s ≤ u)
    (hg1 : 1 ≤ P.referenceLog i s - P.referenceLog l s) :
    |Real.log (P.rate i u - P.rate l u) - Real.log (P.rate i s - P.rate l s)| ≤
      geometry.constant ^ 2 *
        (1 + Real.log (P.referenceLog i u - P.referenceLog l u)) ^ geometry.polylogPower *
          (u - s) := by
  have hC := geometry.constant_positive
  have hgmono := gap_strictMonoOn geometry hil
  have hstart (v : ℝ) (hv : v ∈ Icc s u) : (geometry.room true i).start < v := by
    rw [geometry.common_start]; exact hs.trans_le hv.1
  have hpos (v : ℝ) (hv : v ∈ Icc s u) : 0 < P.rate i v - P.rate l v := by
    have := geometry.real_rate_order true i i l v (hstart v hv) hil
    linarith
  have hgv (v : ℝ) (hv : v ∈ Icc s u) : 1 ≤ P.referenceLog i v - P.referenceLog l v := by
    rcases eq_or_lt_of_le hv.1 with h | h
    · rw [← h]; exact hg1
    · have := hgmono hs (hs.trans h) h
      simp only at this
      linarith
  have hdiff (v : ℝ) : HasDerivAt (fun w => P.rate i w - P.rate l w)
      (deriv (fun w => P.rate i w - P.rate l w) v) v :=
    ((hasDerivAt_rate P i v).sub (hasDerivAt_rate P l v)).differentiableAt.hasDerivAt
  have hderiv (v : ℝ) (hv : v ∈ Icc s u) :
      HasDerivWithinAt (fun w => Real.log (P.rate i w - P.rate l w))
        (deriv (fun w => P.rate i w - P.rate l w) v / (P.rate i v - P.rate l v)) (Icc s u) v :=
    ((hdiff v).log (hpos v hv).ne').hasDerivWithinAt
  have hbound (v : ℝ) (hv : v ∈ Ico s u) :
      ‖deriv (fun w => P.rate i w - P.rate l w) v / (P.rate i v - P.rate l v)‖ ≤
        geometry.constant ^ 2 *
          (1 + Real.log (P.referenceLog i u - P.referenceLog l u)) ^ geometry.polylogPower := by
    have hv' : v ∈ Icc s u := ⟨hv.1, hv.2.le⟩
    have hv0 : geometry.commonStart < v := hs.trans_le hv.1
    have hd := abs_deriv_gapSpeed_le geometry hil horder hv0
    have hlow := (geometry.real_gap_bounds true i i l v (hstart v hv') hil).1
    have hg1v := hgv v hv'
    have hgle : P.referenceLog i v - P.referenceLog l v ≤ P.referenceLog i u - P.referenceLog l u := by
      rcases eq_or_lt_of_le hv.2.le with h | h
      · rw [h]
      · exact (hgmono hv0 (hs.trans_le hsu) h).le
    have hlog := Real.log_le_log (by linarith) hgle
    have hlog0 := Real.log_nonneg hg1v
    have hpow : (1 + Real.log (P.referenceLog i v - P.referenceLog l v)) ^ geometry.polylogPower ≤
        (1 + Real.log (P.referenceLog i u - P.referenceLog l u)) ^ geometry.polylogPower :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hpos v hv'), div_le_iff₀ (hpos v hv')]
    have hr : P.referenceLog i v - P.referenceLog l v ≤
        geometry.constant * (P.rate i v - P.rate l v) := by
      rw [div_le_iff₀ hC] at hlow; linarith
    calc _ ≤ geometry.constant * (P.referenceLog i v - P.referenceLog l v) *
          (1 + Real.log (P.referenceLog i v - P.referenceLog l v)) ^ geometry.polylogPower := hd
      _ ≤ geometry.constant * (geometry.constant * (P.rate i v - P.rate l v)) *
          (1 + Real.log (P.referenceLog i u - P.referenceLog l u)) ^ geometry.polylogPower := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hr hC.le) hpow (pow_nonneg (by linarith) _)
          exact mul_nonneg hC.le (mul_nonneg hC.le (hpos v hv').le)
      _ = _ := by ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound u ⟨hsu, le_rfl⟩
  rwa [Real.norm_eq_abs] at h

/-- Once the gap dominates its polynomial logarithm, `g - log g'` increases. -/
theorem gap_sub_log_speed_le (geometry : AngularGeometry P) {i l : Fin m} (hil : i < l)
    (horder : 2 ≤ geometry.jetOrder) {s u : ℝ} (hs : geometry.commonStart < s) (hsu : s ≤ u)
    (hbig : ∀ v ∈ Icc s u, 1 ≤ P.referenceLog i v - P.referenceLog l v ∧
      geometry.constant ^ 3 *
        (1 + Real.log (P.referenceLog i v - P.referenceLog l v)) ^ geometry.polylogPower ≤
          P.referenceLog i v - P.referenceLog l v) :
    (P.referenceLog i s - P.referenceLog l s) - Real.log (P.rate i s - P.rate l s) ≤
      (P.referenceLog i u - P.referenceLog l u) - Real.log (P.rate i u - P.rate l u) := by
  have hC := geometry.constant_positive
  have hstart (v : ℝ) (hv : v ∈ Icc s u) : (geometry.room true i).start < v := by
    rw [geometry.common_start]; exact hs.trans_le hv.1
  have hpos (v : ℝ) (hv : v ∈ Icc s u) : 0 < P.rate i v - P.rate l v := by
    have := geometry.real_rate_order true i i l v (hstart v hv) hil
    linarith
  have hdiff (v : ℝ) : HasDerivAt (fun w => P.rate i w - P.rate l w)
      (deriv (fun w => P.rate i w - P.rate l w) v) v :=
    ((hasDerivAt_rate P i v).sub (hasDerivAt_rate P l v)).differentiableAt.hasDerivAt
  have hderiv (v : ℝ) (hv : v ∈ Icc s u) :
      HasDerivAt (fun w => (P.referenceLog i w - P.referenceLog l w) -
          Real.log (P.rate i w - P.rate l w))
        ((P.rate i v - P.rate l v) -
          deriv (fun w => P.rate i w - P.rate l w) v / (P.rate i v - P.rate l v)) v :=
    ((hasDerivAt_referenceLog P i v).sub (hasDerivAt_referenceLog P l v)).sub
      ((hdiff v).log (hpos v hv).ne')
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc s u)
    (fun v hv => (hderiv v hv).continuousAt.continuousWithinAt)
    (fun v hv => (hderiv v (interior_subset hv)).differentiableAt.differentiableWithinAt)
    (by
      intro v hv
      have hv' := interior_subset hv
      rw [(hderiv v hv').deriv]
      have hv0 : geometry.commonStart < v := hs.trans_le hv'.1
      have hd := abs_deriv_gapSpeed_le geometry hil horder hv0
      have hlow := (geometry.real_gap_bounds true i i l v (hstart v hv') hil).1
      obtain ⟨hg1, hgbig⟩ := hbig v hv'
      have hp := hpos v hv'
      have hr : P.referenceLog i v - P.referenceLog l v ≤
          geometry.constant * (P.rate i v - P.rate l v) := by
        rw [div_le_iff₀ hC] at hlow; linarith
      have hquot : deriv (fun w => P.rate i w - P.rate l w) v / (P.rate i v - P.rate l v) ≤
          geometry.constant ^ 2 *
            (1 + Real.log (P.referenceLog i v - P.referenceLog l v)) ^ geometry.polylogPower := by
        rw [div_le_iff₀ hp]
        have hlog0 := Real.log_nonneg hg1
        calc deriv (fun w => P.rate i w - P.rate l w) v ≤ |deriv (fun w => P.rate i w - P.rate l w) v| :=
              le_abs_self _
          _ ≤ _ := hd
          _ ≤ geometry.constant * (geometry.constant * (P.rate i v - P.rate l v)) *
              (1 + Real.log (P.referenceLog i v - P.referenceLog l v)) ^ geometry.polylogPower :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hC.le)
                (pow_nonneg (by linarith) _)
          _ = _ := by ring
      have hspeed : geometry.constant ^ 2 *
          (1 + Real.log (P.referenceLog i v - P.referenceLog l v)) ^ geometry.polylogPower ≤
            P.rate i v - P.rate l v := by
        have h1 : geometry.constant ^ 2 *
            (1 + Real.log (P.referenceLog i v - P.referenceLog l v)) ^ geometry.polylogPower ≤
              (P.referenceLog i v - P.referenceLog l v) / geometry.constant := by
          rw [le_div_iff₀ hC]; nlinarith
        exact h1.trans (by rw [div_le_iff₀ hC]; linarith)
      linarith)
  exact hmono ⟨le_rfl, hsu⟩ ⟨hsu, le_rfl⟩ hsu

/-- Under a slope bound on a window, the gap drops at most by the slope times
the drop of the outer logarithm. -/
theorem gap_drop_le_of_slope (geometry : AngularGeometry P) {i l : Fin m}
    {s u R : ℝ} (hs : geometry.commonStart < s) (hsu : s ≤ u)
    (hslope : ∀ v ∈ Icc s u, P.rate i v - P.rate l v ≤ R * P.rate l v) :
    (P.referenceLog i u - P.referenceLog l u) - (P.referenceLog i s - P.referenceLog l s) ≤
      R * (P.referenceLog l u - P.referenceLog l s) := by
  have hderiv (v : ℝ) : HasDerivAt
      (fun w => (P.referenceLog i w - P.referenceLog l w) - R * P.referenceLog l w)
      ((P.rate i v - P.rate l v) - R * P.rate l v) v :=
    ((hasDerivAt_referenceLog P i v).sub (hasDerivAt_referenceLog P l v)).sub
      ((hasDerivAt_referenceLog P l v).const_mul R)
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc s u)
    (fun v _ => (hderiv v).continuousAt.continuousWithinAt)
    (fun v _ => (hderiv v).differentiableAt.differentiableWithinAt)
    (by
      intro v hv
      rw [(hderiv v).deriv]
      linarith [hslope v (interior_subset hv)])
  have := hanti ⟨le_rfl, hsu⟩ ⟨hsu, le_rfl⟩ hsu
  simp only at this
  linarith

/-- A polynomial logarithm, multiplied by its argument, is below a fixed
multiple of `e^{x/2}` for every positive argument. -/
theorem exists_mul_polylog_le_exp_half (N : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x : ℝ, 0 < x → x * |1 + Real.log x| ^ N ≤ K * Real.exp (x / 2) := by
  obtain ⟨T, hT1, hT⟩ := exists_poly_le_exp_half 1 0 (N + 1)
  refine ⟨max (Nat.factorial N * Real.exp 1) (T ^ (N + 1)) + 1, by
    have : (0:ℝ) ≤ max (Nat.factorial N * Real.exp 1) (T ^ (N + 1)) :=
      le_max_of_le_right (pow_nonneg (by linarith) _)
    linarith, ?_⟩
  intro x hx
  set K := max (Nat.factorial N * Real.exp 1) (T ^ (N + 1)) + 1 with hK
  have hexp1 : 1 ≤ Real.exp (x / 2) := Real.one_le_exp (by linarith)
  rcases le_or_gt x 1 with hx1 | hx1
  · -- small arguments: `x |1 + log x|^N ≤ N! e`
    set y := -Real.log x with hy
    have hy0 : 0 ≤ y := by rw [hy]; linarith [Real.log_nonpos hx.le hx1]
    have hxy : x = Real.exp (-y) := by rw [hy, neg_neg, Real.exp_log hx]
    have habs : |1 + Real.log x| ≤ 1 + y := by
      rw [hy]; rw [abs_le]; constructor <;> linarith
    have hpow : |1 + Real.log x| ^ N ≤ (1 + y) ^ N :=
      pow_le_pow_left₀ (abs_nonneg _) habs N
    have hfact := Real.pow_div_factorial_le_exp (1 + y) (by linarith) N
    have hbound : x * (1 + y) ^ N ≤ Nat.factorial N * Real.exp 1 := by
      rw [hxy]
      have hNpos : (0:ℝ) < Nat.factorial N := by exact_mod_cast Nat.factorial_pos N
      rw [div_le_iff₀ hNpos] at hfact
      have : Real.exp (-y) * Real.exp (1 + y) = Real.exp 1 := by rw [← Real.exp_add]; ring_nf
      calc Real.exp (-y) * (1 + y) ^ N ≤ Real.exp (-y) * (Real.exp (1 + y) * Nat.factorial N) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        _ = Nat.factorial N * Real.exp 1 := by rw [← this]; ring
    calc x * |1 + Real.log x| ^ N ≤ x * (1 + y) ^ N := mul_le_mul_of_nonneg_left hpow hx.le
      _ ≤ K := by
          have := le_max_left (Nat.factorial N * Real.exp 1) (T ^ (N + 1)); linarith
      _ ≤ K * Real.exp (x / 2) := by
          have hK0 : 0 ≤ K := by
            have : (0:ℝ) ≤ max (Nat.factorial N * Real.exp 1) (T ^ (N + 1)) :=
              le_max_of_le_right (pow_nonneg (by linarith) _)
            linarith
          nlinarith
  · -- large arguments: `x (1 + log x)^N ≤ x^{N+1}`
    have hlog0 := Real.log_nonneg hx1.le
    have hlogx : 1 + Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx]
    have hpow : x * |1 + Real.log x| ^ N ≤ x ^ (N + 1) := by
      rw [abs_of_nonneg (by linarith), pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hlogx N) hx.le
    rcases le_or_gt T x with hTx | hTx
    · have := hT x hTx
      have hK1 : 1 ≤ K := by
        have : (0:ℝ) ≤ max (Nat.factorial N * Real.exp 1) (T ^ (N + 1)) :=
          le_max_of_le_right (pow_nonneg (by linarith) _)
        linarith
      calc x * |1 + Real.log x| ^ N ≤ x ^ (N + 1) := hpow
        _ ≤ Real.exp (x / 2) := by linarith
        _ ≤ K * Real.exp (x / 2) := by nlinarith [Real.exp_pos (x / 2)]
    · have hxT : x ^ (N + 1) ≤ T ^ (N + 1) := pow_le_pow_left₀ (by linarith) hTx.le _
      calc x * |1 + Real.log x| ^ N ≤ T ^ (N + 1) := hpow.trans hxT
        _ ≤ K := by have := le_max_right (Nat.factorial N * Real.exp 1) (T ^ (N + 1)); linarith
        _ ≤ K * Real.exp (x / 2) := by
            have hK0 : 0 ≤ K := by
              have : (0:ℝ) ≤ max (Nat.factorial N * Real.exp 1) (T ^ (N + 1)) :=
                le_max_of_le_right (pow_nonneg (by linarith) _)
              linarith
            nlinarith

/-- A join gap speed exceeds the outer gap speed by at most a fixed multiple of
`e^{Δ/2}`, where `Δ` is the nonnegative gap from the preceding index. -/
theorem join_speed_le_preceding (geometry : AngularGeometry P) {t q : Fin m} (htq : t ≤ q)
    {K : ℝ} (hK : ∀ x : ℝ, 0 < x → x * |1 + Real.log x| ^ geometry.polylogPower ≤
      K * Real.exp (x / 2)) {u : ℝ} (hu : geometry.commonStart < u)
    (hΔ : t < q → 0 < P.referenceLog t u - P.referenceLog q u) :
    P.rate t u - P.rate q u ≤ geometry.constant * K *
      Real.exp ((P.referenceLog t u - P.referenceLog q u) / 2) := by
  rcases eq_or_lt_of_le htq with h | h
  · subst h
    simp only [sub_self]
    have := geometry.constant_positive
    have hK0 : 0 ≤ K := by
      have h1 := hK 1 one_pos
      simp only [Real.log_one, add_zero, abs_one, one_pow, mul_one] at h1
      have := Real.exp_pos (1 / 2)
      by_contra hneg
      have : K * Real.exp (1 / 2) < 0 := mul_neg_of_neg_of_pos (not_le.mp hneg) this
      linarith
    positivity
  · have hgap := (geometry.real_gap_bounds true t t q u (by rw [geometry.common_start]; exact hu) h).2
    have hpos := hΔ h
    have hle : (1 + Real.log (P.referenceLog t u - P.referenceLog q u)) ^ geometry.polylogPower ≤
        |1 + Real.log (P.referenceLog t u - P.referenceLog q u)| ^ geometry.polylogPower := by
      rw [← abs_pow]; exact le_abs_self _
    calc P.rate t u - P.rate q u ≤ geometry.constant * (P.referenceLog t u - P.referenceLog q u) *
          (1 + Real.log (P.referenceLog t u - P.referenceLog q u)) ^ geometry.polylogPower := hgap
      _ ≤ geometry.constant * ((P.referenceLog t u - P.referenceLog q u) *
          |1 + Real.log (P.referenceLog t u - P.referenceLog q u)| ^ geometry.polylogPower) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hpos.le)
            geometry.constant_positive.le
      _ ≤ geometry.constant * (K * Real.exp ((P.referenceLog t u - P.referenceLog q u) / 2)) :=
          mul_le_mul_of_nonneg_left (hK _ hpos) geometry.constant_positive.le
      _ = _ := by ring

end Hilbert16.Separation

#print axioms Hilbert16.Separation.abs_deriv_gapSpeed_le
#print axioms Hilbert16.Separation.abs_log_rate_sub_le
#print axioms Hilbert16.Separation.abs_log_gapSpeed_sub_le
#print axioms Hilbert16.Separation.gap_sub_log_speed_le
#print axioms Hilbert16.Separation.gap_drop_le_of_slope
#print axioms Hilbert16.Separation.exists_mul_polylog_le_exp_half
