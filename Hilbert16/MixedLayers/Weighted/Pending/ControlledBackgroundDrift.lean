import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Vertical drift of the band backgrounds of a controlled family -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint

private lemma factorial_two_pow_pred_le (h : ℕ) (hh : 1 ≤ h) :
    2 ^ (h - 1) ≤ h.factorial := by
  have hfac := Nat.factorial_mul_pow_le_factorial (m := 1) (n := h - 1)
  have heq : 1 + (h - 1) = h := by omega
  rw [heq, Nat.factorial_one] at hfac
  simpa using hfac

private lemma sum_geometric_two_positive_le_one (N : ℕ) :
    (∑ h ∈ (Finset.range (N + 1)).filter (fun h => 1 ≤ h),
      (1 / (2 : ℝ)) ^ h) ≤ 1 := by
  let s := Finset.range (N + 1)
  have hnot : s.filter (fun h => ¬ 1 ≤ h) = {0} := by
    ext h
    simp only [s, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    omega
  have hsplit :
      (∑ h ∈ s.filter (fun h => 1 ≤ h), (1 / (2 : ℝ)) ^ h) + 1 =
        ∑ h ∈ s, (1 / (2 : ℝ)) ^ h := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun h => 1 ≤ h), hnot]
    simp [s]
  have hfull : (∑ h ∈ s, (1 / (2 : ℝ)) ^ h) ≤ 2 := by
    simpa [s] using sum_geometric_two_le (N + 1)
  linarith

private lemma norm_realTaylor_sub_real_le {N : ℕ} {reference : ℝ → ℂ}
    {u v C : ℝ} (hv : |v| ≤ 1) (hC : 0 ≤ C)
    (hjet : ∀ h, h ≤ N → ‖realJet h reference u‖ ≤ C) :
    ‖realTaylor N reference u v - reference u‖ ≤ 2 * C * |v| := by
  let term : ℕ → ℂ := fun h =>
    (Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * realJet h reference u
  let s := (Finset.range (N + 1)).filter (fun h => 1 ≤ h)
  have hnot : (Finset.range (N + 1)).filter (fun h => ¬ 1 ≤ h) = {0} := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    omega
  have hpoly : realTaylor N reference u v - reference u = ∑ h ∈ s, term h := by
    unfold realTaylor
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) (fun h => 1 ≤ h), hnot]
    simp [s, term, realJet]
  have hgeom := sum_geometric_two_positive_le_one N
  have hterm : ∀ h ∈ s, ‖term h‖ ≤ 2 * C * |v| * (1 / (2 : ℝ)) ^ h := by
    intro h hh
    have hh' : 1 ≤ h := (Finset.mem_filter.mp hh).2
    have hfac : (2 : ℝ) ^ (h - 1) ≤ (h.factorial : ℝ) := by
      exact_mod_cast factorial_two_pow_pred_le h hh'
    have hinv : (1 : ℝ) / (h.factorial : ℝ) ≤ 2 * (1 / (2 : ℝ)) ^ h := by
      calc
        1 / (h.factorial : ℝ) ≤ 1 / (2 : ℝ) ^ (h - 1) :=
          one_div_le_one_div_of_le (by positivity) hfac
        _ = 2 * (1 / (2 : ℝ)) ^ h := by
          have hiden (q : ℕ) : (1 : ℝ) / (2 : ℝ) ^ q =
              2 * (1 / (2 : ℝ)) ^ (q + 1) := by
            rw [one_div_pow, pow_succ]
            norm_num
            ring
          calc
            1 / (2 : ℝ) ^ (h - 1) = 2 * (1 / (2 : ℝ)) ^ ((h - 1) + 1) := hiden _
            _ = 2 * (1 / (2 : ℝ)) ^ h := by rw [Nat.sub_add_cancel hh']
    have hvpow : |v| ^ h ≤ |v| := by
      rw [show h = h - 1 + 1 by omega, pow_succ]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (pow_le_one₀ (abs_nonneg v) hv (n := h - 1)) (abs_nonneg v)
    have hcoeff : |v| ^ h / (h.factorial : ℝ) ≤
        |v| * (2 * (1 / (2 : ℝ)) ^ h) := by
      calc
        |v| ^ h / (h.factorial : ℝ) ≤ |v| / (h.factorial : ℝ) :=
          div_le_div_of_nonneg_right hvpow (by positivity)
        _ = |v| * (1 / (h.factorial : ℝ)) := by ring
        _ ≤ |v| * (2 * (1 / (2 : ℝ)) ^ h) :=
          mul_le_mul_of_nonneg_left hinv (abs_nonneg v)
    have hnorm : ‖term h‖ =
        (|v| ^ h / (h.factorial : ℝ)) * ‖realJet h reference u‖ := by
      simp [term, norm_mul, norm_div, norm_pow, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_natCast]
    have hj := hjet h (by
      have hhmem := Finset.mem_filter.mp hh
      have hhN := Finset.mem_range.mp hhmem.1
      omega)
    calc
      ‖term h‖ = (|v| ^ h / (h.factorial : ℝ)) * ‖realJet h reference u‖ := hnorm
      _ ≤ (|v| * (2 * (1 / (2 : ℝ)) ^ h)) * C :=
        mul_le_mul hcoeff hj (norm_nonneg _) (by positivity)
      _ = 2 * C * |v| * (1 / (2 : ℝ)) ^ h := by ring
  calc
    ‖realTaylor N reference u v - reference u‖ = ‖∑ h ∈ s, term h‖ := by rw [hpoly]
    _ ≤ ∑ h ∈ s, ‖term h‖ := norm_sum_le _ _
    _ ≤ ∑ h ∈ s, 2 * C * |v| * (1 / (2 : ℝ)) ^ h :=
      Finset.sum_le_sum fun h hh => hterm h hh
    _ = (2 * C * |v|) * ∑ h ∈ s, (1 / (2 : ℝ)) ^ h := by
      rw [← Finset.mul_sum]
    _ ≤ (2 * C * |v|) * 1 :=
      mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 2 * C * |v| := by ring

private lemma norm_realTaylor_sub_real_le_count {N : ℕ} {reference : ℝ → ℂ}
    {u v C : ℝ} (hv : |v| ≤ 1) (hC : 0 ≤ C)
    (hjet : ∀ h, h ≤ N → ‖realJet h reference u‖ ≤ C) :
    ‖realTaylor N reference u v - reference u‖ ≤ (N : ℝ) * C * |v| := by
  let term : ℕ → ℂ := fun h =>
    (Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * realJet h reference u
  let s := (Finset.range (N + 1)).filter (fun h => 1 ≤ h)
  have hnot : (Finset.range (N + 1)).filter (fun h => ¬ 1 ≤ h) = {0} := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    omega
  have hpoly : realTaylor N reference u v - reference u = ∑ h ∈ s, term h := by
    unfold realTaylor
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) (fun h => 1 ≤ h), hnot]
    simp [s, term, realJet]
  have hterm : ∀ h ∈ s, ‖term h‖ ≤ C * |v| := by
    intro h hh
    have hh' : 1 ≤ h := (Finset.mem_filter.mp hh).2
    have hfac1 : (1 : ℝ) ≤ (h.factorial : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero h)
    have hvpow : |v| ^ h ≤ |v| := by
      rw [show h = h - 1 + 1 by omega, pow_succ]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (pow_le_one₀ (abs_nonneg v) hv (n := h - 1)) (abs_nonneg v)
    have hcoeff : |v| ^ h / (h.factorial : ℝ) ≤ |v| ^ h :=
      div_le_self (pow_nonneg (abs_nonneg v) h) hfac1
    have hnorm : ‖term h‖ =
        (|v| ^ h / (h.factorial : ℝ)) * ‖realJet h reference u‖ := by
      simp [term, norm_mul, norm_div, norm_pow, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_natCast]
    have hj := hjet h (by
      have hhmem := Finset.mem_filter.mp hh
      have hhN := Finset.mem_range.mp hhmem.1
      omega)
    calc
      ‖term h‖ = (|v| ^ h / (h.factorial : ℝ)) * ‖realJet h reference u‖ := hnorm
      _ ≤ |v| ^ h * ‖realJet h reference u‖ :=
        mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
      _ ≤ |v| ^ h * C := mul_le_mul_of_nonneg_left hj (pow_nonneg (abs_nonneg v) h)
      _ ≤ |v| * C := mul_le_mul_of_nonneg_right hvpow hC
      _ = C * |v| := by ring
  have hcard : s.card ≤ N := by
    have hsub : s ⊆ Finset.range (N + 1) := Finset.filter_subset _ _
    have h0 : 0 ∉ s := by simp [s]
    have hsub' : s ⊆ (Finset.range (N + 1)).erase 0 := by
      intro h hh
      exact Finset.mem_erase.mpr ⟨fun h0h => h0 (h0h ▸ hh), hsub hh⟩
    calc
      s.card ≤ ((Finset.range (N + 1)).erase 0).card := Finset.card_le_card hsub'
      _ = (Finset.range (N + 1)).card - 1 :=
        Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.succ_pos N))
      _ = N := by rw [Finset.card_range]; omega
  calc
    ‖realTaylor N reference u v - reference u‖ = ‖∑ h ∈ s, term h‖ := by rw [hpoly]
    _ ≤ ∑ h ∈ s, ‖term h‖ := norm_sum_le _ _
    _ ≤ ∑ h ∈ s, C * |v| := Finset.sum_le_sum fun h hh => hterm h hh
    _ = (s.card : ℝ) * (C * |v|) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * (C * |v|) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = (N : ℝ) * C * |v| := by ring

/-- The band backgrounds of a controlled family stay within a linear multiple of the height of the real
reference background at the real part, at heights at most one, with the factor three or the Taylor
order plus one (the Taylor comparison of the background controls at order zero, with the common jet
bound).
Source: `04-calculus.tex:46–70`; `02-flags.tex:352–364`; `08-mixed.tex:129–140`. -/
theorem controlled_background_drift
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) (i : ι) (sign : Bool) (band : Fin m)
    (z : ℂ) (room : z ∈ ((T.test i).geometry.room sign band).domain)
    (hf : (T.test i).workingAnchor - R.backstep ≤ z.re)
    (height : |z.im| ≤ 1) (l : Fin m) :
    ‖((T.test i).geometry.determination sign band).background z l -
        ((T.test i).path.referenceBackground z.re l : ℂ)‖ ≤ 3 * T.commonBound * |z.im| ∧
      ‖((T.test i).geometry.determination sign band).background z l -
        ((T.test i).path.referenceBackground z.re l : ℂ)‖ ≤
        ((R.taylorOrder : ℝ) + 1) * T.commonBound * |z.im| := by
  let B := T.backgroundControl i sign band l
  have hdomain : z ∈ B.domain := T.background_domain i sign band l ⟨room, hf⟩
  have hz : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
    rw [mul_comm]
    exact Complex.re_add_im z
  have hline : (z.re : ℂ) + Complex.I * (z.im : ℂ) ∈ B.domain := by
    simpa [hz] using hdomain
  have hjet : ∀ h, h ≤ R.taylorOrder → ‖realJet h B.reference z.re‖ ≤ T.commonBound := by
    intro h hh
    exact (B.real_jet_bound h (by omega) z.re ⟨z.im, by simpa [hz] using hdomain⟩).trans
      (T.background_bound i sign band l)
  have hcomparison :
      ‖B.value z - realTaylor R.taylorOrder B.reference z.re z.im‖ ≤
        B.constant * |z.im| ^ (R.taylorOrder + 1) := by
    simpa [realJet, hz] using B.comparison 0 (by omega) z.re z.im hline
  have hconstant : B.constant ≤ T.commonBound := T.background_bound i sign band l
  have hvalue : B.value z = ((T.test i).geometry.determination sign band).background z l :=
    T.background_value i sign band l room
  have hreference : B.reference z.re = ((T.test i).path.referenceBackground z.re l : ℂ) :=
    T.background_reference i sign band l z.re
  have hC : 0 ≤ T.commonBound := T.commonBound_positive.le
  have hpow : |z.im| ^ (R.taylorOrder + 1) ≤ |z.im| := by
    rw [pow_succ]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (pow_le_one₀ (abs_nonneg z.im) height (n := R.taylorOrder)) (abs_nonneg z.im)
  have hbound : B.constant * |z.im| ^ (R.taylorOrder + 1) ≤ T.commonBound * |z.im| := by
    calc
      B.constant * |z.im| ^ (R.taylorOrder + 1) ≤
          T.commonBound * |z.im| ^ (R.taylorOrder + 1) :=
        mul_le_mul_of_nonneg_right hconstant (pow_nonneg (abs_nonneg z.im) _)
      _ ≤ T.commonBound * |z.im| := mul_le_mul_of_nonneg_left hpow hC
  have hgeom := norm_realTaylor_sub_real_le (N := R.taylorOrder) height hC hjet
  have hcount := norm_realTaylor_sub_real_le_count (N := R.taylorOrder) height hC hjet
  have hsplit : B.value z - B.reference z.re =
      (B.value z - realTaylor R.taylorOrder B.reference z.re z.im) +
        (realTaylor R.taylorOrder B.reference z.re z.im - B.reference z.re) := by ring
  have hfirst : ‖B.value z - B.reference z.re‖ ≤ 3 * T.commonBound * |z.im| := by
    calc
      ‖B.value z - B.reference z.re‖ ≤
          B.constant * |z.im| ^ (R.taylorOrder + 1) +
            2 * T.commonBound * |z.im| := by
        rw [hsplit]
        exact (norm_add_le _ _).trans (add_le_add hcomparison hgeom)
      _ ≤ T.commonBound * |z.im| + 2 * T.commonBound * |z.im| := by linarith
      _ = 3 * T.commonBound * |z.im| := by ring
  have hsecond : ‖B.value z - B.reference z.re‖ ≤
      ((R.taylorOrder : ℝ) + 1) * T.commonBound * |z.im| := by
    calc
      ‖B.value z - B.reference z.re‖ ≤
          B.constant * |z.im| ^ (R.taylorOrder + 1) +
            (R.taylorOrder : ℝ) * T.commonBound * |z.im| := by
        rw [hsplit]
        exact (norm_add_le _ _).trans (add_le_add hcomparison hcount)
      _ ≤ T.commonBound * |z.im| + (R.taylorOrder : ℝ) * T.commonBound * |z.im| := by
        linarith
      _ = ((R.taylorOrder : ℝ) + 1) * T.commonBound * |z.im| := by ring
  rw [show ((T.test i).geometry.determination sign band).background z l = B.value z from
        hvalue.symm,
      show ((T.test i).path.referenceBackground z.re l : ℂ) = B.reference z.re from
        hreference.symm]
  exact ⟨hfirst, hsecond⟩

end Hilbert16.MixedLayers
