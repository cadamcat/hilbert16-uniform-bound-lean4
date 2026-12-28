import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.ScaleModulus
import Hilbert16.Separation.CutoffLeading
import Hilbert16.Separation.ProxyIdentities
import Hilbert16.Separation.QuadraticBackground
/-!
# Bounded backgrounds on a band room

Within unit vertical distance of the real axis, a band background is its
finite Taylor continuation up to the common error, and the continuation is
bounded by the common bound; so the background is bounded by a constant of
the family. Past a comparison of the band's reference logarithm the room is
within unit vertical distance, and the reference logarithm is at most the
real part of the band scale below its side.
Source: 03-separation.tex:23–34,93–100.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- Past `ρ_j ≥ 5040 c`, below the side, the reference logarithm is at most the
real part of the band scale. -/
theorem belowSide_reference_le_scale {P : FreePath F} (G : AngularGeometry P) {sign : Bool}
    {j : Fin m} {z : ℂ} (hz : z ∈ (G.room sign j).belowSide) {c : ℝ} (hc : G.constant ≤ c)
    (hρ : 5040 * c ≤ P.referenceLog j z.re) :
    P.referenceLog j z.re ≤ ((G.determination sign j).scale j z).re := by
  have hdom : z ∈ (G.room sign j).domain := hz.1
  have hbuf := G.inward_buffer sign j z hdom hz.2
  have hsum : 0 ≤ ∑ i ∈ Finset.univ.filter (j < ·), ((G.determination sign j).scale i z).re :=
    Finset.sum_nonneg fun i hi =>
      (G.scale_re_positive (le_of_lt (Finset.mem_filter.mp hi).2) hdom).le
  have hW : 0 ≤ G.sideWeight * ∑ i ∈ Finset.univ.filter (j < ·),
      ((G.determination sign j).scale i z).re := mul_nonneg G.sideWeight_positive.le hsum
  set f := P.referenceLog j z.re with hfdef
  have hf1 : 1 < f := G.reference_positive sign j j z.re hdom.1
  have hf0 : 0 < f := lt_trans zero_lt_one hf1
  have hc0 := G.constant_positive
  have hcpos : 0 < c := lt_of_lt_of_le hc0 hc
  have hrpow : Real.rpow f (G.sidePower + 1) ≤ f ^ 5 := by
    have h5 : Real.rpow f (5 : ℝ) = f ^ 5 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num]
      exact Real.rpow_natCast f 5
    rw [← h5]
    exact Real.rpow_le_rpow_of_exponent_le hf1.le (by linarith [G.sidePower_upper])
  have hrpow_pos : 0 < Real.rpow f (G.sidePower + 1) := Real.rpow_pos_of_pos hf0 _
  have hmain : P.scale j z.re / (G.constant * Real.rpow f (G.sidePower + 1)) ≤
      ((G.determination sign j).scale j z).re := by linarith
  have hscale : P.scale j z.re = Real.exp f := rfl
  have hexp7 : f ^ 7 / 5040 ≤ Real.exp f := by
    have := Real.pow_div_factorial_le_exp f hf0.le 7
    simpa [Nat.factorial] using this
  have hf5 : 0 < f ^ 5 := by positivity
  have hcf : c * f ^ 6 ≤ f ^ 7 / 5040 := by
    have : f ^ 7 / 5040 = (f / 5040) * f ^ 6 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by rw [le_div_iff₀ (by norm_num)]; linarith) (by positivity)
  calc f = (c * f ^ 6) / (c * f ^ 5) := by field_simp
    _ ≤ Real.exp f / (c * f ^ 5) :=
        div_le_div_of_nonneg_right (hcf.trans hexp7) (by positivity)
    _ ≤ Real.exp f / (G.constant * Real.rpow f (G.sidePower + 1)) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (mul_pos hc0 hrpow_pos)
          (mul_le_mul hc hrpow hrpow_pos.le hcpos.le)
    _ ≤ _ := by rw [← hscale]; exact hmain

/-- Past `ρ_j ≥ c²`, a point of the room is within unit vertical distance. -/
theorem room_im_le_one {P : FreePath F} (G : AngularGeometry P) {sign : Bool} {j : Fin m}
    {z : ℂ} (hz : z ∈ (G.room sign j).domain) {c : ℝ} (hc : G.constant ≤ c)
    (hρ : c ^ 2 ≤ P.referenceLog j z.re) : |z.im| ≤ 1 := by
  have hc0 := G.constant_positive
  have hcpos : 0 < c := lt_of_lt_of_le hc0 hc
  have hw := G.angular_width sign j z hz
  have hrate := (G.real_rate_bounds sign j j z.re hz.1).1
  have hrpos := G.rates_positive sign j z.re hz.1
  have hcc : G.constant ≤ P.rate j z.re := by
    have h1 : G.constant * G.constant ≤ P.referenceLog j z.re := by
      calc G.constant * G.constant ≤ c * c := mul_le_mul hc hc hc0.le hcpos.le
        _ = c ^ 2 := by ring
        _ ≤ _ := hρ
    rw [div_le_iff₀ hc0] at hrate
    nlinarith
  calc |z.im| ≤ G.constant / P.rate j z.re := hw
    _ ≤ G.constant / G.constant := div_le_div_of_nonneg_left hc0.le hc0 hcc
    _ = 1 := div_self hc0.ne'

/-- Within unit vertical distance, a band background is bounded by
`(N + 2)` times the common bound, `N` the Taylor order. -/
theorem norm_band_background_le (A : ControlledPacketTests F b R ι) (i : ι) (sign : Bool)
    (j r : Fin m) {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).domain) (hv : |z.im| ≤ 1) :
    ‖((A.test i).geometry.determination sign j).background z r‖ ≤
      (R.taylorOrder + 2 : ℝ) * A.commonBound := by
  have hu : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hz.1
  have hA := A.commonBound_positive
  let reference : ℝ → ℂ := fun u => ((A.test i).path.referenceBackground u r : ℂ)
  have href : (A.backgroundControl i sign j r).reference = reference := by
    funext u
    exact A.background_reference i sign j r u
  have hjet (h : ℕ) (hh : h ≤ R.taylorOrder) : ‖realJet h reference z.re‖ ≤ A.commonBound := by
    rw [← href]
    exact Separation.controlled_background_reference_jet_bound A i sign j r (by omega) hu
  have hbg := Separation.norm_band_background_sub_realTaylor (A := A) i sign j r hz
  have hpow : |z.im| ^ (R.taylorOrder + 1) ≤ 1 := pow_le_one₀ (abs_nonneg _) hv
  have htaylor : ‖realTaylor R.taylorOrder reference z.re z.im‖ ≤
      (R.taylorOrder + 1 : ℝ) * A.commonBound := by
    unfold realTaylor
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ h ∈ Finset.range (R.taylorOrder + 1),
        ‖(Complex.I * (z.im : ℂ)) ^ h / (h.factorial : ℂ) * realJet h reference z.re‖ ≤
          A.commonBound := by
      intro h hh
      have hh' : h ≤ R.taylorOrder := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
      rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_natCast]
      have h1 : |z.im| ^ h ≤ 1 := pow_le_one₀ (abs_nonneg _) hv
      have h2 : (1 : ℝ) ≤ h.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero h)
      have h3 : |z.im| ^ h / (h.factorial : ℝ) ≤ 1 :=
        (div_le_one (by linarith)).mpr (h1.trans h2)
      calc |z.im| ^ h / (h.factorial : ℝ) * ‖realJet h reference z.re‖
          ≤ 1 * A.commonBound := mul_le_mul h3 (hjet h hh') (norm_nonneg _) zero_le_one
        _ = A.commonBound := one_mul _
    refine (Finset.sum_le_sum hterm).trans ?_
    simp
  calc ‖((A.test i).geometry.determination sign j).background z r‖
      ≤ ‖((A.test i).geometry.determination sign j).background z r -
          realTaylor R.taylorOrder reference z.re z.im‖ +
        ‖realTaylor R.taylorOrder reference z.re z.im‖ := norm_le_norm_sub_add _ _
    _ ≤ A.commonBound * 1 + (R.taylorOrder + 1 : ℝ) * A.commonBound :=
        add_le_add (hbg.trans (mul_le_mul_of_nonneg_left hpow hA.le)) htaylor
    _ = (R.taylorOrder + 2 : ℝ) * A.commonBound := by ring

#print axioms norm_band_background_le

/-- On a whole band room the imaginary part is at most the square of the
geometry constant: the angular width is at most the constant over the rate,
and the rate is at least the reference logarithm over the constant, which
exceeds one. -/
theorem room_im_le_sq {P : FreePath F} (G : AngularGeometry P) {sign : Bool} {j : Fin m}
    {z : ℂ} (hz : z ∈ (G.room sign j).domain) : |z.im| ≤ G.constant ^ 2 := by
  have hc0 := G.constant_positive
  have hw := G.angular_width sign j z hz
  have hrate := (G.real_rate_bounds sign j j z.re hz.1).1
  have hrpos := G.rates_positive sign j z.re hz.1
  have hlog := G.reference_positive sign j j z.re hz.1
  have hcc : 1 / G.constant ≤ P.rate j z.re := by
    rw [div_le_iff₀ hc0] at hrate
    rw [div_le_iff₀ hc0]
    linarith
  calc |z.im| ≤ G.constant / P.rate j z.re := hw
    _ ≤ G.constant / (1 / G.constant) := div_le_div_of_nonneg_left hc0.le (by positivity) hcc
    _ = G.constant ^ 2 := by field_simp

/-- On a whole band room, a band background is bounded by a constant of the
family: `(N + 2)` times the common bound times `(1 + c²)^(N + 1)`, `c` the
common bound and `N` the Taylor order. -/
theorem norm_band_background_le_room (A : ControlledPacketTests F b R ι) (i : ι) (sign : Bool)
    (j r : Fin m) {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).domain) :
    ‖((A.test i).geometry.determination sign j).background z r‖ ≤
      (R.taylorOrder + 2 : ℝ) * A.commonBound * (1 + A.commonBound ^ 2) ^ (R.taylorOrder + 1) := by
  have hu : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hz.1
  have hA := A.commonBound_positive
  set M : ℝ := 1 + A.commonBound ^ 2 with hM
  have hM1 : 1 ≤ M := by nlinarith
  have hv : |z.im| ≤ M := by
    have h1 := room_im_le_sq (A.test i).geometry hz
    have h2 := A.geometry_bound i
    have h3 : (A.test i).geometry.constant ^ 2 ≤ A.commonBound ^ 2 :=
      pow_le_pow_left₀ (A.test i).geometry.constant_positive.le h2 2
    linarith
  let reference : ℝ → ℂ := fun u => ((A.test i).path.referenceBackground u r : ℂ)
  have href : (A.backgroundControl i sign j r).reference = reference := by
    funext u
    exact A.background_reference i sign j r u
  have hjet (h : ℕ) (hh : h ≤ R.taylorOrder) : ‖realJet h reference z.re‖ ≤ A.commonBound := by
    rw [← href]
    exact Separation.controlled_background_reference_jet_bound A i sign j r (by omega) hu
  have hbg := Separation.norm_band_background_sub_realTaylor (A := A) i sign j r hz
  have hpowM : ∀ h ≤ R.taylorOrder + 1, |z.im| ^ h ≤ M ^ (R.taylorOrder + 1) := fun h hh =>
    (pow_le_pow_left₀ (abs_nonneg _) hv h).trans (pow_le_pow_right₀ hM1 hh)
  have htaylor : ‖realTaylor R.taylorOrder reference z.re z.im‖ ≤
      (R.taylorOrder + 1 : ℝ) * (A.commonBound * M ^ (R.taylorOrder + 1)) := by
    unfold realTaylor
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ h ∈ Finset.range (R.taylorOrder + 1),
        ‖(Complex.I * (z.im : ℂ)) ^ h / (h.factorial : ℂ) * realJet h reference z.re‖ ≤
          A.commonBound * M ^ (R.taylorOrder + 1) := by
      intro h hh
      have hh' : h ≤ R.taylorOrder := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
      rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_natCast]
      have h1 := hpowM h (by omega)
      have h2 : (1 : ℝ) ≤ h.factorial := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero h)
      have h3 : |z.im| ^ h / (h.factorial : ℝ) ≤ M ^ (R.taylorOrder + 1) :=
        (div_le_self (by positivity) h2).trans h1
      calc |z.im| ^ h / (h.factorial : ℝ) * ‖realJet h reference z.re‖
          ≤ M ^ (R.taylorOrder + 1) * A.commonBound :=
            mul_le_mul h3 (hjet h hh') (norm_nonneg _) (by positivity)
        _ = A.commonBound * M ^ (R.taylorOrder + 1) := mul_comm _ _
    refine (Finset.sum_le_sum hterm).trans ?_
    simp
  have hrem : A.commonBound * |z.im| ^ (R.taylorOrder + 1) ≤
      A.commonBound * M ^ (R.taylorOrder + 1) :=
    mul_le_mul_of_nonneg_left (hpowM _ le_rfl) hA.le
  calc ‖((A.test i).geometry.determination sign j).background z r‖
      ≤ ‖((A.test i).geometry.determination sign j).background z r -
          realTaylor R.taylorOrder reference z.re z.im‖ +
        ‖realTaylor R.taylorOrder reference z.re z.im‖ := norm_le_norm_sub_add _ _
    _ ≤ A.commonBound * M ^ (R.taylorOrder + 1) +
        (R.taylorOrder + 1 : ℝ) * (A.commonBound * M ^ (R.taylorOrder + 1)) :=
        add_le_add (hbg.trans hrem) htaylor
    _ = (R.taylorOrder + 2 : ℝ) * A.commonBound * M ^ (R.taylorOrder + 1) := by ring

#print axioms norm_band_background_le_room

end Hilbert16.ExponentialMonomial
