import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.Pending.InnerGoodBandPiece
import Hilbert16.Separation.Pending.InnerGoodImBound
import Hilbert16.Separation.Pending.InnerGoodProxyDomain
/-!
# The barrier angle at an inner level

On the closed level-`q` good-contour domain far out, the holomorphic proxy
logarithm `log Ẑ_q` has imaginary part in `(-π/2, π/2)` with a margin that
absorbs a small tilt `e^{a₀ s}`. The proxy logarithm differs from the band
logarithm by `O(e^{-f_q})`, because `Ẑ_q = Z_q + o(1)` and `|Z_q| ≍ e^{f_q}`.
The band angle is controlled by the good-contour equation and the vertical
monotonicity of the phase in band `q`, and on an inner band `j < q` by the
collar bound of band `j` and the angular gap `Im (L_j - L_q) ≈ v (Λ_j - Λ_q)`.
Source: 03-separation.tex:412–413, 462–472; 02-flags.tex:581–597.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

section Elementary

theorem lateralSign_mul_self (sign : Bool) : lateralSign sign * lateralSign sign = 1 := by
  cases sign <;> simp [lateralSign]

theorem abs_lateralSign (sign : Bool) : |lateralSign sign| = 1 := by
  cases sign <;> simp [lateralSign]

theorem im_eq_lateralSign_mul_signedHeight (sign : Bool) (z : ℂ) :
    z.im = lateralSign sign * signedHeight sign z := by
  cases sign <;> simp [signedHeight, lateralSign]

theorem abs_im_eq_signedHeight {sign : Bool} {z : ℂ} (h : 0 ≤ signedHeight sign z) :
    |z.im| = signedHeight sign z := by
  rw [im_eq_lateralSign_mul_signedHeight sign z, abs_mul, abs_lateralSign, one_mul,
    abs_of_nonneg h]

/-- A tilt by at most half of the angular margin keeps half of the cosine. -/
theorem cos_half_le_cos_add {θ δ : ℝ} (hθ : |θ| < Real.pi / 2)
    (hδ : |δ| ≤ (Real.pi / 2 - |θ|) / 2) : Real.cos θ / 2 ≤ Real.cos (θ + δ) := by
  set φ := Real.pi / 2 - |θ| with hφ
  have hφpos : 0 < φ := by linarith
  have hθ0 : 0 ≤ |θ| := abs_nonneg θ
  have hδ0 : 0 ≤ |δ| := abs_nonneg δ
  have hpi := Real.pi_pos
  have h1 : Real.cos (|θ| + |δ|) ≤ Real.cos (θ + δ) := by
    rw [← Real.cos_abs (θ + δ)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (abs_add_le θ δ)
  have h2 : Real.cos (|θ| + |δ|) = Real.sin (φ - |δ|) := by
    rw [← Real.sin_pi_div_two_sub]
    congr 1
    rw [hφ]
    ring
  have h3 : Real.sin (φ / 2) ≤ Real.sin (φ - |δ|) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have h4 : Real.cos θ = Real.sin φ := by
    rw [← Real.cos_abs θ, hφ, Real.sin_pi_div_two_sub]
  have h5 : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
    rw [← Real.sin_two_mul]
    congr 1
    ring
  have h6 : 0 ≤ Real.sin (φ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h7 : Real.cos (φ / 2) ≤ 1 := Real.cos_le_one _
  have h8 : Real.sin φ ≤ 2 * Real.sin (φ / 2) := by
    rw [h5]
    nlinarith
  rw [h4]
  linarith

/-- A polynomial in `1 + y` is eventually below `e^y`. -/
theorem eventually_mul_one_add_pow_le_exp (K : ℝ) (N : ℕ) :
    ∀ᶠ y : ℝ in atTop, K * (1 + y) ^ N ≤ Real.exp y := by
  have h1 : Tendsto (fun y : ℝ => (1 + y) ^ N * Real.exp (-(1 + y))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp
      (tendsto_atTop_add_const_left _ 1 tendsto_id)
  have h2 := h1.const_mul (|K| * Real.exp 1 + 1)
  rw [mul_zero] at h2
  filter_upwards [h2.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 0]
    with y hy hy0
  have hpos : 0 ≤ (1 + y) ^ N := by positivity
  have e1 : Real.exp (-(1 + y)) = Real.exp (-1) * Real.exp (-y) := by
    rw [← Real.exp_add]
    ring_nf
  have hexp : 0 < Real.exp y := Real.exp_pos y
  have key : (|K| * Real.exp 1 + 1) * ((1 + y) ^ N * Real.exp (-1)) ≤ Real.exp y := by
    have := hy
    rw [e1] at this
    have h3 : Real.exp (-y) = (Real.exp y)⁻¹ := Real.exp_neg y
    rw [h3] at this
    have := mul_le_mul_of_nonneg_right this.le hexp.le
    rw [show (|K| * Real.exp 1 + 1) *
        ((1 + y) ^ N * (Real.exp (-1) * (Real.exp y)⁻¹)) * Real.exp y =
        (|K| * Real.exp 1 + 1) * ((1 + y) ^ N * Real.exp (-1)) by field_simp] at this
    linarith
  have h4 : K * (1 + y) ^ N ≤ |K| * (1 + y) ^ N :=
    mul_le_mul_of_nonneg_right (le_abs_self K) hpos
  have h5 : |K| * (1 + y) ^ N =
      (|K| * Real.exp 1) * ((1 + y) ^ N * Real.exp (-1)) := by
    rw [show |K| * Real.exp 1 * ((1 + y) ^ N * Real.exp (-1)) =
      |K| * (1 + y) ^ N * (Real.exp 1 * Real.exp (-1)) by ring,
      ← Real.exp_add]
    simp
  have h6 : (|K| * Real.exp 1) * ((1 + y) ^ N * Real.exp (-1)) ≤
      (|K| * Real.exp 1 + 1) * ((1 + y) ^ N * Real.exp (-1)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- Two logarithms whose exponentials are close in absolute terms differ by
at most `e^{-Re b}`, once both differences are at most one half. -/
theorem norm_sub_le_exp_neg_re {a b : ℂ} (hab : ‖a - b‖ ≤ 1 / 2)
    (hexp : ‖Complex.exp a - Complex.exp b‖ ≤ 1 / 2) :
    ‖a - b‖ ≤ Real.exp (-b.re) := by
  set w := a - b with hw
  have ha : a = b + w := by rw [hw]; ring
  have hfac : Complex.exp a - Complex.exp b = Complex.exp b * (Complex.exp w - 1) := by
    rw [ha, Complex.exp_add]
    ring
  have hnorm : ‖Complex.exp a - Complex.exp b‖ = Real.exp b.re * ‖Complex.exp w - 1‖ := by
    rw [hfac, norm_mul, Complex.norm_exp]
  have hexpPos : 0 < Real.exp b.re := Real.exp_pos _
  have hsmall : ‖Complex.exp w - 1‖ ≤ Real.exp (-b.re) / 2 := by
    have h1 : ‖Complex.exp w - 1‖ =
        (Real.exp b.re * ‖Complex.exp w - 1‖) * Real.exp (-b.re) := by
      rw [mul_comm (Real.exp b.re), mul_assoc, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, mul_one]
    rw [h1]
    have h2 : Real.exp b.re * ‖Complex.exp w - 1‖ ≤ 1 / 2 := hnorm ▸ hexp
    have hpos := (Real.exp_pos (-b.re)).le
    nlinarith
  have hw1 : ‖w‖ ≤ 1 := by linarith
  have hquad := Complex.norm_exp_sub_one_sub_id_le hw1
  have hsq : ‖w‖ ^ 2 ≤ ‖w‖ / 2 := by
    have h0 := norm_nonneg w
    nlinarith
  have htri : ‖w‖ ≤ ‖Complex.exp w - 1‖ + ‖Complex.exp w - 1 - w‖ := by
    have : w = (Complex.exp w - 1) - (Complex.exp w - 1 - w) := by ring
    calc ‖w‖ = ‖(Complex.exp w - 1) - (Complex.exp w - 1 - w)‖ := by rw [← this]
      _ ≤ ‖Complex.exp w - 1‖ + ‖Complex.exp w - 1 - w‖ := norm_sub_le _ _
  linarith

end Elementary

section Phase

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The vertical phase grows at most at the rate `(1 + error) Λ_l`. -/
theorem signedPhase_increment_le (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {u : ℝ} (hu : (geometry.room sign j).start < u) (hjl : j ≤ l)
    {t₁ t₂ : ℝ} (h₁ : (geometry.room sign j).lower u < t₁) (h₁₂ : t₁ ≤ t₂)
    (h₂ : t₂ < (geometry.room sign j).upper u) :
    signedPhase geometry sign j l u t₂ - signedPhase geometry sign j l u t₁ ≤
      (1 + geometry.error.value u) * P.rate l u * (t₂ - t₁) := by
  set D := Ioo ((geometry.room sign j).lower u) ((geometry.room sign j).upper u) with hD
  have hderiv (v : ℝ) (hv : v ∈ D) :=
    hasDerivAt_signedPhase geometry (l := l) ((atHeight_mem_band_iff _ _ _).mpr ⟨hu, hv⟩)
  have hint : interior D = D := isOpen_Ioo.interior_eq
  apply (convex_Ioo _ _).image_sub_le_mul_sub_of_deriv_le
  · intro v hv
    exact (hderiv v hv).continuousAt.continuousWithinAt
  · intro v hv
    rw [hint] at hv
    exact (hderiv v hv).differentiableAt.differentiableWithinAt
  · intro v hv
    rw [hint] at hv
    rw [(hderiv v hv).deriv]
    have hspeed := geometry.angular_speed sign j l (atHeight sign u v) hjl
      ((atHeight_mem_band_iff _ _ _).mpr ⟨hu, hv⟩)
    rw [atHeight_re] at hspeed
    have hle := (abs_le.mp hspeed).2
    linarith
  · exact ⟨h₁, h₁₂.trans_lt h₂⟩
  · exact ⟨h₁.trans_le h₁₂, h₂⟩
  · exact h₁₂

/-- The phase at a good contour is positive, below `π/2`, and leaves the
margin `ε_j / Λ_j`. -/
theorem signedPhase_good_bounds (geometry : AngularGeometry P) {sign : Bool}
    {j : Fin m} {u : ℝ} (hu : (geometry.room sign j).start < u) :
    0 < signedPhase geometry sign j j u ((geometry.room sign j).good u) ∧
      signedPhase geometry sign j j u ((geometry.room sign j).good u) ≤
        Real.pi / 2 - geometry.epsilon j / P.rate j u := by
  have hphase := geometry.good_phase sign j u hu
  have hcos := geometry.good_equation sign j u hu
  set θ := signedPhase geometry sign j j u ((geometry.room sign j).good u) with hθ
  have hθpos : 0 < θ := hphase.1
  have hθlt : θ < Real.pi / 2 := hphase.2
  have hcosθ : Real.cos θ = geometry.epsilon j / P.rate j u := by
    rw [← hcos, hθ, signedPhase]
    cases sign <;> simp [lateralSign, Real.cos_neg]
  have hsin : Real.sin (Real.pi / 2 - θ) ≤ Real.pi / 2 - θ := Real.sin_le (by linarith)
  rw [Real.sin_pi_div_two_sub, hcosθ] at hsin
  exact ⟨hθpos, by linarith⟩

/-- The good contour of band `j` lies below the height `π / Λ_j`. -/
theorem good_mul_rate_le_pi (geometry : AngularGeometry P) {sign : Bool}
    {j : Fin m} {u : ℝ} (hu : (geometry.room sign j).start < u)
    (herror : geometry.error.value u ≤ 1 / 2) :
    (geometry.room sign j).good u * P.rate j u ≤ Real.pi := by
  have hmem := good_height_mem_band (geometry.room sign j) hu
  have him := geometry.angular_imaginary sign j j _ le_rfl hmem
  rw [atHeight_re, atHeight_im] at him
  have hgood := ((geometry.room sign j).collar_small u hu).1
  have hrate := geometry.rates_positive sign j u (by rwa [geometry.common_start] at hu ⊢)
  have hphase := (signedPhase_good_bounds geometry hu)
  have hlt := (geometry.good_phase sign j u hu).2
  set g := (geometry.room sign j).good u
  set Λ := P.rate j u
  set I := ((geometry.determination sign j).logarithm j (atHeight sign u g)).im
  have hlow : (1 - geometry.error.value u) * (g * Λ) ≤ lateralSign sign * I := by
    have habs : |lateralSign sign * g| = g := by
      rw [abs_mul, abs_lateralSign, one_mul, abs_of_pos hgood]
    rw [habs] at him
    obtain ⟨h1, h2⟩ := abs_le.mp him
    cases sign <;> simp only [lateralSign, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;>
      nlinarith
  have hgΛ : 0 < g * Λ := mul_pos hgood hrate
  have : (1 / 2) * (g * Λ) ≤ (1 - geometry.error.value u) * (g * Λ) :=
    mul_le_mul_of_nonneg_right (by linarith) hgΛ.le
  have hI : lateralSign sign * I < Real.pi / 2 := hlt
  linarith

/-- Below the top of its collar the owning phase of band `j` stays below
`π / 2`, if the collar is at most a quarter of the quadratic scale. -/
theorem signedPhase_le_pi_div_two_of_collar (geometry : AngularGeometry P) {sign : Bool}
    {j : Fin m} {u v : ℝ} (hu : (geometry.room sign j).start < u)
    (hlow : (geometry.room sign j).lower u < v)
    (htop : v < (geometry.room sign j).good u + (geometry.room sign j).collarWidth u)
    (herror : geometry.error.value u ≤ 1 / 2)
    (hcollar : (geometry.room sign j).collarWidth u ≤
      geometry.epsilon j / (4 * P.rate j u ^ 2)) :
    signedPhase geometry sign j j u v ≤ Real.pi / 2 := by
  have horder := (geometry.room sign j).ordered u hu
  have hcw := (geometry.room sign j).collar_positive u hu
  have hsw := (geometry.room sign j).side_positive u hu
  have hgoodB := signedPhase_good_bounds geometry hu
  have hrate := geometry.rates_positive sign j u (by rwa [geometry.common_start] at hu ⊢)
  have heps := geometry.epsilon_positive j
  have hupper : v < (geometry.room sign j).upper u := by linarith
  by_cases hv : v ≤ (geometry.room sign j).good u
  · have hmono := (signedPhase_strictMonoOn geometry hu (le_refl j)
      (by linarith)).monotoneOn
    have := hmono ⟨hlow, hupper⟩ ⟨by linarith, by linarith⟩ hv
    have hepsrate : 0 < geometry.epsilon j / P.rate j u := div_pos heps hrate
    linarith [hgoodB.2]
  · push Not at hv
    have hinc := signedPhase_increment_le geometry hu (le_refl j) (t₁ := (geometry.room sign j).good u)
      (t₂ := v) (by linarith) hv.le hupper
    set Λ := P.rate j u
    set cw := (geometry.room sign j).collarWidth u
    have hstep : (1 + geometry.error.value u) * Λ * (v - (geometry.room sign j).good u) ≤
        (3 / 2) * Λ * cw := by
      have h1 : v - (geometry.room sign j).good u ≤ cw := by linarith
      have h2 : (1 + geometry.error.value u) * Λ ≤ (3 / 2) * Λ := by
        have := geometry.error.nonnegative u
        nlinarith
      have h3 : 0 ≤ v - (geometry.room sign j).good u := by linarith
      have h4 : 0 ≤ (1 + geometry.error.value u) * Λ := by
        have := geometry.error.nonnegative u
        positivity
      calc (1 + geometry.error.value u) * Λ * (v - (geometry.room sign j).good u)
          ≤ (1 + geometry.error.value u) * Λ * cw := mul_le_mul_of_nonneg_left h1 h4
        _ ≤ (3 / 2) * Λ * cw := mul_le_mul_of_nonneg_right h2 hcw.le
    have hcwΛ : Λ * cw ≤ geometry.epsilon j / (4 * Λ) := by
      have : Λ * cw ≤ Λ * (geometry.epsilon j / (4 * Λ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcollar hrate.le
      calc Λ * cw ≤ Λ * (geometry.epsilon j / (4 * Λ ^ 2)) := this
        _ = geometry.epsilon j / (4 * Λ) := by field_simp
    have hq : (3 / 2) * (geometry.epsilon j / (4 * Λ)) ≤ geometry.epsilon j / Λ := by
      rw [div_mul_eq_mul_div] at *
      have : geometry.epsilon j / (4 * Λ) = (geometry.epsilon j / Λ) / 4 := by
        field_simp
      rw [this]
      have : 0 < geometry.epsilon j / Λ := div_pos heps hrate
      linarith
    linarith [hgoodB.2]

/-- Two-sided bound of a phase by its height, from the angular comparison. -/
theorem signedPhase_le_height_rate (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {u v : ℝ} (hv : atHeight sign u v ∈ (geometry.room sign j).domain)
    (hjl : j ≤ l) (hvpos : 0 ≤ v) :
    signedPhase geometry sign j l u v ≤ (1 + geometry.error.value u) * v * P.rate l u := by
  have him := geometry.angular_imaginary sign j l (atHeight sign u v) hjl hv
  rw [atHeight_re, atHeight_im] at him
  have habs : |lateralSign sign * v| = v := by
    rw [abs_mul, abs_lateralSign, one_mul, abs_of_nonneg hvpos]
  rw [habs] at him
  obtain ⟨h1, h2⟩ := abs_le.mp him
  unfold signedPhase
  cases sign <;> simp only [lateralSign, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;>
    nlinarith

/-- The angular gap between the owning phase and a later phase. -/
theorem signedPhase_gap_ge (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {u v : ℝ} (hv : atHeight sign u v ∈ (geometry.room sign j).domain)
    (hjl : j < l) (hvpos : 0 ≤ v) :
    (1 - geometry.error.value u) * v * (P.rate j u - P.rate l u) ≤
      signedPhase geometry sign j j u v - signedPhase geometry sign j l u v := by
  have hgap := geometry.angular_gap sign j j l (atHeight sign u v) le_rfl hjl hv
  rw [atHeight_re, atHeight_im] at hgap
  have habs : |lateralSign sign * v| = v := by
    rw [abs_mul, abs_lateralSign, one_mul, abs_of_nonneg hvpos]
  rw [habs, Complex.sub_im] at hgap
  obtain ⟨h1, h2⟩ := abs_le.mp hgap
  unfold signedPhase
  cases sign <;> simp only [lateralSign, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;>
    nlinarith

/-- The rate of a level is at most a polynomial in `1 + f`. -/
theorem rate_le_one_add_pow (geometry : AngularGeometry P) {sign : Bool} {j l : Fin m}
    {u : ℝ} (hu : (geometry.room sign j).start < u) {Cb : ℝ} (hC : geometry.constant ≤ Cb)
    {N : ℕ} (hN : geometry.polylogPower ≤ N) (hf : 1 ≤ P.referenceLog l u) :
    P.rate l u ≤ Cb * (1 + P.referenceLog l u) ^ (N + 1) := by
  have hb := (geometry.real_rate_bounds sign j l u hu).2
  set f := P.referenceLog l u
  have hf0 : 0 < f := by linarith
  have hlog0 : 0 ≤ Real.log f := Real.log_nonneg hf
  have hlogle : Real.log f ≤ f := (Real.log_le_sub_one_of_pos hf0).trans (by linarith)
  have hp1 : (1 + Real.log f) ^ geometry.polylogPower ≤ (1 + Real.log f) ^ N :=
    pow_le_pow_right₀ (by linarith) hN
  have hp2 : (1 + Real.log f) ^ N ≤ (1 + f) ^ N :=
    pow_le_pow_left₀ (by linarith) (by linarith) N
  have hCpos := geometry.constant_positive
  calc P.rate l u ≤ geometry.constant * f * (1 + Real.log f) ^ geometry.polylogPower := hb
    _ ≤ Cb * (1 + f) * (1 + f) ^ N := by
        apply mul_le_mul (mul_le_mul hC (by linarith) hf0.le (hCpos.le.trans hC))
          (hp1.trans hp2) (by positivity) (by nlinarith)
    _ = Cb * (1 + f) ^ (N + 1) := by ring

end Phase


section Margin

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The angular margin of the band phase of index `q` at a point of band
`j ≤ q` below the level-`q` good contour: it absorbs an error `4X` and a tilt
`4 a₀ h`, under explicit numerical inputs. In band `q` the margin is
`ε_q / Λ_q`; in an inner band it is `π/4` at small heights and the angular gap
`h (Λ_j - Λ_q) / 2` otherwise. Source: 03-separation.tex:462–472;
02-flags.tex:581–597. -/
theorem band_phase_margin (geometry : AngularGeometry P) {sign : Bool} {j q : Fin m}
    (hjq : j ≤ q) {u h : ℝ} (hu : geometry.commonStart < u)
    (hroom : atHeight sign u h ∈ (geometry.room sign j).domain) (hh : 0 ≤ h)
    (htopj : h < (geometry.room sign j).good u + (geometry.room sign j).collarWidth u)
    (hgoodq : h ≤ (geometry.room sign q).good u)
    (herr : geometry.error.value u ≤ 1 / 2)
    (hcollar : j < q → (geometry.room sign j).collarWidth u ≤
      geometry.epsilon j / (4 * P.rate j u ^ 2))
    (hgap : j < q → 1 ≤ P.referenceLog j u - P.referenceLog q u)
    {Cb B X a₀ : ℝ} (hCb : 1 ≤ Cb) (hC : geometry.constant ≤ Cb) (hhC : h ≤ Cb ^ 2)
    (hΛq : P.rate q u ≤ B) (hX : 0 ≤ X)
    (hE1 : 4 * X * B ≤ geometry.epsilon q) (hE2 : 4 * X * (12 * Cb * B) ≤ Real.pi)
    (hE3 : 4 * X ≤ Real.pi / 4) (ha₀ : 0 < a₀)
    (ha₀1 : a₀ ≤ geometry.epsilon q / (4 * Real.pi))
    (ha₀2 : a₀ ≤ Real.pi / (16 * Cb ^ 2)) (ha₀3 : a₀ ≤ 1 / (8 * Cb)) :
    ∃ μ : ℝ, 0 < μ ∧ signedPhase geometry sign j q u h ≤ Real.pi / 2 - μ ∧
      4 * X ≤ μ ∧ 4 * a₀ * h ≤ μ := by
  have hroomStart (j' : Fin m) : (geometry.room sign j').start < u := by
    rw [geometry.common_start]; exact hu
  have hpi := Real.pi_pos
  have hCbpos : 0 < Cb := by linarith
  have herr0 := geometry.error.nonnegative u
  have hΛqpos : 0 < P.rate q u := geometry.rates_positive sign q u (hroomStart q)
  have hBpos : 0 < B := hΛqpos.trans_le hΛq
  rcases lt_or_eq_of_le hjq with hjlt | hjeq
  · -- an inner band below band q
    have hjj := signedPhase_le_pi_div_two_of_collar geometry (hroomStart j)
      ((atHeight_mem_band_iff _ _ _).mp hroom).2.1 htopj
      herr (hcollar hjlt)
    have hgapφ := signedPhase_gap_ge geometry hroom hjlt hh
    have hup := signedPhase_le_height_rate geometry hroom hjq hh
    have hgapb := (geometry.real_gap_bounds sign j j q u (hroomStart j) hjlt).1
    have hdiff : 1 / Cb ≤ P.rate j u - P.rate q u := by
      have h1 := hgap hjlt
      have hCpos := geometry.constant_positive
      calc 1 / Cb ≤ 1 / geometry.constant := one_div_le_one_div_of_le hCpos hC
        _ ≤ (P.referenceLog j u - P.referenceLog q u) / geometry.constant :=
          div_le_div_of_nonneg_right h1 hCpos.le
        _ ≤ _ := hgapb
    have hdiffpos : 0 < P.rate j u - P.rate q u := lt_of_lt_of_le (by positivity) hdiff
    have hgap2 : h * (P.rate j u - P.rate q u) / 2 ≤
        signedPhase geometry sign j j u h - signedPhase geometry sign j q u h := by
      have h0 : 0 ≤ h * (P.rate j u - P.rate q u) := mul_nonneg hh hdiffpos.le
      have : h * (P.rate j u - P.rate q u) / 2 ≤
          (1 - geometry.error.value u) * h * (P.rate j u - P.rate q u) := by
        have e : (1 - geometry.error.value u) * h * (P.rate j u - P.rate q u) =
            (1 - geometry.error.value u) * (h * (P.rate j u - P.rate q u)) := by ring
        rw [e]
        have := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - geometry.error.value u
          by linarith) h0
        linarith
      linarith
    have hup2 : signedPhase geometry sign j q u h ≤ (3 / 2) * (h * P.rate q u) := by
      have h0 : 0 ≤ h * P.rate q u := mul_nonneg hh hΛqpos.le
      have : (1 + geometry.error.value u) * h * P.rate q u ≤ (3 / 2) * (h * P.rate q u) := by
        have e : (1 + geometry.error.value u) * h * P.rate q u =
            (1 + geometry.error.value u) * (h * P.rate q u) := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_right (by linarith) h0
      linarith
    by_cases hsmall : (3 / 2) * (h * P.rate q u) ≤ Real.pi / 4
    · refine ⟨Real.pi / 4, by positivity, by linarith, hE3, ?_⟩
      have h1 : 4 * a₀ * h ≤ 4 * (Real.pi / (16 * Cb ^ 2)) * Cb ^ 2 := by
        have h2 : 4 * a₀ ≤ 4 * (Real.pi / (16 * Cb ^ 2)) := by linarith
        exact mul_le_mul h2 hhC hh (by positivity)
      have e : 4 * (Real.pi / (16 * Cb ^ 2)) * Cb ^ 2 = Real.pi / 4 := by
        field_simp; ring
      linarith
    · push Not at hsmall
      have hhΛ : Real.pi / 6 < h * P.rate q u := by linarith
      have hhpos : 0 < h := by
        by_contra hcon
        push Not at hcon
        have : h = 0 := le_antisymm hcon hh
        rw [this, zero_mul] at hhΛ
        linarith
      refine ⟨h * (P.rate j u - P.rate q u) / 2, by positivity, by linarith, ?_, ?_⟩
      · have hμ : h / (2 * Cb) ≤ h * (P.rate j u - P.rate q u) / 2 := by
          have := mul_le_mul_of_nonneg_left hdiff hh
          have e : h / (2 * Cb) = h * (1 / Cb) / 2 := by field_simp
          rw [e]
          linarith
        have hhB : Real.pi / 6 < h * B :=
          hhΛ.trans_le (mul_le_mul_of_nonneg_left hΛq hh)
        have hkey : 4 * X * (12 * Cb * B) ≤ h / (2 * Cb) * (12 * Cb * B) := by
          have e : h / (2 * Cb) * (12 * Cb * B) = 6 * (h * B) := by
            field_simp; ring
          rw [e]
          linarith
        have hpos12 : 0 < 12 * Cb * B := by positivity
        have := le_of_mul_le_mul_right hkey hpos12
        linarith
      · have h8 : 8 * a₀ ≤ P.rate j u - P.rate q u := by
          have : 8 * a₀ ≤ 1 / Cb := by
            have h8' := mul_le_mul_of_nonneg_left ha₀3 (by norm_num : (0 : ℝ) ≤ 8)
            have e : 8 * (1 / (8 * Cb)) = 1 / Cb := by field_simp
            linarith
          linarith
        have h0 := mul_le_mul_of_nonneg_left h8 hh
        have e : h * (8 * a₀) = 2 * (4 * a₀ * h) := by ring
        linarith
  · -- the owning band q
    subst hjeq
    have horder := (geometry.room sign j).ordered u (hroomStart j)
    have hcw := (geometry.room sign j).collar_positive u (hroomStart j)
    have hsw := (geometry.room sign j).side_positive u (hroomStart j)
    have hmono := (signedPhase_strictMonoOn geometry (hroomStart j) (le_refl j)
      (by linarith)).monotoneOn
    have hupper : (geometry.room sign j).good u < (geometry.room sign j).upper u := by
      linarith
    have hroom' := (atHeight_mem_band_iff _ _ _).mp hroom
    have hle := hmono ⟨hroom'.2.1, by linarith⟩ ⟨by linarith, hupper⟩ hgoodq
    have hgb := (signedPhase_good_bounds geometry (hroomStart j)).2
    have hgΛ := good_mul_rate_le_pi geometry (hroomStart j) herr
    have heps := geometry.epsilon_positive j
    refine ⟨geometry.epsilon j / P.rate j u, div_pos heps hΛqpos, by linarith, ?_, ?_⟩
    · have h1 : 4 * X ≤ geometry.epsilon j / B := (le_div_iff₀ hBpos).2 hE1
      exact h1.trans (div_le_div_of_nonneg_left heps.le hΛqpos hΛq)
    · have hhΛ : h * P.rate j u ≤ Real.pi :=
        (mul_le_mul_of_nonneg_right hgoodq hΛqpos.le).trans hgΛ
      have h1 : 4 * a₀ * (h * P.rate j u) ≤
          4 * (geometry.epsilon j / (4 * Real.pi)) * Real.pi :=
        mul_le_mul (by linarith) hhΛ (mul_nonneg hh hΛqpos.le) (by positivity)
      have e : 4 * (geometry.epsilon j / (4 * Real.pi)) * Real.pi = geometry.epsilon j := by
        field_simp
      rw [e] at h1
      rw [le_div_iff₀ hΛqpos]
      linarith

end Margin

/-- From a band phase with an angular margin and an exponentially close proxy
logarithm: the proxy angle is in `(-π/2, π/2)`, its real part is within one of
`f`, and a tilt within the margin keeps half of the real part.
Source: 03-separation.tex:412–413, 462–472. -/
theorem proxy_angle_of_margin {ℓ L S z : ℂ} {ls f μ a₀ ψ : ℝ} (hls : |ls| = 1)
    (hlift : Complex.exp ℓ = S) (hw : ‖ℓ - L‖ ≤ 2 * Real.exp (-f))
    (hwre : ‖ℓ - L‖ ≤ 1 / 2) (hreal : |L.re - f| ≤ 1 / 2)
    (hψ : ψ = ls * L.im) (hψ0 : 0 ≤ ψ) (hψμ : ψ ≤ Real.pi / 2 - μ)
    (herr : 4 * Real.exp (-f) ≤ μ) (htilt : 4 * a₀ * |z.im| ≤ μ) (ha₀ : 0 < a₀) :
    |ℓ.im| < Real.pi / 2 ∧ |ℓ.re - f| ≤ 1 ∧
      Real.exp (a₀ * z.re) / 2 * S.re ≤ (S * Complex.exp ((a₀ : ℂ) * z)).re := by
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) herr
  have hθψ : |ls * ℓ.im - ψ| ≤ μ / 2 := by
    have him : |ℓ.im - L.im| ≤ ‖ℓ - L‖ := by
      rw [← Complex.sub_im]
      exact Complex.abs_im_le_norm _
    have : ls * ℓ.im - ψ = ls * (ℓ.im - L.im) := by rw [hψ]; ring
    rw [this, abs_mul, hls, one_mul]
    linarith
  have hθabs : |ℓ.im| ≤ Real.pi / 2 - μ / 2 := by
    have hμle : μ ≤ Real.pi / 2 := by linarith
    have hθs : |ℓ.im| = |ls * ℓ.im| := by rw [abs_mul, hls, one_mul]
    rw [hθs, abs_le]
    have := abs_le.mp hθψ
    constructor <;> linarith [this.1, this.2]
  refine ⟨by linarith, ?_, ?_⟩
  · have hre : |ℓ.re - L.re| ≤ 1 / 2 := by
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans hwre
    have h1 := abs_le.mp hre
    have h2 := abs_le.mp hreal
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have hδ : |a₀ * z.im| ≤ (Real.pi / 2 - |ℓ.im|) / 2 := by
      rw [abs_mul, abs_of_pos ha₀]
      linarith
    have htrig := cos_half_le_cos_add (by linarith) hδ
    rw [← hlift, ← Complex.exp_add, Complex.exp_re, Complex.exp_re]
    have hre : (ℓ + (a₀ : ℂ) * z).re = ℓ.re + a₀ * z.re := by
      simp [Complex.add_re, Complex.mul_re]
    have him : (ℓ + (a₀ : ℂ) * z).im = ℓ.im + a₀ * z.im := by
      simp [Complex.add_im, Complex.mul_im]
    rw [hre, him, Real.exp_add]
    have hpos : 0 ≤ Real.exp ℓ.re * Real.exp (a₀ * z.re) := by positivity
    have key := mul_le_mul_of_nonneg_left htrig hpos
    calc Real.exp (a₀ * z.re) / 2 * (Real.exp ℓ.re * Real.cos ℓ.im)
        = Real.exp ℓ.re * Real.exp (a₀ * z.re) * (Real.cos ℓ.im / 2) := by ring
      _ ≤ _ := key

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- Numerical inputs at a level `q` far out: the error budgets and the
exponential smallness of `e^{-f_q}` against the fixed constants. -/
theorem exp_neg_budget {K Cb ε f : ℝ} {N : ℕ} (hCb : 0 < Cb) (hε : 0 < ε) (hf : 0 ≤ f)
    (hK : K = 4 * Cb / ε + 48 * Cb ^ 2 / Real.pi + 6)
    (hpoly : K * (1 + f) ^ (N + 1) ≤ Real.exp f) :
    4 * Real.exp (-f) * (Cb * (1 + f) ^ (N + 1)) ≤ ε ∧
      4 * Real.exp (-f) * (12 * Cb * (Cb * (1 + f) ^ (N + 1))) ≤ Real.pi ∧
      4 * Real.exp (-f) ≤ Real.pi / 4 := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  set T := (1 + f) ^ (N + 1) * Real.exp (-f) with hTdef
  have hT0 : 0 ≤ T := by positivity
  have hKT : K * T ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hpoly (Real.exp_pos (-f)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    rw [hTdef, ← mul_assoc]
    exact h
  have hpow1 : 1 ≤ (1 + f) ^ (N + 1) := one_le_pow₀ (by linarith)
  have hexpT : Real.exp (-f) ≤ T := by
    rw [hTdef]
    have := mul_le_mul_of_nonneg_right hpow1 (Real.exp_pos (-f)).le
    linarith
  have hsplit : K * T = 4 * Cb / ε * T + 48 * Cb ^ 2 / Real.pi * T + 6 * T := by
    rw [hK]; ring
  have hA1 : 0 ≤ 4 * Cb / ε * T := by positivity
  have hA2 : 0 ≤ 48 * Cb ^ 2 / Real.pi * T := by positivity
  have hA3 : 0 ≤ 6 * T := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 4 * Cb / ε * T ≤ 1 := by linarith
    have e : 4 * Real.exp (-f) * (Cb * (1 + f) ^ (N + 1)) = (4 * Cb / ε * T) * ε := by
      rw [hTdef]; field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_right h1 hε.le
    linarith
  · have h1 : 48 * Cb ^ 2 / Real.pi * T ≤ 1 := by linarith
    have e : 4 * Real.exp (-f) * (12 * Cb * (Cb * (1 + f) ^ (N + 1))) =
        (48 * Cb ^ 2 / Real.pi * T) * Real.pi := by
      rw [hTdef]; field_simp; ring
    rw [e]
    have := mul_le_mul_of_nonneg_right h1 hpi.le
    linarith
  · have h1 : 6 * T ≤ 1 := by linarith
    linarith

/-- The barrier angle at an inner level. On the closed good-contour domain far
out past the member window start, `Y = Im log Ẑ_q` lies in `(-π/2, π/2)`,
`X = Re log Ẑ_q` is within one of `f_q`, and the tilted scale keeps half of the
real part.
Source: 03-separation.tex:412–413, 462–472; 02-flags.tex:581–597. -/
theorem inner_barrier_angle_of_proxies_within (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (q : Fin m) (hq : q < p) :
    ∃ (a₀ s : ℝ) (H : RateThreshold m), 0 < a₀ ∧ 0 ≤ s ∧ s ≤ (Q.inner_proxies hp).offset + 1 ∧
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i z, (A.test i).workingAnchor - R.backstep + s ≤ z.re → H.Ready (A.test i).path z.re →
      (∀ sign, signedHeight sign z ≤ ((A.test i).geometry.room sign q).good z.re) →
      |((Q.inner_proxies hp).logarithm i q z).im| < Real.pi / 2 ∧
      |((Q.inner_proxies hp).logarithm i q z).re - (A.test i).path.referenceLog q z.re| ≤ 1 ∧
      Real.exp (a₀ * z.re) / 2 * ((Q.inner_proxies hp).scale i q z).re ≤
        ((Q.inner_proxies hp).scale i q z * Complex.exp ((a₀ : ℂ) * z)).re := by
  obtain ⟨Cb, hCbdef⟩ : ∃ Cb : ℝ, Cb = max A.commonBound 1 := ⟨_, rfl⟩
  have hCb1 : 1 ≤ Cb := hCbdef ▸ le_max_right _ _
  have hCbpos : 0 < Cb := by linarith
  have hε : 0 < Q.epsilon q := Q.epsilon_positive q
  have hpi := Real.pi_pos
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 4 * Cb / Q.epsilon q + 48 * Cb ^ 2 / Real.pi + 6 :=
    ⟨_, rfl⟩
  obtain ⟨a₀, ha₀def⟩ : ∃ a₀ : ℝ, a₀ = min (Q.epsilon q / (4 * Real.pi))
      (min (Real.pi / (16 * Cb ^ 2)) (1 / (8 * Cb))) := ⟨_, rfl⟩
  have ha₀ : 0 < a₀ := by
    rw [ha₀def]; exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have ha₀1 : a₀ ≤ Q.epsilon q / (4 * Real.pi) := ha₀def ▸ min_le_left _ _
  have ha₀2 : a₀ ≤ Real.pi / (16 * Cb ^ 2) :=
    ha₀def ▸ (min_le_right _ _).trans (min_le_left _ _)
  have ha₀3 : a₀ ≤ 1 / (8 * Cb) := ha₀def ▸ (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.1
    (eventually_mul_one_add_pow_le_exp K (Q.polylogPower + 1))
  obtain ⟨U, hU⟩ := eventually_atTop.1
    (((Q.inner_proxies hp).error.tends_zero.eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (A.geometry_error.tends_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))))
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = max (max y₀ 3) (Real.exp (max U 0)) := ⟨_, rfl⟩
  have hD3 : 3 ≤ D := hDdef ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hDy : y₀ ≤ D := hDdef ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hDU : Real.exp (max U 0) ≤ D := hDdef ▸ le_max_right _ _
  classical
  -- the far threshold of the proxies and the clock-free comparisons raised to `D`, read at the point
  let H : RateThreshold m := ⟨(Q.inner_proxies hp).far.threshold.comparisons ++
    (A.threshold.comparisons.filter (fun e => e.1.ClockFree)).map (fun e => (e.1, max e.2 D))⟩
  have hmap : ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases List.mem_append.mp he with hfar | hbase
    · exact (Q.inner_proxies hp).far.expressions e hfar
    · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp hbase
      exact ⟨e₀, (List.mem_filter.mp he₀).1, rfl⟩
  -- the cut of the proxies, read one unit before the point
  let Hm : RateThreshold m :=
    farAt p (Q.inner_proxies hp).far.threshold (Q.inner_proxies hp).position 1
  have hHm : ∀ e ∈ Hm.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 :=
    farAt_gate p (Q.inner_proxies hp).far.expressions _ _
  have hoff := (Q.inner_proxies hp).offset_nonnegative
  refine ⟨a₀, (Q.inner_proxies hp).offset + 1, ⟨H.comparisons ++ Hm.comparisons⟩, ha₀, by linarith, le_rfl,
    gate_append hmap hHm, ?_⟩
  intro i z hz hready₂ hgood
  have hreadyAt : H.Ready (A.test i).path z.re := fun e he => hready₂ e (List.mem_append_left _ he)
  have hcutZ : Hm.Ready (A.test i).path z.re := fun e he => hready₂ e (List.mem_append_right _ he)
  have hwindow := (A.test i).geometry_backstep
  have hstart : (A.test i).geometry.commonStart < z.re := by linarith
  have hoffset : (A.test i).workingAnchor - R.backstep + (Q.inner_proxies hp).offset < z.re := by
    linarith
  have hstartPath : (A.test i).path.start < z.re :=
    (A.test i).geometry.path_start.trans_lt hstart
  have hfar : (Q.inner_proxies hp).far.threshold.Ready (A.test i).path z.re :=
    fun e he => hreadyAt e (List.mem_append_left _ he)
  have hbase : ∀ e ∈ A.threshold.comparisons, e.1.ClockFree →
      max e.2 D ≤ e.1.eval (A.test i).path z.re :=
    fun e he hcf => hreadyAt (e.1, max e.2 D) (List.mem_append_right _
      (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, decide_eq_true hcf⟩, rfl⟩))
  have hlogD (l : Fin m) : D ≤ (A.test i).path.referenceLog l z.re := by
    obtain ⟨e, he, heq⟩ := A.logarithm_comparisons l
    have h := hbase e he (by rw [heq]; trivial)
    rw [heq] at h
    exact (le_max_right _ _).trans h
  have hgapD (j l : Fin m) (hjl : j < l) :
      D ≤ (A.test i).path.referenceLog j z.re - (A.test i).path.referenceLog l z.re := by
    obtain ⟨e, he, heq⟩ := A.gap_comparisons j l hjl
    have h := hbase e he (by rw [heq]; exact ⟨trivial, trivial, trivial⟩)
    rw [heq] at h
    simp only [RateExpression.eval] at h
    have h' := (le_max_right e.2 D).trans h
    linarith
  have hUle : U ≤ z.re := by
    have hs := hlogD (A.test i).path.smallestNode
    rw [(A.test i).path.smallest_log z.re hstartPath] at hs
    exact (le_max_left U 0).trans (Real.exp_le_exp.mp (hDU.trans hs))
  obtain ⟨hMerr, hGerr⟩ := hU z.re hUle
  have herr : (A.test i).geometry.error.value z.re ≤ 1 / 2 :=
    (A.geometry_error_bound i z.re ((A.test i).cut_lt_of_commonStart_lt hstart).le).trans hGerr.le
  have hC : (A.test i).geometry.constant ≤ Cb :=
    (A.geometry_bound i).trans (hCbdef ▸ le_max_left _ _)
  have hf3 : 3 ≤ (A.test i).path.referenceLog q z.re := hD3.trans (hlogD q)
  have hpoly := hy₀ _ (hDy.trans (hlogD q))
  obtain ⟨hE1, hE2, hE3⟩ := exp_neg_budget hCbpos hε (by linarith) hKdef hpoly
  -- the band piece of z
  obtain ⟨sign, j, hh, hjq, hroom, htopj, -⟩ :=
    innerGood_band_piece (A.test i).geometry q p hq hstart hgood
  obtain ⟨hdomain, htopq⟩ := innerGood_mem_proxyDomain (A.test i).geometry q hstart hgood
  have hzat := atHeight_signedHeight sign z
  have hatroom : atHeight sign z.re (signedHeight sign z) ∈
      ((A.test i).geometry.room sign j).domain := by rw [hzat]; exact hroom
  have hzim : |z.im| = signedHeight sign z := abs_im_eq_signedHeight hh
  have hhC : signedHeight sign z ≤ Cb ^ 2 := by
    rw [← hzim]
    have hb := innerGood_im_bound (A.test i).geometry q hstart hgood
    have := pow_le_pow_left₀ (A.test i).geometry.constant_positive.le hC 2
    linarith
  have hepsq := Q.epsilon_fixed i q
  obtain ⟨μ, -, hψμ, hμerr, hμtilt⟩ := band_phase_margin (A.test i).geometry hjq hstart
    hatroom hh htopj (hgood sign) herr
    (fun _ => by
      have hcu := Q.collar_upper hp i sign j z.re (by
        rw [(A.test i).geometry.common_start]; exact hstart)
      rwa [← Q.epsilon_fixed i j] at hcu)
    (fun hjlt => by linarith [hgapD j q hjlt]) hCb1 hC hhC
    (rate_le_one_add_pow (A.test i).geometry (sign := sign) (j := q)
      (by rw [(A.test i).geometry.common_start]; exact hstart) hC (Q.polylog_bound i)
      (by linarith))
    (Real.exp_pos _).le (by rw [hepsq]; exact hE1) hE2 hE3 ha₀ (by rw [hepsq]; exact ha₀1)
    ha₀2 ha₀3
  -- the proxy logarithm against the band logarithm
  have hjqval : j.val ≤ q.val + 1 := by have := Fin.le_iff_val_le_val.mp hjq; omega
  have hlogA := (Q.inner_proxies hp).logarithm_approximation i q sign j z hq hjq hdomain hh
    (htopq sign) hroom htopj hfar
  have hscA := (Q.inner_proxies hp).scale_approximation i q q sign j z hq (Or.inl rfl) hjqval
    hdomain hh (htopq sign) hroom htopj hfar
  have hcut := farAt_lt hcutZ hstartPath (show z.re - 1 < z.re by linarith)
  have hlift := (Q.inner_proxies hp).lifted_identity i q z hq hdomain ⟨hoffset, hcut.1, hcut.2⟩
  have hwre := hlogA.trans hMerr.le
  have hwbound := norm_sub_le_exp_neg_re hwre (by
    rw [hlift]; exact hscA.trans hMerr.le)
  have hreal := (A.test i).geometry.angular_real sign j q z hjq hroom
  have hreal' : |(((A.test i).geometry.determination sign j).logarithm q z).re -
      (A.test i).path.referenceLog q z.re| ≤ 1 / 2 := hreal.trans herr
  have hw2 : ‖(Q.inner_proxies hp).logarithm i q z -
      ((A.test i).geometry.determination sign j).logarithm q z‖ ≤
        2 * Real.exp (-(A.test i).path.referenceLog q z.re) := by
    refine hwbound.trans ?_
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
    have hlow := (abs_le.mp hreal').1
    have : Real.exp (-(((A.test i).geometry.determination sign j).logarithm q z).re) ≤
        Real.exp (Real.log 2 + -(A.test i).path.referenceLog q z.re) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_add, Real.exp_log (by norm_num)] at this
    exact this
  have hψ : signedPhase (A.test i).geometry sign j q z.re (signedHeight sign z) =
      lateralSign sign * (((A.test i).geometry.determination sign j).logarithm q z).im := by
    rw [signedPhase, hzat]
  have hψ0 := signedPhase_nonnegative (A.test i).geometry hatroom hjq hh (by linarith)
  exact proxy_angle_of_margin (abs_lateralSign sign) hlift hw2 hwre hreal' hψ hψ0 hψμ hμerr
    (by rw [hzim]; exact hμtilt) ha₀

/-- `inner_barrier_angle_of_proxies_within` without the bound of its width. -/
theorem inner_barrier_angle_of_proxies (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (q : Fin m) (hq : q < p) :
    ∃ (a₀ s : ℝ) (H : RateThreshold m), 0 < a₀ ∧ 0 ≤ s ∧
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i z, (A.test i).workingAnchor - R.backstep + s ≤ z.re → H.Ready (A.test i).path z.re →
      (∀ sign, signedHeight sign z ≤ ((A.test i).geometry.room sign q).good z.re) →
      |((Q.inner_proxies hp).logarithm i q z).im| < Real.pi / 2 ∧
      |((Q.inner_proxies hp).logarithm i q z).re - (A.test i).path.referenceLog q z.re| ≤ 1 ∧
      Real.exp (a₀ * z.re) / 2 * ((Q.inner_proxies hp).scale i q z).re ≤
        ((Q.inner_proxies hp).scale i q z * Complex.exp ((a₀ : ℂ) * z)).re := by
  obtain ⟨a₀, s, H, ha₀, hs, -, hH, h⟩ := inner_barrier_angle_of_proxies_within G Q hp q hq
  exact ⟨a₀, s, H, ha₀, hs, hH, h⟩

end Hilbert16.Separation

#print axioms Hilbert16.Separation.cos_half_le_cos_add
#print axioms Hilbert16.Separation.norm_sub_le_exp_neg_re
#print axioms Hilbert16.Separation.signedPhase_increment_le
#print axioms Hilbert16.Separation.band_phase_margin
#print axioms Hilbert16.Separation.proxy_angle_of_margin
#print axioms Hilbert16.Separation.inner_barrier_angle_of_proxies
#print axioms Hilbert16.Separation.inner_barrier_angle_of_proxies_within
