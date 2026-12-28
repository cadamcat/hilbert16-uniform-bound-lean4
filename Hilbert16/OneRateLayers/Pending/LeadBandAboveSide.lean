import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.Separation.GoodPhase
/-!
# Later real parts in the short room above the side of the leading band
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

private theorem leadBand_atHeight_re (sign : Bool) (u v : ℝ) : (atHeight sign u v).re = u := by
  simp [atHeight]

private theorem leadBand_atHeight_im (sign : Bool) (u v : ℝ) :
    (atHeight sign u v).im = lateralSign sign * v := by
  simp [atHeight]

private theorem leadBand_abs_lateralSign (sign : Bool) : |lateralSign sign| = 1 := by
  cases sign <;> simp [lateralSign]

private theorem leadBand_signedHeight_atHeight (sign : Bool) (u v : ℝ) :
    signedHeight sign (atHeight sign u v) = v := by
  rw [signedHeight, leadBand_atHeight_im]
  cases sign <;> simp [lateralSign]

private theorem leadBand_atHeight_signedHeight (sign : Bool) (z : ℂ) :
    atHeight sign z.re (signedHeight sign z) = z := by
  apply Complex.ext
  · exact leadBand_atHeight_re sign z.re _
  · rw [leadBand_atHeight_im]
    cases sign <;> simp [signedHeight, lateralSign]

/-- A real-valued function along the vertical line through `atHeight` has the
expected derivative. -/
private theorem leadBand_re_scale_hasDerivAt (G : AngularGeometry P) {sign : Bool} {j x : Fin m}
    {u t : ℝ} (ht : atHeight sign u t ∈ (G.room sign j).domain) :
    HasDerivAt (fun s : ℝ => ((G.determination sign j).scale x (atHeight sign u s)).re)
      ((Complex.exp ((G.determination sign j).logarithm x (atHeight sign u t)) *
        fderiv ℝ ((G.determination sign j).logarithm x) (atHeight sign u t)
          ((lateralSign sign : ℂ) * Complex.I)).re) t := by
  have hlog := ((G.determination sign j).logarithm_smooth x).contDiffAt
    ((G.determination sign j).domain_open.mem_nhds (G.domain_inside sign j ht))
  have hd : DifferentiableAt ℝ ((G.determination sign j).logarithm x) (atHeight sign u t) :=
    hlog.differentiableAt (by simp)
  have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa using! (Complex.ofRealCLM.hasDerivAt (x := t))
  have hatt : HasDerivAt (fun s : ℝ => atHeight sign u s)
      ((lateralSign sign : ℂ) * Complex.I) t := by
    simpa [atHeight, mul_comm, mul_left_comm, mul_assoc] using
      (hof.mul_const ((lateralSign sign : ℂ) * Complex.I)).const_add (u : ℂ)
  have hcomp := hd.hasFDerivAt.comp_hasDerivAt t hatt
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcomp.cexp
  simpa [BandDetermination.scale, Function.comp_def] using hre

private theorem leadBand_fderiv_re_apply {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (v : ℂ) : fderiv ℝ (fun w => (f w).re) z v = (fderiv ℝ f z v).re := by
  have h : HasFDerivAt (fun w => (f w).re) (Complex.reCLM.comp (fderiv ℝ f z)) z :=
    Complex.reCLM.hasFDerivAt.comp z hf.hasFDerivAt
  rw [h.fderiv]
  simp

private theorem leadBand_fderiv_im_apply {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (v : ℂ) : fderiv ℝ (fun w => (f w).im) z v = (fderiv ℝ f z v).im := by
  have h : HasFDerivAt (fun w => (f w).im) (Complex.imCLM.comp (fderiv ℝ f z)) z :=
    Complex.imCLM.hasFDerivAt.comp z hf.hasFDerivAt
  rw [h.fderiv]
  simp

private theorem leadBand_re_exp_deriv_le {ℓ : ℂ → ℂ} {z : ℂ} (hd : DifferentiableAt ℝ ℓ z)
    {σ : ℝ} (hσ : |σ| = 1) :
    |(Complex.exp (ℓ z) * fderiv ℝ ℓ z ((σ : ℂ) * Complex.I)).re| ≤
      Real.exp (ℓ z).re *
        (|fderiv ℝ (fun w => (ℓ w).re) z Complex.I| +
          |fderiv ℝ (fun w => (ℓ w).im) z Complex.I|) := by
  have hw : fderiv ℝ ℓ z ((σ : ℂ) * Complex.I) = σ • fderiv ℝ ℓ z Complex.I := by
    rw [← Complex.real_smul, ContinuousLinearMap.map_smul]
  have hwre : |(fderiv ℝ ℓ z ((σ : ℂ) * Complex.I)).re| =
      |fderiv ℝ (fun w => (ℓ w).re) z Complex.I| := by
    rw [hw, Complex.smul_re, smul_eq_mul, abs_mul, hσ, one_mul, leadBand_fderiv_re_apply hd]
  have hwim : |(fderiv ℝ ℓ z ((σ : ℂ) * Complex.I)).im| =
      |fderiv ℝ (fun w => (ℓ w).im) z Complex.I| := by
    rw [hw, Complex.smul_im, smul_eq_mul, abs_mul, hσ, one_mul, leadBand_fderiv_im_apply hd]
  have h1 := Complex.abs_re_le_norm (Complex.exp (ℓ z) * fderiv ℝ ℓ z ((σ : ℂ) * Complex.I))
  rw [norm_mul, Complex.norm_exp] at h1
  calc _ ≤ Real.exp (ℓ z).re * ‖fderiv ℝ ℓ z ((σ : ℂ) * Complex.I)‖ := h1
    _ ≤ Real.exp (ℓ z).re * (|(fderiv ℝ ℓ z ((σ : ℂ) * Complex.I)).re| +
          |(fderiv ℝ ℓ z ((σ : ℂ) * Complex.I)).im|) :=
        mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im _) (Real.exp_pos _).le
    _ = _ := by rw [hwre, hwim]

private theorem leadBand_derivative_bound (G : AngularGeometry P) {sign : Bool} {j x : Fin m}
    (hjx : j ≤ x) {z : ℂ} (hz : z ∈ (G.room sign j).domain) :
    |(Complex.exp ((G.determination sign j).logarithm x z) *
        fderiv ℝ ((G.determination sign j).logarithm x) z
          ((lateralSign sign : ℂ) * Complex.I)).re| ≤
      Real.exp (P.referenceLog x z.re + G.error.value z.re) *
        ((1 + 2 * G.error.value z.re) * P.rate x z.re) := by
  have hd : DifferentiableAt ℝ ((G.determination sign j).logarithm x) z :=
    (((G.determination sign j).logarithm_smooth x).contDiffAt
      ((G.determination sign j).domain_open.mem_nhds (G.domain_inside sign j hz))).differentiableAt
      (by simp)
  have hstart : (G.room sign j).start < z.re := hz.1
  have hcs : (G.room sign x).start = (G.room sign j).start :=
    (G.common_start sign x).trans (G.common_start sign j).symm
  have hstart' : (G.room sign x).start < z.re := by rw [hcs]; exact hstart
  have hΛ : 0 < P.rate x z.re := G.rates_positive sign x z.re hstart'
  have hsp := G.vertical_real_speed sign j x z hjx hz
  have hang := G.angular_speed sign j x z hjx hz
  have hre := (abs_le.mp (G.angular_real sign j x z hjx hz)).2
  have hfim : |fderiv ℝ (fun w => ((G.determination sign j).logarithm x w).im) z Complex.I| ≤
      P.rate x z.re + G.error.value z.re * P.rate x z.re := by
    have h := abs_le.mp hang
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]
  have hsum : |fderiv ℝ (fun w => ((G.determination sign j).logarithm x w).re) z Complex.I| +
      |fderiv ℝ (fun w => ((G.determination sign j).logarithm x w).im) z Complex.I| ≤
      (1 + 2 * G.error.value z.re) * P.rate x z.re := by
    linarith [hsp, hfim]
  have hexp : Real.exp ((G.determination sign j).logarithm x z).re ≤
      Real.exp (P.referenceLog x z.re + G.error.value z.re) :=
    Real.exp_le_exp.mpr (by linarith)
  calc _ ≤ Real.exp ((G.determination sign j).logarithm x z).re *
        (|fderiv ℝ (fun w => ((G.determination sign j).logarithm x w).re) z Complex.I| +
          |fderiv ℝ (fun w => ((G.determination sign j).logarithm x w).im) z Complex.I|) :=
        leadBand_re_exp_deriv_le hd (leadBand_abs_lateralSign sign)
    _ ≤ Real.exp (P.referenceLog x z.re + G.error.value z.re) *
        ((1 + 2 * G.error.value z.re) * P.rate x z.re) :=
        mul_le_mul hexp hsum (by positivity) (Real.exp_pos _).le

private theorem leadBand_vertical_re_variation (G : AngularGeometry P) {sign : Bool}
    {j x : Fin m} (hjx : j ≤ x) {u h₁ h₂ : ℝ} (h12 : h₁ ≤ h₂)
    (hseg : ∀ h ∈ Icc h₁ h₂, atHeight sign u h ∈ (G.room sign j).domain) :
    |((G.determination sign j).scale x (atHeight sign u h₂)).re -
        ((G.determination sign j).scale x (atHeight sign u h₁)).re| ≤
      (h₂ - h₁) * (Real.exp (P.referenceLog x u + G.error.value u) *
        ((1 + 2 * G.error.value u) * P.rate x u)) := by
  have hbound : ∀ t ∈ Icc h₁ h₂,
      ‖(Complex.exp ((G.determination sign j).logarithm x (atHeight sign u t)) *
        fderiv ℝ ((G.determination sign j).logarithm x) (atHeight sign u t)
          ((lateralSign sign : ℂ) * Complex.I)).re‖ ≤
      Real.exp (P.referenceLog x u + G.error.value u) *
        ((1 + 2 * G.error.value u) * P.rate x u) := by
    intro t ht
    have h := leadBand_derivative_bound G hjx (hseg t ht)
    rw [leadBand_atHeight_re] at h
    rw [Real.norm_eq_abs]
    exact h
  have hderiv : ∀ t ∈ Icc h₁ h₂,
      HasDerivWithinAt (fun s : ℝ => ((G.determination sign j).scale x (atHeight sign u s)).re)
        ((Complex.exp ((G.determination sign j).logarithm x (atHeight sign u t)) *
          fderiv ℝ ((G.determination sign j).logarithm x) (atHeight sign u t)
            ((lateralSign sign : ℂ) * Complex.I)).re) (Icc h₁ h₂) t :=
    fun t ht => (leadBand_re_scale_hasDerivAt G (hseg t ht)).hasDerivWithinAt
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc h₁ h₂)
    (left_mem_Icc.mpr h12) (right_mem_Icc.mpr h12)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h12)] at key
  exact key.trans_eq (mul_comm _ _)

private theorem leadBand_exp_le_six_fifths {e : ℝ} (he : e ≤ 1 / 10) :
    Real.exp e ≤ 6 / 5 := by
  have hexp_neg : -e + 1 ≤ Real.exp (-e) := Real.add_one_le_exp (-e)
  have hprod : Real.exp e * Real.exp (-e) = 1 := by
    rw [← Real.exp_add]
    simp
  have hpos : 0 < Real.exp e := Real.exp_pos e
  have h2 : Real.exp e * (-e + 1) ≤ Real.exp e * Real.exp (-e) :=
    mul_le_mul_of_nonneg_left hexp_neg hpos.le
  have h3 : Real.exp e * (9 / 10) ≤ Real.exp e * (-e + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hpos.le
  linarith

private theorem leadBand_speed_bound {Lx L e Λx Λi : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1 / 10)
    (hL : Lx ≤ L) (hΛx : 0 ≤ Λx) (hΛ : Λx ≤ Λi) :
    Real.exp (Lx + e) * ((1 + 2 * e) * Λx) ≤ 36 / 25 * Real.exp L * Λi := by
  have hexp6 := leadBand_exp_le_six_fifths he
  have h1 : Real.exp (Lx + e) ≤ Real.exp L * (6 / 5) := by
    rw [Real.exp_add]
    exact mul_le_mul (Real.exp_le_exp.mpr hL) hexp6 (Real.exp_pos _).le (Real.exp_pos _).le
  have h2 : (1 + 2 * e) * Λx ≤ 6 / 5 * Λi := by
    have h2a : (1 + 2 * e) * Λx ≤ 6 / 5 * Λx := mul_le_mul_of_nonneg_right (by linarith) hΛx
    have h2b : 6 / 5 * Λx ≤ 6 / 5 * Λi := mul_le_mul_of_nonneg_left hΛ (by norm_num)
    linarith
  have h3 : 0 ≤ (1 + 2 * e) * Λx := mul_nonneg (by linarith) hΛx
  calc Real.exp (Lx + e) * ((1 + 2 * e) * Λx)
      ≤ (Real.exp L * (6 / 5)) * (6 / 5 * Λi) :=
        mul_le_mul h1 h2 h3 (mul_pos (Real.exp_pos _) (by norm_num)).le
    _ = 36 / 25 * Real.exp L * Λi := by ring

private theorem leadBand_var_bound {δ sw C Λ A E B : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 2 * sw)
    (hC : 0 < C) (hΛ : 0 < Λ) (hA : 0 < A) (hsw : sw ≤ 2 / (C * Λ * A))
    (hE : 0 ≤ E) (hB : B ≤ 36 / 25 * E * Λ) :
    δ * B ≤ 6 * E / (C * A) := by
  have hCA : 0 < C * A := mul_pos hC hA
  have hQ : 0 < C * Λ * A := mul_pos (mul_pos hC hΛ) hA
  have hsw' : sw * (C * Λ * A) ≤ 2 := (le_div_iff₀ hQ).mp hsw
  rw [le_div_iff₀ hCA]
  have h1 : δ * B * (C * A) ≤ δ * (36 / 25 * E * Λ) * (C * A) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hδ0) hCA.le
  have h2 : δ * (C * Λ * A) ≤ 2 * sw * (C * Λ * A) := mul_le_mul_of_nonneg_right hδ hQ.le
  have h3 : δ * (36 / 25 * E * Λ) * (C * A) = 36 / 25 * E * (δ * (C * Λ * A)) := by ring
  have h4 : δ * (C * Λ * A) ≤ 4 := by linarith
  have h5 : 36 / 25 * E * (δ * (C * Λ * A)) ≤ 36 / 25 * E * 4 :=
    mul_le_mul_of_nonneg_left h4 (mul_nonneg (by norm_num) hE)
  linarith

private theorem leadBand_mu_bound {L K C E s : ℝ} {bp : ℕ} (hL8 : 8 * (1 + K) ≤ L)
    (hK0 : 0 ≤ K) (hC : 0 < C) (hE : 0 ≤ E) (hs : 0 ≤ s) (hpow : s + 2 ≤ (bp : ℝ)) :
    (1 + K) * (6 * E / (C * (1 + L) ^ bp)) ≤ E / (C * Real.rpow L (s + 1)) := by
  have hL0 : 0 < L := by linarith
  have hBnn : 0 ≤ Real.rpow L (s + 1) := Real.rpow_nonneg hL0.le _
  have hBpos : 0 < Real.rpow L (s + 1) := Real.rpow_pos_of_pos hL0 _
  have hA1 : (1 + L) ^ (s + 2) ≤ (1 + L) ^ (bp : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hpow
  have hA2 : (1 + L) ^ (bp : ℝ) = (1 + L) ^ bp := Real.rpow_natCast _ _
  have hA3 : (1 + L) ^ (s + 2) = (1 + L) ^ (s + 1) * (1 + L) := by
    rw [show s + 2 = (s + 1) + 1 by ring, Real.rpow_add (show (0 : ℝ) < 1 + L by linarith),
      Real.rpow_one]
  have hB1 : Real.rpow L (s + 1) ≤ (1 + L) ^ (s + 1) :=
    Real.rpow_le_rpow hL0.le (by linarith) (by linarith)
  have h1 : Real.rpow L (s + 1) * (8 * (1 + K)) ≤ Real.rpow L (s + 1) * (1 + L) :=
    mul_le_mul_of_nonneg_left (by linarith) hBnn
  have h2 : Real.rpow L (s + 1) * (1 + L) ≤ (1 + L) ^ (s + 1) * (1 + L) :=
    mul_le_mul_of_nonneg_right hB1 (by linarith)
  have h3 : 0 ≤ (1 + K) * Real.rpow L (s + 1) := mul_nonneg (by linarith) hBnn
  have hkey : 6 * (1 + K) * Real.rpow L (s + 1) ≤ (1 + L) ^ bp := by
    linarith
  have hC' : 0 < C * (1 + L) ^ bp := mul_pos hC (pow_pos (by linarith) _)
  have hD : 0 < C * Real.rpow L (s + 1) := mul_pos hC hBpos
  rw [← mul_div_assoc, div_le_div_iff₀ hC' hD]
  have hEC : 0 ≤ E * C := mul_nonneg hE hC.le
  nlinarith [mul_le_mul_of_nonneg_left hkey hEC]

/- Proof sketch. Let `u := z.re`, `h := signedHeight sign z`, `s := side u`, `zs := atHeight sign u s` (in the room: `ordered`, `side_positive`, `collar_positive`), `L := P.referenceLog i u ≥ 1` (`reference_positive`), `C := G.constant`. `inward_buffer` at `zs` (`signedHeight_atHeight`): `sideWeight ∑_{l'>i} Re Z_l'(zs) + μ ≤ Re Z_i(zs)`, `μ := exp L / (C rpow L (sidePower + 1))`, and `Re Z_l' > 0` there (`retained_buffer`). Vertical segment `[s, h]` lies in the room (heights between `lower < s` and `h < upper`). `bandScale_re_vertical_le` for `x = i, l` and `h - s < upper - s ≤ 2 sideWidth ≤ 4/(C Λ_i (1+L)^bufferPower)` (`hup`, `hsw`), with `exp e ≤ 11/10`, `1 + 2e ≤ 6/5`, `Λ_l < Λ_i` (`real_rate_order`), `L_l ≤ L` (`hgap`): both changes are `≤ ρ := 6 exp L / (C (1+L)^bufferPower)`. Since `bufferPower ≥ sidePower + 2` and `1 + L ≥ 8(1+K)`: `(1+L)^bufferPower ≥ (1+L) * rpow L (sidePower+1) ≥ 8 (1+K) rpow L (sidePower+1)` (`Real.rpow_le_rpow_of_exponent_le`, `Real.rpow_natCast`, `Real.rpow_add`), so `(1 + K) ρ ≤ μ`. Then `K Re Z_l(z) ≤ K Re Z_l(zs) + K ρ ≤ (Re Z_i(zs) - μ) + K ρ ≤ Re Z_i(z) + ρ - μ + K ρ ≤ Re Z_i(z)` (`K ≤ sideWeight`, `Re Z_l(zs) ≤ ∑`). -/
/-- In the short room above the leading band's side, the side buffer at the side point pays the vertical variation of the scales, so later real parts stay below the leading one divided by any weight up to the side weight. -/
theorem leadBand_ratio_aboveSide (G : AngularGeometry P) {sign : Bool} {i l : Fin m}
    (hil : i < l) {z : ℂ} (hz : z ∈ (G.room sign i).domain)
    (hside : (G.room sign i).side z.re < signedHeight sign z)
    (hup : (G.room sign i).upper z.re ≤
      (G.room sign i).side z.re + 2 * (G.room sign i).sideWidth z.re)
    (hsw : (G.room sign i).sideWidth z.re ≤
      2 / (G.constant * P.rate i z.re * (1 + P.referenceLog i z.re) ^ G.bufferPower))
    (hpow : G.sidePower + 2 ≤ G.bufferPower)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : K ≤ G.sideWeight) (he : G.error.value z.re ≤ 1 / 10)
    (hgap : P.referenceLog l z.re ≤ P.referenceLog i z.re)
    (hL : 8 * (1 + K) ≤ P.referenceLog i z.re) :
    K * ((G.determination sign i).scale l z).re ≤ ((G.determination sign i).scale i z).re := by
  have hstart : (G.room sign i).start < z.re := hz.1
  have hhi : signedHeight sign z < (G.room sign i).upper z.re := hz.2.2
  have hord := (G.room sign i).ordered z.re hstart
  have hswpos := (G.room sign i).side_positive z.re hstart
  have hcwpos := (G.room sign i).collar_positive z.re hstart
  have hΛi : 0 < P.rate i z.re := G.rates_positive sign i z.re hstart
  have hE0 : 0 ≤ G.error.value z.re := G.error.nonnegative z.re
  have hcs_l : (G.room sign l).start = (G.room sign i).start :=
    (G.common_start sign l).trans (G.common_start sign i).symm
  have hstart_l : (G.room sign l).start < z.re := by rw [hcs_l]; exact hstart
  have hΛl : 0 < P.rate l z.re := G.rates_positive sign l z.re hstart_l
  have hrate : P.rate l z.re < P.rate i z.re := G.real_rate_order sign i i l z.re hstart hil
  have hlow_side : (G.room sign i).lower z.re < (G.room sign i).side z.re := by
    linarith [hord.1, hord.2.1]
  have hPs : ∀ (l' : Fin m) (u : ℝ), P.scale l' u = Real.exp (P.referenceLog l' u) :=
    fun _ _ => rfl
  have hzs_re : (atHeight sign z.re ((G.room sign i).side z.re)).re = z.re :=
    leadBand_atHeight_re sign z.re _
  have hzs_h : signedHeight sign (atHeight sign z.re ((G.room sign i).side z.re)) =
      (G.room sign i).side z.re := leadBand_signedHeight_atHeight sign z.re _
  have hzs_dom : atHeight sign z.re ((G.room sign i).side z.re) ∈ (G.room sign i).domain := by
    refine ⟨(by rw [hzs_re]; exact hstart), ?_, ?_⟩
    · rw [hzs_re, hzs_h]; exact hlow_side
    · rw [hzs_re, hzs_h]; linarith [hord.2.2]
  have hinward := G.inward_buffer sign i (atHeight sign z.re ((G.room sign i).side z.re))
    hzs_dom (le_of_eq (by rw [hzs_h, hzs_re]))
  rw [hzs_re, hPs] at hinward
  have hrb : ∀ l' : Fin m, i < l' → 0 ≤ ((G.determination sign i).scale l'
      (atHeight sign z.re ((G.room sign i).side z.re))).re := by
    intro l' hl'
    have h := G.retained_buffer sign i l' (atHeight sign z.re ((G.room sign i).side z.re))
      hl'.le hzs_dom
    rw [hzs_re] at h
    have hL' := G.reference_positive sign i l' z.re hstart
    have hsc : 0 ≤ P.scale l' z.re := (Real.exp_pos _).le
    exact le_trans (div_nonneg hsc (pow_nonneg (by linarith) _)) h
  have hnn : ∀ l' ∈ Finset.univ.filter (i < ·), 0 ≤ ((G.determination sign i).scale l'
      (atHeight sign z.re ((G.room sign i).side z.re))).re :=
    fun l' hl' => hrb l' (Finset.mem_filter.mp hl').2
  have hsingle : ((G.determination sign i).scale l
      (atHeight sign z.re ((G.room sign i).side z.re))).re ≤
      ∑ l' ∈ Finset.univ.filter (i < ·), ((G.determination sign i).scale l'
        (atHeight sign z.re ((G.room sign i).side z.re))).re :=
    Finset.single_le_sum (f := fun l' : Fin m => ((G.determination sign i).scale l'
      (atHeight sign z.re ((G.room sign i).side z.re))).re) hnn
      (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hil⟩)
  have hsum_nn : 0 ≤ ∑ l' ∈ Finset.univ.filter (i < ·), ((G.determination sign i).scale l'
      (atHeight sign z.re ((G.room sign i).side z.re))).re :=
    Finset.sum_nonneg hnn
  have hKZ := le_trans (mul_le_mul_of_nonneg_left hsingle hK0)
    (mul_le_mul_of_nonneg_right hK hsum_nn)
  have hseg : ∀ t ∈ Icc ((G.room sign i).side z.re) (signedHeight sign z),
      atHeight sign z.re t ∈ (G.room sign i).domain := by
    intro t ht
    refine ⟨(by rw [leadBand_atHeight_re]; exact hstart), ?_, ?_⟩
    · rw [leadBand_atHeight_re, leadBand_signedHeight_atHeight]; linarith [ht.1]
    · rw [leadBand_atHeight_re, leadBand_signedHeight_atHeight]; linarith [ht.2]
  have hvI := leadBand_vertical_re_variation G (le_refl i) hside.le hseg
  have hvL := leadBand_vertical_re_variation G hil.le hside.le hseg
  rw [leadBand_atHeight_signedHeight] at hvI hvL
  have hδ0 : 0 ≤ signedHeight sign z - (G.room sign i).side z.re := by linarith
  have hδ2 : signedHeight sign z - (G.room sign i).side z.re ≤
      2 * (G.room sign i).sideWidth z.re := by linarith
  have hA : 0 < (1 + P.referenceLog i z.re) ^ G.bufferPower := pow_pos (by linarith) _
  have hEpos : 0 ≤ Real.exp (P.referenceLog i z.re) := (Real.exp_pos _).le
  have hρI := leadBand_var_bound hδ0 hδ2 G.constant_positive hΛi hA hsw hEpos
    (leadBand_speed_bound hE0 he (le_refl _) hΛi.le (le_refl _))
  have hρL := leadBand_var_bound hδ0 hδ2 G.constant_positive hΛi hA hsw hEpos
    (leadBand_speed_bound hE0 he hgap hΛl.le hrate.le)
  have hvI' := (abs_le.mp (hvI.trans hρI)).1
  have hvL' := (abs_le.mp (hvL.trans hρL)).2
  have hμ := leadBand_mu_bound hL hK0 G.constant_positive hEpos
    (by linarith [G.sidePower_lower]) hpow
  have hKL := mul_le_mul_of_nonneg_left hvL' hK0
  linarith [hKL, hKZ, hinward, hvI', hμ]

end Hilbert16.OneRateLayers
