import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.KeptRoomPoints
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonGoodsPhases
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonGoodsRooms
/-! # The barrier of a band along a vertical line

On a vertical line through the room of a band, above its good contour and far out, the real part of the barrier of the
band (at the side weight and power of the geometry) strictly decreases with the height: its own scale turns at the
angular speed while it is nearly vertical, the later scales are exponentially smaller, and the power term carries the
inverse power of the logarithm. So a point of the room above the good contour at which the barrier exceeds the error
lies strictly below the side: at the side the side-defining function vanishes, and it is within the error of the
barrier.
Source: `02-flags.tex:581–634,672–690`; `03-separation.tex:50–56`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.FirstLeafProbeFamilies.CollarComparison.Goods

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The band logarithms along a vertical line through the room have the derivative of the logarithm in the direction
`lateralSign sign * I`. -/
theorem hasDerivAt_logarithm_vertical (G : AngularGeometry P) {sign : Bool} {j l : Fin m} {u v : ℝ}
    (hv : atHeight sign u v ∈ (G.room sign j).domain) :
    HasDerivAt (fun t => (G.determination sign j).logarithm l (atHeight sign u t))
      (fderiv ℝ ((G.determination sign j).logarithm l) (atHeight sign u v)
        ((lateralSign sign : ℂ) * Complex.I)) v := by
  have hlog := ((G.determination sign j).logarithm_smooth l).contDiffAt
    ((G.determination sign j).domain_open.mem_nhds (G.domain_inside sign j hv))
  have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 v := by
    simpa using! (Complex.ofRealCLM.hasDerivAt (x := v))
  have hatt : HasDerivAt (fun t => atHeight sign u t) ((lateralSign sign : ℂ) * Complex.I) v := by
    simpa [atHeight, mul_comm, mul_left_comm, mul_assoc] using
      (hof.mul_const ((lateralSign sign : ℂ) * Complex.I)).const_add (u : ℂ)
  exact (hlog.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt v hatt

/-- The derivative of a band logarithm in the direction `lateralSign sign * I` has real part `lateralSign sign` times
the vertical derivative of its real part and imaginary part `lateralSign sign` times that of its imaginary part. -/
theorem fderiv_logarithm_vertical_parts (G : AngularGeometry P) {sign : Bool} {j l : Fin m} {z : ℂ}
    (hz : z ∈ (G.room sign j).domain) :
    (fderiv ℝ ((G.determination sign j).logarithm l) z ((lateralSign sign : ℂ) * Complex.I)).re =
        lateralSign sign * fderiv ℝ (fun w => ((G.determination sign j).logarithm l w).re) z Complex.I ∧
      (fderiv ℝ ((G.determination sign j).logarithm l) z ((lateralSign sign : ℂ) * Complex.I)).im =
        lateralSign sign * fderiv ℝ (fun w => ((G.determination sign j).logarithm l w).im) z Complex.I := by
  have hlog := ((G.determination sign j).logarithm_smooth l).contDiffAt
    ((G.determination sign j).domain_open.mem_nhds (G.domain_inside sign j hz))
  have hd : DifferentiableAt ℝ ((G.determination sign j).logarithm l) z := hlog.differentiableAt (by simp)
  have hre : fderiv ℝ (fun w => ((G.determination sign j).logarithm l w).re) z =
      Complex.reCLM.comp (fderiv ℝ ((G.determination sign j).logarithm l) z) :=
    (Complex.reCLM.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  have him : fderiv ℝ (fun w => ((G.determination sign j).logarithm l w).im) z =
      Complex.imCLM.comp (fderiv ℝ ((G.determination sign j).logarithm l) z) :=
    (Complex.imCLM.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  have hsmul : ((lateralSign sign : ℂ) * Complex.I) = (lateralSign sign) • Complex.I := by
    rw [Complex.real_smul]
  rw [hre, him, hsmul, ContinuousLinearMap.map_smul]
  simp [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]

/-- The barrier of a band written with exponentials: the power term is `exp (f_j - K log f_j)`. -/
theorem barrier_eq_exp (B : BandDetermination P) (j : Fin m) (A K : ℝ) (z : ℂ) :
    B.barrier j A K z = Complex.exp (B.logarithm j z) -
      (A : ℂ) * ∑ i ∈ Finset.univ.filter (j < ·), Complex.exp (B.logarithm i z) -
      Complex.exp (B.logarithm j z - (K : ℂ) * Complex.log (B.logarithm j z)) := by
  unfold BandDetermination.barrier BandDetermination.scale
  rw [Complex.exp_sub]

/-- The derivative of the barrier along a vertical line through the room, where the logarithm of the band lies in the
slit plane. -/
theorem hasDerivAt_barrier_vertical (G : AngularGeometry P) {sign : Bool} {j : Fin m} {u v : ℝ} (A K : ℝ)
    (hv : atHeight sign u v ∈ (G.room sign j).domain)
    (slit : (G.determination sign j).logarithm j (atHeight sign u v) ∈ Complex.slitPlane) :
    HasDerivAt (fun t => (G.determination sign j).barrier j A K (atHeight sign u t))
      (Complex.exp ((G.determination sign j).logarithm j (atHeight sign u v)) *
          fderiv ℝ ((G.determination sign j).logarithm j) (atHeight sign u v) ((lateralSign sign : ℂ) * Complex.I) -
        (A : ℂ) * ∑ i ∈ Finset.univ.filter (j < ·),
          Complex.exp ((G.determination sign j).logarithm i (atHeight sign u v)) *
            fderiv ℝ ((G.determination sign j).logarithm i) (atHeight sign u v)
              ((lateralSign sign : ℂ) * Complex.I) -
        Complex.exp ((G.determination sign j).logarithm j (atHeight sign u v) -
            (K : ℂ) * Complex.log ((G.determination sign j).logarithm j (atHeight sign u v))) *
          (fderiv ℝ ((G.determination sign j).logarithm j) (atHeight sign u v) ((lateralSign sign : ℂ) * Complex.I) -
            (K : ℂ) * (fderiv ℝ ((G.determination sign j).logarithm j) (atHeight sign u v)
              ((lateralSign sign : ℂ) * Complex.I) /
                (G.determination sign j).logarithm j (atHeight sign u v)))) v := by
  have hfun : (fun t => (G.determination sign j).barrier j A K (atHeight sign u t)) = fun t =>
      Complex.exp ((G.determination sign j).logarithm j (atHeight sign u t)) -
        (A : ℂ) * ∑ i ∈ Finset.univ.filter (j < ·),
          Complex.exp ((G.determination sign j).logarithm i (atHeight sign u t)) -
        Complex.exp ((G.determination sign j).logarithm j (atHeight sign u t) -
          (K : ℂ) * Complex.log ((G.determination sign j).logarithm j (atHeight sign u t))) :=
    funext fun t => barrier_eq_exp _ j A K _
  rw [hfun]
  have hj := hasDerivAt_logarithm_vertical G (l := j) hv
  have hsum : HasDerivAt (fun t => ∑ i ∈ Finset.univ.filter (j < ·),
      Complex.exp ((G.determination sign j).logarithm i (atHeight sign u t)))
      (∑ i ∈ Finset.univ.filter (j < ·),
        Complex.exp ((G.determination sign j).logarithm i (atHeight sign u v)) *
          fderiv ℝ ((G.determination sign j).logarithm i) (atHeight sign u v)
            ((lateralSign sign : ℂ) * Complex.I)) v :=
    HasDerivAt.fun_sum fun i _ => (hasDerivAt_logarithm_vertical G (l := i) hv).cexp
  have hlog := hj.clog_real slit
  have hpow := (hj.sub (hlog.const_mul (K : ℂ))).cexp
  have := (hj.cexp.sub (hsum.const_mul (A : ℂ))).sub hpow
  convert this using 2

/-- The real part of an exponential times a number. -/
theorem re_exp_mul (f d : ℂ) :
    (Complex.exp f * d).re = Real.exp f.re * (Real.cos f.im * d.re - Real.sin f.im * d.im) := by
  rw [Complex.mul_re, Complex.exp_re, Complex.exp_im]
  ring

/-- Above the good contour of a band, far out (error at most `1/10`, rate at least twice the angle), the phase of the
band has sine at least `4 / 5`. -/
theorem sin_phase_ge_of_above_good (G : AngularGeometry P) {sign : Bool} {j : Fin m} {u v : ℝ}
    (hv : atHeight sign u v ∈ (G.room sign j).domain) (hgood : (G.room sign j).good u ≤ v)
    (herr : G.error.value u ≤ 1 / 10) (hrate : 2 * G.epsilon j ≤ P.rate j u) :
    4 / 5 ≤ Real.sin (ecPhase G sign j j u v) := by
  have hu : (G.room sign j).start < u := by simpa only [ec_atHeight_re] using hv.1
  have herr1 : G.error.value u < 1 := by linarith
  obtain ⟨posG, ltG, cosG⟩ := KeptRoomPoints.good_phase_facts G sign j hu
  have hΛ : 0 < P.rate j u := G.rates_positive sign j u hu
  have hcosG : Real.cos (ecPhase G sign j j u ((G.room sign j).good u)) ≤ 1 / 2 := by
    rw [cosG, div_le_iff₀ hΛ]
    linarith
  obtain ⟨-, hslice⟩ := KeptRoomPoints.slice_of_mem hv
  obtain ⟨-, hgslice⟩ := KeptRoomPoints.slice_of_mem (ec_good_height_mem_band (G.room sign j) hu)
  have hmono := (ec_phase_strictMonoOn G hu (le_refl j) herr1).monotoneOn hgslice hslice hgood
  have hlt := ec_phase_lt_pi_div_two G hv (le_refl j) herr1
  have hcos : Real.cos (ecPhase G sign j j u v) ≤ 1 / 2 :=
    (Real.cos_le_cos_of_nonneg_of_le_pi posG.le (by linarith [Real.pi_pos]) hmono).trans hcosG
  have hφ0 : 0 ≤ ecPhase G sign j j u v := posG.le.trans hmono
  have hsin0 : 0 ≤ Real.sin (ecPhase G sign j j u v) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [Real.pi_pos])
  have hcos0 : 0 ≤ Real.cos (ecPhase G sign j j u v) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hlt.le⟩
  have hsq := Real.sin_sq_add_cos_sq (ecPhase G sign j j u v)
  nlinarith

/-- The real part of the own term of the derivative of the barrier: `exp (Re f_j) (σ α cos φ - β sin φ)`, with `α`, `β`
the vertical derivatives of the real and imaginary parts of the logarithm and `φ` the phase. -/
theorem own_term_re (G : AngularGeometry P) {sign : Bool} {j : Fin m} {u v : ℝ}
    (hv : atHeight sign u v ∈ (G.room sign j).domain) :
    (Complex.exp ((G.determination sign j).logarithm j (atHeight sign u v)) *
        fderiv ℝ ((G.determination sign j).logarithm j) (atHeight sign u v)
          ((lateralSign sign : ℂ) * Complex.I)).re =
      Real.exp ((G.determination sign j).logarithm j (atHeight sign u v)).re *
        (lateralSign sign * fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).re) (atHeight sign u v)
            Complex.I * Real.cos (ecPhase G sign j j u v) -
          fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im) (atHeight sign u v) Complex.I *
            Real.sin (ecPhase G sign j j u v)) := by
  obtain ⟨hre, him⟩ := fderiv_logarithm_vertical_parts G (l := j) hv
  rw [re_exp_mul, hre, him]
  unfold ecPhase
  cases sign <;> simp [lateralSign, Real.sin_neg, Real.cos_neg] <;> ring

/-- The vertical derivative of a later band logarithm is at most `(1 + 2 e) Λ_l`. -/
theorem norm_fderiv_vertical_le (G : AngularGeometry P) {sign : Bool} {j l : Fin m} {u v : ℝ} (hjl : j ≤ l)
    (hv : atHeight sign u v ∈ (G.room sign j).domain) :
    ‖fderiv ℝ ((G.determination sign j).logarithm l) (atHeight sign u v) ((lateralSign sign : ℂ) * Complex.I)‖ ≤
      (1 + 2 * G.error.value u) * P.rate l u := by
  obtain ⟨hre, him⟩ := fderiv_logarithm_vertical_parts G (l := l) hv
  have hα := G.vertical_real_speed sign j l (atHeight sign u v) hjl hv
  have hβ := G.angular_speed sign j l (atHeight sign u v) hjl hv
  rw [ec_atHeight_re] at hα hβ
  have hσ : |lateralSign sign| = 1 := by cases sign <;> simp [lateralSign]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [hre, him, abs_mul, abs_mul, hσ, one_mul, one_mul]
  have hβ' : |fderiv ℝ (fun w => ((G.determination sign j).logarithm l w).im) (atHeight sign u v) Complex.I| ≤
      (1 + G.error.value u) * P.rate l u := by
    have := abs_sub_abs_le_abs_sub
      (fderiv ℝ (fun w => ((G.determination sign j).logarithm l w).im) (atHeight sign u v) Complex.I) (P.rate l u)
    have hrate : 0 ≤ P.rate l u := by
      have hu : (G.room sign j).start < u := by simpa only [ec_atHeight_re] using hv.1
      exact (G.rates_positive sign l u (by rwa [G.common_start] at hu ⊢)).le
    rw [abs_of_nonneg hrate] at this
    nlinarith
  nlinarith

/-- The norm of the power term `exp (f - K log f)` is `exp (Re f) exp (-K log ‖f‖)`. -/
theorem norm_exp_sub_log (f : ℂ) (K : ℝ) :
    ‖Complex.exp (f - (K : ℂ) * Complex.log f)‖ = Real.exp f.re * Real.exp (-K * Real.log ‖f‖) := by
  rw [Complex.norm_exp, ← Real.exp_add]
  congr 1
  simp [Complex.sub_re, Complex.mul_re, Complex.log_re]
  ring

/-- The own term of the derivative of the barrier where the phase has sine at least `4 / 5`, far out: at most
`exp (Re f_j) (e Λ - (1 - e) Λ (4 / 5))`. -/
theorem own_term_le_of_sin (G : AngularGeometry P) {sign : Bool} {j : Fin m} {u v : ℝ}
    (hv : atHeight sign u v ∈ (G.room sign j).domain) (herr : G.error.value u ≤ 1 / 10)
    (hsin : 4 / 5 ≤ Real.sin (ecPhase G sign j j u v)) :
    (Complex.exp ((G.determination sign j).logarithm j (atHeight sign u v)) *
        fderiv ℝ ((G.determination sign j).logarithm j) (atHeight sign u v)
          ((lateralSign sign : ℂ) * Complex.I)).re ≤
      Real.exp ((G.determination sign j).logarithm j (atHeight sign u v)).re *
        (G.error.value u * P.rate j u - (1 - G.error.value u) * P.rate j u * (4 / 5)) := by
  have hu : (G.room sign j).start < u := by simpa only [ec_atHeight_re] using hv.1
  have hΛ : 0 < P.rate j u := G.rates_positive sign j u hu
  have he0 : 0 ≤ G.error.value u := G.error.nonnegative u
  have hα := G.vertical_real_speed sign j j (atHeight sign u v) le_rfl hv
  have hβ := G.angular_speed sign j j (atHeight sign u v) le_rfl hv
  rw [ec_atHeight_re] at hα hβ
  rw [own_term_re G hv]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hσ : |lateralSign sign| = 1 := by cases sign <;> simp [lateralSign]
  generalize fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).re) (atHeight sign u v) Complex.I = α
    at hα ⊢
  generalize fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im) (atHeight sign u v) Complex.I = β
    at hβ ⊢
  generalize ecPhase G sign j j u v = φ at hsin ⊢
  generalize G.error.value u = e at he0 herr hα hβ ⊢
  generalize P.rate j u = Λ at hΛ hα hβ ⊢
  have hβlow : (1 - e) * Λ ≤ β := by
    have := (abs_le.mp hβ).1
    linarith
  have hσcos : lateralSign sign * α * Real.cos φ ≤ e * Λ := by
    have h1 : |lateralSign sign * α * Real.cos φ| ≤ |α| := by
      rw [abs_mul, abs_mul, hσ, one_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    linarith [le_abs_self (lateralSign sign * α * Real.cos φ)]
  have h1 : 0 ≤ (1 - e) * Λ := by nlinarith
  have hb : (1 - e) * Λ * (4 / 5) ≤ β * Real.sin φ := by
    calc (1 - e) * Λ * (4 / 5) ≤ β * (4 / 5) := by nlinarith
      _ ≤ β * Real.sin φ := mul_le_mul_of_nonneg_left hsin (by linarith)
  linarith

/-- The own term of the derivative of the barrier, above the good contour and far out: at most
`exp (Re f_j) (e Λ - (1 - e) Λ (4 / 5))`. -/
theorem own_term_le (G : AngularGeometry P) {sign : Bool} {j : Fin m} {u v : ℝ}
    (hv : atHeight sign u v ∈ (G.room sign j).domain) (hgood : (G.room sign j).good u ≤ v)
    (herr : G.error.value u ≤ 1 / 10) (hrate : 2 * G.epsilon j ≤ P.rate j u) :
    (Complex.exp ((G.determination sign j).logarithm j (atHeight sign u v)) *
        fderiv ℝ ((G.determination sign j).logarithm j) (atHeight sign u v)
          ((lateralSign sign : ℂ) * Complex.I)).re ≤
      Real.exp ((G.determination sign j).logarithm j (atHeight sign u v)).re *
        (G.error.value u * P.rate j u - (1 - G.error.value u) * P.rate j u * (4 / 5)) :=
  own_term_le_of_sin G hv herr (sin_phase_ge_of_above_good G hv hgood herr hrate)

/-- The later terms of the derivative of the barrier at a weight `A ≥ 0`, far out: at most a quarter of
`exp (Re f_j) Λ (1 + 2 e)`. -/
theorem later_terms_le_weight (G : AngularGeometry P) {sign : Bool} {j : Fin m} {u v : ℝ} (A : ℝ) (hA : 0 ≤ A)
    (hv : atHeight sign u v ∈ (G.room sign j).domain)
    (hgap : ∀ i, j < i → 4 * m * A * Real.exp (P.referenceLog i u - P.referenceLog j u + 1 / 5) ≤ 1)
    (herr : G.error.value u ≤ 1 / 10) :
    -(A * (∑ i ∈ Finset.univ.filter (j < ·),
        Complex.exp ((G.determination sign j).logarithm i (atHeight sign u v)) *
          fderiv ℝ ((G.determination sign j).logarithm i) (atHeight sign u v)
            ((lateralSign sign : ℂ) * Complex.I)).re) ≤
      Real.exp ((G.determination sign j).logarithm j (atHeight sign u v)).re * P.rate j u *
        (1 + 2 * G.error.value u) / 4 := by
  have hu : (G.room sign j).start < u := by simpa only [ec_atHeight_re] using hv.1
  have hΛ : 0 < P.rate j u := G.rates_positive sign j u hu
  have he0 : 0 ≤ G.error.value u := G.error.nonnegative u
  have hA0 : 0 ≤ A := hA
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (Fin.pos j)
  have hrealj := G.angular_real sign j j (atHeight sign u v) le_rfl hv
  rw [ec_atHeight_re] at hrealj
  have hterm : ∀ i ∈ Finset.univ.filter (j < ·),
      -(A * (Complex.exp ((G.determination sign j).logarithm i (atHeight sign u v)) *
          fderiv ℝ ((G.determination sign j).logarithm i) (atHeight sign u v)
            ((lateralSign sign : ℂ) * Complex.I)).re) ≤
        Real.exp ((G.determination sign j).logarithm j (atHeight sign u v)).re * P.rate j u *
          (1 + 2 * G.error.value u) / (4 * m) := by
    intro i hi
    have hji : j < i := (Finset.mem_filter.mp hi).2
    have hnorm := norm_fderiv_vertical_le G hji.le hv
    have hreal := G.angular_real sign j i (atHeight sign u v) hji.le hv
    rw [ec_atHeight_re] at hreal
    have hrate_i : P.rate i u ≤ P.rate j u := (G.real_rate_order sign j j i u hu hji).le
    have hre_le : -(Complex.exp ((G.determination sign j).logarithm i (atHeight sign u v)) *
        fderiv ℝ ((G.determination sign j).logarithm i) (atHeight sign u v)
          ((lateralSign sign : ℂ) * Complex.I)).re ≤
        Real.exp ((G.determination sign j).logarithm i (atHeight sign u v)).re *
          ((1 + 2 * G.error.value u) * P.rate j u) := by
      refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ?_)
      rw [norm_mul, Complex.norm_exp]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact hnorm.trans (mul_le_mul_of_nonneg_left hrate_i (by linarith))
    have hexp : A * Real.exp ((G.determination sign j).logarithm i (atHeight sign u v)).re ≤
        Real.exp ((G.determination sign j).logarithm j (atHeight sign u v)).re / (4 * m) := by
      have hgi := hgap i hji
      have h1 : ((G.determination sign j).logarithm i (atHeight sign u v)).re ≤
          ((G.determination sign j).logarithm j (atHeight sign u v)).re +
            (P.referenceLog i u - P.referenceLog j u + 1 / 5) := by
        have := (abs_le.mp hreal).2
        have := (abs_le.mp hrealj).1
        linarith
      have h2 : Real.exp ((G.determination sign j).logarithm i (atHeight sign u v)).re ≤
          Real.exp ((G.determination sign j).logarithm j (atHeight sign u v)).re *
            Real.exp (P.referenceLog i u - P.referenceLog j u + 1 / 5) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr h1
      rw [le_div_iff₀ (by positivity)]
      have h3 := mul_le_mul_of_nonneg_left h2 hA0
      have hE := Real.exp_pos ((G.determination sign j).logarithm j (atHeight sign u v)).re
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hre_le hA0
    have hfac : 0 ≤ (1 + 2 * G.error.value u) * P.rate j u := by nlinarith
    have hmul2 := mul_le_mul_of_nonneg_right hexp hfac
    have heq : -(A * (Complex.exp ((G.determination sign j).logarithm i (atHeight sign u v)) *
        fderiv ℝ ((G.determination sign j).logarithm i) (atHeight sign u v)
          ((lateralSign sign : ℂ) * Complex.I)).re) =
        A * -(Complex.exp ((G.determination sign j).logarithm i (atHeight sign u v)) *
          fderiv ℝ ((G.determination sign j).logarithm i) (atHeight sign u v)
            ((lateralSign sign : ℂ) * Complex.I)).re := by ring
    rw [heq]
    calc _ ≤ _ := hmul
      _ = (A * Real.exp ((G.determination sign j).logarithm i (atHeight sign u v)).re) *
            ((1 + 2 * G.error.value u) * P.rate j u) := by ring
      _ ≤ _ := hmul2
      _ = _ := by ring
  rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ.filter (fun i : Fin m => j < i)).card : ℝ) ≤ m := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (j < ·)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have hnonneg : 0 ≤ Real.exp ((G.determination sign j).logarithm j (atHeight sign u v)).re * P.rate j u *
      (1 + 2 * G.error.value u) / (4 * m) := by positivity
  calc _ ≤ (m : ℝ) * (Real.exp ((G.determination sign j).logarithm j (atHeight sign u v)).re * P.rate j u *
        (1 + 2 * G.error.value u) / (4 * m)) := mul_le_mul_of_nonneg_right hcard hnonneg
    _ = _ := by field_simp

/-- The later terms of the derivative of the barrier at the side weight, far out. -/
theorem later_terms_le (G : AngularGeometry P) {sign : Bool} {j : Fin m} {u v : ℝ}
    (hv : atHeight sign u v ∈ (G.room sign j).domain)
    (hgap : ∀ i, j < i → 4 * m * G.sideWeight * Real.exp (P.referenceLog i u - P.referenceLog j u + 1 / 5) ≤ 1)
    (herr : G.error.value u ≤ 1 / 10) :
    -(G.sideWeight * (∑ i ∈ Finset.univ.filter (j < ·),
        Complex.exp ((G.determination sign j).logarithm i (atHeight sign u v)) *
          fderiv ℝ ((G.determination sign j).logarithm i) (atHeight sign u v)
            ((lateralSign sign : ℂ) * Complex.I)).re) ≤
      Real.exp ((G.determination sign j).logarithm j (atHeight sign u v)).re * P.rate j u *
        (1 + 2 * G.error.value u) / 4 :=
  later_terms_le_weight G G.sideWeight G.sideWeight_positive.le hv hgap herr

/-- The power term of the derivative of the barrier at a power `K` between `2` and `4`, far out: at most
`exp (Re f_j) Λ (1 + 2 e) 14 / 1000`. -/
theorem power_term_le_power (G : AngularGeometry P) {sign : Bool} {j : Fin m} {u v : ℝ} (K : ℝ) (hK2 : 2 ≤ K)
    (hK4 : K ≤ 4)
    (hv : atHeight sign u v ∈ (G.room sign j).domain) (herr : G.error.value u ≤ 1 / 10)
    (hlog : 11 ≤ P.referenceLog j u) :
    -(Complex.exp ((G.determination sign j).logarithm j (atHeight sign u v) -
          (K : ℂ) * Complex.log ((G.determination sign j).logarithm j (atHeight sign u v))) *
        (fderiv ℝ ((G.determination sign j).logarithm j) (atHeight sign u v) ((lateralSign sign : ℂ) * Complex.I) -
          (K : ℂ) * (fderiv ℝ ((G.determination sign j).logarithm j) (atHeight sign u v)
            ((lateralSign sign : ℂ) * Complex.I) /
              (G.determination sign j).logarithm j (atHeight sign u v)))).re ≤
      Real.exp ((G.determination sign j).logarithm j (atHeight sign u v)).re * P.rate j u *
        (1 + 2 * G.error.value u) * (14 / 1000) := by
  have hu : (G.room sign j).start < u := by simpa only [ec_atHeight_re] using hv.1
  have hΛ : 0 < P.rate j u := G.rates_positive sign j u hu
  have he0 : 0 ≤ G.error.value u := G.error.nonnegative u
  have hrealj := G.angular_real sign j j (atHeight sign u v) le_rfl hv
  rw [ec_atHeight_re] at hrealj
  have hdn := norm_fderiv_vertical_le G (l := j) le_rfl hv
  generalize fderiv ℝ ((G.determination sign j).logarithm j) (atHeight sign u v)
    ((lateralSign sign : ℂ) * Complex.I) = d at hdn ⊢
  generalize (G.determination sign j).logarithm j (atHeight sign u v) = f at hrealj ⊢
  generalize G.error.value u = e at he0 herr hrealj hdn ⊢
  generalize P.rate j u = Λ at hΛ hdn ⊢
  have hfre : 10 ≤ f.re := by
    have := (abs_le.mp hrealj).1
    linarith
  have hfnorm : 10 ≤ ‖f‖ := hfre.trans (Complex.re_le_norm f)
  have hfne : f ≠ 0 := fun h => by rw [h, norm_zero] at hfnorm; linarith
  refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ?_)
  rw [norm_mul, norm_exp_sub_log]
  have hstuff : ‖d - (K : ℂ) * (d / f)‖ ≤ (1 + 2 * e) * Λ * (14 / 10) := by
    have h1 : ‖d - (K : ℂ) * (d / f)‖ ≤ ‖d‖ + K * ‖d‖ / ‖f‖ := by
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ K)]
      ring
    have h2 : K * ‖d‖ / ‖f‖ ≤ 4 * ‖d‖ / 10 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      have := norm_nonneg d
      nlinarith
    have := norm_nonneg d
    nlinarith
  have hexpK : Real.exp (-K * Real.log ‖f‖) ≤ 1 / 100 := by
    have hlog10 : Real.log 10 ≤ Real.log ‖f‖ := Real.log_le_log (by norm_num) hfnorm
    have hl0 : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
    have h1 : -K * Real.log ‖f‖ ≤ -2 * Real.log 10 := by nlinarith
    calc Real.exp (-K * Real.log ‖f‖) ≤ Real.exp (-2 * Real.log 10) := Real.exp_le_exp.mpr h1
      _ = 1 / 100 := by
        rw [show (-2 : ℝ) * Real.log 10 = -(Real.log (10 ^ 2)) by rw [Real.log_pow]; push_cast; ring,
          Real.exp_neg, Real.exp_log (by norm_num)]
        norm_num
  have hE := Real.exp_pos f.re
  have hK0 : 0 ≤ Real.exp (-K * Real.log ‖f‖) := (Real.exp_pos _).le
  calc Real.exp f.re * Real.exp (-K * Real.log ‖f‖) * ‖d - (K : ℂ) * (d / f)‖
      ≤ Real.exp f.re * (1 / 100) * ((1 + 2 * e) * Λ * (14 / 10)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hexpK hE.le) hstuff (norm_nonneg _) (by positivity)
    _ = Real.exp f.re * Λ * (1 + 2 * e) * (14 / 1000) := by ring

/-- The power term of the derivative of the barrier at the side power, far out. -/
theorem power_term_le (G : AngularGeometry P) {sign : Bool} {j : Fin m} {u v : ℝ}
    (hv : atHeight sign u v ∈ (G.room sign j).domain) (herr : G.error.value u ≤ 1 / 10)
    (hlog : 11 ≤ P.referenceLog j u) :
    -(Complex.exp ((G.determination sign j).logarithm j (atHeight sign u v) -
          (G.sidePower : ℂ) * Complex.log ((G.determination sign j).logarithm j (atHeight sign u v))) *
        (fderiv ℝ ((G.determination sign j).logarithm j) (atHeight sign u v) ((lateralSign sign : ℂ) * Complex.I) -
          (G.sidePower : ℂ) * (fderiv ℝ ((G.determination sign j).logarithm j) (atHeight sign u v)
            ((lateralSign sign : ℂ) * Complex.I) /
              (G.determination sign j).logarithm j (atHeight sign u v)))).re ≤
      Real.exp ((G.determination sign j).logarithm j (atHeight sign u v)).re * P.rate j u *
        (1 + 2 * G.error.value u) * (14 / 1000) :=
  power_term_le_power G G.sidePower G.sidePower_lower G.sidePower_upper hv herr hlog

/-- **The barrier at a weight and a power decreases along the vertical line**: where the phase has sine at least
`4 / 5`, far out, the real part of the derivative of the barrier at a weight `A ≥ 0` and a power `K` between `2` and
`4` is negative. -/
theorem barrier_deriv_re_neg_of (G : AngularGeometry P) {sign : Bool} {j : Fin m} {u v : ℝ} (A K : ℝ) (hA : 0 ≤ A)
    (hK2 : 2 ≤ K) (hK4 : K ≤ 4) (hv : atHeight sign u v ∈ (G.room sign j).domain)
    (hsin : 4 / 5 ≤ Real.sin (ecPhase G sign j j u v))
    (herr : G.error.value u ≤ 1 / 10) (hlog : 11 ≤ P.referenceLog j u)
    (hgap : ∀ i, j < i → 4 * m * A * Real.exp (P.referenceLog i u - P.referenceLog j u + 1 / 5) ≤ 1) :
    (Complex.exp ((G.determination sign j).logarithm j (atHeight sign u v)) *
          fderiv ℝ ((G.determination sign j).logarithm j) (atHeight sign u v) ((lateralSign sign : ℂ) * Complex.I) -
        (A : ℂ) * ∑ i ∈ Finset.univ.filter (j < ·),
          Complex.exp ((G.determination sign j).logarithm i (atHeight sign u v)) *
            fderiv ℝ ((G.determination sign j).logarithm i) (atHeight sign u v)
              ((lateralSign sign : ℂ) * Complex.I) -
        Complex.exp ((G.determination sign j).logarithm j (atHeight sign u v) -
            (K : ℂ) * Complex.log ((G.determination sign j).logarithm j (atHeight sign u v))) *
          (fderiv ℝ ((G.determination sign j).logarithm j) (atHeight sign u v) ((lateralSign sign : ℂ) * Complex.I) -
            (K : ℂ) * (fderiv ℝ ((G.determination sign j).logarithm j) (atHeight sign u v)
              ((lateralSign sign : ℂ) * Complex.I) /
                (G.determination sign j).logarithm j (atHeight sign u v)))).re < 0 := by
  have hu : (G.room sign j).start < u := by simpa only [ec_atHeight_re] using hv.1
  have hΛ : 0 < P.rate j u := G.rates_positive sign j u hu
  have he0 : 0 ≤ G.error.value u := G.error.nonnegative u
  have h1 := own_term_le_of_sin G hv herr hsin
  have h2 := later_terms_le_weight G A hA hv hgap herr
  have h3 := power_term_le_power G K hK2 hK4 hv herr hlog
  rw [Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul]
  have hX : 0 < Real.exp ((G.determination sign j).logarithm j (atHeight sign u v)).re * P.rate j u :=
    mul_pos (Real.exp_pos _) hΛ
  have hXe : Real.exp ((G.determination sign j).logarithm j (atHeight sign u v)).re * P.rate j u *
      G.error.value u ≤ Real.exp ((G.determination sign j).logarithm j (atHeight sign u v)).re * P.rate j u / 10 := by
    nlinarith
  nlinarith

/-- **The barrier decreases along the vertical line**: above the good contour of a band, far out (error at most
`1/10`, rate at least twice the angle, reference logarithm at least `11`, and every later scale at most `1 / (4 m A)`
of the own one up to `exp (1 / 5)`), the real part of the derivative of the barrier at the side weight and power of the
geometry is negative. -/
theorem barrier_deriv_re_neg (G : AngularGeometry P) {sign : Bool} {j : Fin m} {u v : ℝ}
    (hv : atHeight sign u v ∈ (G.room sign j).domain) (hgood : (G.room sign j).good u ≤ v)
    (herr : G.error.value u ≤ 1 / 10) (hrate : 2 * G.epsilon j ≤ P.rate j u) (hlog : 11 ≤ P.referenceLog j u)
    (hgap : ∀ i, j < i → 4 * m * G.sideWeight * Real.exp (P.referenceLog i u - P.referenceLog j u + 1 / 5) ≤ 1) :
    (Complex.exp ((G.determination sign j).logarithm j (atHeight sign u v)) *
          fderiv ℝ ((G.determination sign j).logarithm j) (atHeight sign u v) ((lateralSign sign : ℂ) * Complex.I) -
        (G.sideWeight : ℂ) * ∑ i ∈ Finset.univ.filter (j < ·),
          Complex.exp ((G.determination sign j).logarithm i (atHeight sign u v)) *
            fderiv ℝ ((G.determination sign j).logarithm i) (atHeight sign u v)
              ((lateralSign sign : ℂ) * Complex.I) -
        Complex.exp ((G.determination sign j).logarithm j (atHeight sign u v) -
            (G.sidePower : ℂ) * Complex.log ((G.determination sign j).logarithm j (atHeight sign u v))) *
          (fderiv ℝ ((G.determination sign j).logarithm j) (atHeight sign u v) ((lateralSign sign : ℂ) * Complex.I) -
            (G.sidePower : ℂ) * (fderiv ℝ ((G.determination sign j).logarithm j) (atHeight sign u v)
              ((lateralSign sign : ℂ) * Complex.I) /
                (G.determination sign j).logarithm j (atHeight sign u v)))).re < 0 :=
  barrier_deriv_re_neg_of G G.sideWeight G.sidePower G.sideWeight_positive.le G.sidePower_lower
    G.sidePower_upper hv (sin_phase_ge_of_above_good G hv hgood herr hrate) herr hlog hgap

/-- **The barrier decreases along the vertical line**, as a function of the height: far out, from the good contour up to
a point of the room, the real part of the barrier at the side weight and power of the geometry strictly decreases. -/
theorem barrier_re_strictAntiOn (G : AngularGeometry P) {sign : Bool} {j : Fin m} {u v : ℝ}
    (hv : atHeight sign u v ∈ (G.room sign j).domain)
    (herr : G.error.value u ≤ 1 / 10) (hrate : 2 * G.epsilon j ≤ P.rate j u) (hlog : 11 ≤ P.referenceLog j u)
    (hgap : ∀ i, j < i → 4 * m * G.sideWeight * Real.exp (P.referenceLog i u - P.referenceLog j u + 1 / 5) ≤ 1) :
    StrictAntiOn (fun t => ((G.determination sign j).barrier j G.sideWeight G.sidePower (atHeight sign u t)).re)
      (Icc ((G.room sign j).good u) v) := by
  obtain ⟨hu, -, hvu⟩ := (ec_atHeight_mem_band_iff (G.room sign j) u v).mp hv
  have hmem : ∀ t ∈ Icc ((G.room sign j).good u) v, atHeight sign u t ∈ (G.room sign j).domain := by
    intro t ht
    have horder := (G.room sign j).ordered u hu
    have hc := (G.room sign j).collar_positive u hu
    exact (ec_atHeight_mem_band_iff (G.room sign j) u t).mpr ⟨hu, by linarith [ht.1], by linarith [ht.2]⟩
  have hderiv : ∀ t ∈ Icc ((G.room sign j).good u) v, ∃ d : ℝ, HasDerivAt
      (fun t => ((G.determination sign j).barrier j G.sideWeight G.sidePower (atHeight sign u t)).re) d t ∧
        d < 0 := by
    intro t ht
    have htm := hmem t ht
    have hslit : (G.determination sign j).logarithm j (atHeight sign u t) ∈ Complex.slitPlane := by
      apply Complex.mem_slitPlane_iff.mpr
      left
      have hr := G.angular_real sign j j (atHeight sign u t) le_rfl htm
      rw [ec_atHeight_re] at hr
      have := (abs_le.mp hr).1
      linarith
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_barrier_vertical G G.sideWeight G.sidePower htm hslit)
    simp only [Function.comp_def, Complex.reCLM_apply] at h
    exact ⟨_, h, barrier_deriv_re_neg G htm ht.1 herr hrate hlog hgap⟩
  have hcont : ContinuousOn
      (fun t => ((G.determination sign j).barrier j G.sideWeight G.sidePower (atHeight sign u t)).re)
      (Icc ((G.room sign j).good u) v) := by
    intro t ht
    obtain ⟨d, hd, -⟩ := hderiv t ht
    exact hd.continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont fun t ht => ?_
  rw [interior_Icc] at ht
  obtain ⟨d, hd, hneg⟩ := hderiv t (Ioo_subset_Icc_self ht)
  rw [hd.deriv]
  exact hneg

/-- Along the vertical line, the sine of the band phase stays at least `4 / 5` above a point of nonnegative height where
it is. -/
theorem sin_phase_ge_of_le (G : AngularGeometry P) {sign : Bool} {j : Fin m} {u v t : ℝ}
    (hv : atHeight sign u v ∈ (G.room sign j).domain) (ht : atHeight sign u t ∈ (G.room sign j).domain)
    (h0 : 0 ≤ v) (hvt : v ≤ t) (herr : G.error.value u ≤ 1 / 10)
    (hsin : 4 / 5 ≤ Real.sin (ecPhase G sign j j u v)) : 4 / 5 ≤ Real.sin (ecPhase G sign j j u t) := by
  have hu : (G.room sign j).start < u := by simpa only [ec_atHeight_re] using hv.1
  obtain ⟨-, hslv⟩ := KeptRoomPoints.slice_of_mem hv
  obtain ⟨-, hslt⟩ := KeptRoomPoints.slice_of_mem ht
  have hmono := (ec_phase_strictMonoOn G hu (le_refl j) (by linarith)).monotoneOn hslv hslt hvt
  have hlt := ec_phase_lt_pi_div_two G ht (le_refl j) (by linarith)
  have hnn := ec_phase_nonneg G (l := j) hv le_rfl h0 (by linarith)
  exact hsin.trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hlt.le hmono)

/-- **The barrier at a weight and a power decreases along the vertical line** above a point of nonnegative height
where the phase has sine at least `4 / 5`, far out, up to a point of the room. -/
theorem barrier_re_strictAntiOn_of (G : AngularGeometry P) {sign : Bool} {j : Fin m} {u v₁ v₂ : ℝ} (A K : ℝ)
    (hA : 0 ≤ A) (hK2 : 2 ≤ K) (hK4 : K ≤ 4)
    (hv₁ : atHeight sign u v₁ ∈ (G.room sign j).domain) (hv₂ : atHeight sign u v₂ ∈ (G.room sign j).domain)
    (h0 : 0 ≤ v₁) (hsin : 4 / 5 ≤ Real.sin (ecPhase G sign j j u v₁))
    (herr : G.error.value u ≤ 1 / 10) (hlog : 11 ≤ P.referenceLog j u)
    (hgap : ∀ i, j < i → 4 * m * A * Real.exp (P.referenceLog i u - P.referenceLog j u + 1 / 5) ≤ 1) :
    StrictAntiOn (fun t => ((G.determination sign j).barrier j A K (atHeight sign u t)).re) (Icc v₁ v₂) := by
  obtain ⟨hu, hl1, -⟩ := (ec_atHeight_mem_band_iff (G.room sign j) u v₁).mp hv₁
  obtain ⟨-, -, hu2⟩ := (ec_atHeight_mem_band_iff (G.room sign j) u v₂).mp hv₂
  have hmem : ∀ t ∈ Icc v₁ v₂, atHeight sign u t ∈ (G.room sign j).domain := fun t ht =>
    (ec_atHeight_mem_band_iff (G.room sign j) u t).mpr ⟨hu, by linarith [ht.1], by linarith [ht.2]⟩
  have hderiv : ∀ t ∈ Icc v₁ v₂, ∃ d : ℝ, HasDerivAt
      (fun t => ((G.determination sign j).barrier j A K (atHeight sign u t)).re) d t ∧ d < 0 := by
    intro t ht
    have htm := hmem t ht
    have hslit : (G.determination sign j).logarithm j (atHeight sign u t) ∈ Complex.slitPlane := by
      apply Complex.mem_slitPlane_iff.mpr
      left
      have hr := G.angular_real sign j j (atHeight sign u t) le_rfl htm
      rw [ec_atHeight_re] at hr
      have := (abs_le.mp hr).1
      linarith
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_barrier_vertical G A K htm hslit)
    simp only [Function.comp_def, Complex.reCLM_apply] at h
    exact ⟨_, h, barrier_deriv_re_neg_of G A K hA hK2 hK4 htm
      (sin_phase_ge_of_le G hv₁ htm h0 ht.1 herr hsin) herr hlog hgap⟩
  have hcont : ContinuousOn
      (fun t => ((G.determination sign j).barrier j A K (atHeight sign u t)).re) (Icc v₁ v₂) := by
    intro t ht
    obtain ⟨d, hd, -⟩ := hderiv t ht
    exact hd.continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont fun t ht => ?_
  rw [interior_Icc] at ht
  obtain ⟨d, hd, hneg⟩ := hderiv t (Ioo_subset_Icc_self ht)
  rw [hd.deriv]
  exact hneg

/-- **Below the side from a positive barrier.** Far out, a point of the room of a band above its good contour at which
the real part of the barrier at the side weight and power of the geometry exceeds the error lies at or below the side:
at the side the side-defining function has real part zero and is within the error of the barrier, and the barrier
decreases from there. -/
theorem mem_belowSide_of_error_lt_barrier (G : AngularGeometry P) {sign : Bool} {j : Fin m} {u v : ℝ}
    (hv : atHeight sign u v ∈ (G.room sign j).domain) (hgood : (G.room sign j).good u ≤ v)
    (herr : G.error.value u ≤ 1 / 10) (hrate : 2 * G.epsilon j ≤ P.rate j u) (hlog : 11 ≤ P.referenceLog j u)
    (hgap : ∀ i, j < i → 4 * m * G.sideWeight * Real.exp (P.referenceLog i u - P.referenceLog j u + 1 / 5) ≤ 1)
    (hbar : G.error.value u <
      ((G.determination sign j).barrier j G.sideWeight G.sidePower (atHeight sign u v)).re) :
    atHeight sign u v ∈ (G.room sign j).belowSide := by
  refine ⟨hv, ?_⟩
  rw [ec_signedHeight_atHeight, ec_atHeight_re]
  by_contra hnot
  have hlt := not_le.mp hnot
  have hu : (G.room sign j).start < u := by simpa only [ec_atHeight_re] using hv.1
  have hgs := ec_good_lt_side (G.room sign j) hu
  have hdec : ((G.determination sign j).barrier j G.sideWeight G.sidePower (atHeight sign u v)).re <
      ((G.determination sign j).barrier j G.sideWeight G.sidePower
        (atHeight sign u ((G.room sign j).side u))).re :=
    barrier_re_strictAntiOn G hv herr hrate hlog hgap ⟨hgs.le, hlt.le⟩ ⟨hgood, le_rfl⟩ hlt
  have hside := G.side_equation sign j u hu
  have happ := G.side_approximation sign j _ (ec_side_height_mem_band (G.room sign j) hu)
  rw [ec_atHeight_re] at happ
  have hre := (Complex.abs_re_le_norm _).trans happ
  rw [Complex.sub_re, hside] at hre
  have := (abs_le.mp hre).1
  linarith

end Hilbert16.CleanRoom.Cleanup

#print axioms Hilbert16.CleanRoom.Cleanup.barrier_eq_exp
#print axioms Hilbert16.CleanRoom.Cleanup.hasDerivAt_barrier_vertical
#print axioms Hilbert16.CleanRoom.Cleanup.hasDerivAt_logarithm_vertical
#print axioms Hilbert16.CleanRoom.Cleanup.fderiv_logarithm_vertical_parts
#print axioms Hilbert16.CleanRoom.Cleanup.re_exp_mul
#print axioms Hilbert16.CleanRoom.Cleanup.sin_phase_ge_of_above_good
#print axioms Hilbert16.CleanRoom.Cleanup.own_term_re
#print axioms Hilbert16.CleanRoom.Cleanup.norm_fderiv_vertical_le
#print axioms Hilbert16.CleanRoom.Cleanup.norm_exp_sub_log
#print axioms Hilbert16.CleanRoom.Cleanup.own_term_le
#print axioms Hilbert16.CleanRoom.Cleanup.later_terms_le
#print axioms Hilbert16.CleanRoom.Cleanup.power_term_le
#print axioms Hilbert16.CleanRoom.Cleanup.barrier_deriv_re_neg
#print axioms Hilbert16.CleanRoom.Cleanup.barrier_re_strictAntiOn
#print axioms Hilbert16.CleanRoom.Cleanup.mem_belowSide_of_error_lt_barrier
#print axioms Hilbert16.CleanRoom.Cleanup.own_term_le_of_sin
#print axioms Hilbert16.CleanRoom.Cleanup.later_terms_le_weight
#print axioms Hilbert16.CleanRoom.Cleanup.power_term_le_power
#print axioms Hilbert16.CleanRoom.Cleanup.barrier_deriv_re_neg_of
#print axioms Hilbert16.CleanRoom.Cleanup.sin_phase_ge_of_le
#print axioms Hilbert16.CleanRoom.Cleanup.barrier_re_strictAntiOn_of
