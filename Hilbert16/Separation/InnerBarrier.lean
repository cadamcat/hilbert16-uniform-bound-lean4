import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BelowGoodTail
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.FringeLeftHeights
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InwardBias
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.VerticalZeros
/-!
Below the preserved good contours, retained phases have a cosine lower
bound in terms of their own speed. Polylogarithmic speed bounds then make
the logarithmic power correction small compared with the current real
scale. Source: §3, lines 379–433.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The retained cosine below good is controlled by the retained speed,
even when the owning band's speed is much larger. -/
theorem cosine_ge_inverse_retained_speed_of_below (geometry : AngularGeometry P)
    {sign : Bool} {j r : Fin m} {z : ℂ} {D e : ℝ}
    (hD : 0 < D) (he : 0 < e) (hconstant : geometry.constant ≤ D)
    (hepsilon : e ≤ geometry.epsilon j)
    (hz : z ∈ (geometry.room sign j).domain) (hjr : j ≤ r)
    (hheight : 0 ≤ signedHeight sign z)
    (hgood : signedHeight sign z ≤ (geometry.room sign j).good z.re)
    (herror : geometry.error.value z.re < 1) :
    min (1 / 2 : ℝ) (e / (4 * D)) / (1 + P.rate r z.re) ≤
      Real.cos (((geometry.determination sign j).logarithm r z).im) := by
  let c := min (1 / 2 : ℝ) (e / (4 * D))
  have hc : 0 < c := lt_min (by norm_num)
    (div_pos he (mul_pos (by norm_num) hD))
  have hjpos := geometry.rates_positive sign j z.re hz.1
  have hrstart : (geometry.room sign r).start < z.re := by
    have hstart := hz.1
    rwa [geometry.common_start] at hstart ⊢
  have hrpos := geometry.rates_positive sign r z.re hrstart
  by_cases hcompare : P.rate j z.re ≤ 4 * D * P.rate r z.re
  · calc
      c / (1 + P.rate r z.re) ≤ (e / (4 * D)) / (1 + P.rate r z.re) :=
        div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = e / (4 * D * (1 + P.rate r z.re)) := by rw [div_div]
      _ ≤ e / P.rate j z.re := div_le_div_of_nonneg_left he.le hjpos (by nlinarith)
      _ ≤ geometry.epsilon j / P.rate j z.re :=
        div_le_div_of_nonneg_right hepsilon hjpos.le
      _ ≤ _ := cosine_ge_good_of_below geometry hz hjr hheight hgood herror
  · have him := geometry.angular_imaginary sign j r z hjr hz
    have htriangle : |((geometry.determination sign j).logarithm r z).im| ≤
        |((geometry.determination sign j).logarithm r z).im - z.im * P.rate r z.re| +
          |z.im * P.rate r z.re| := by
      simpa only [sub_add_cancel] using abs_add_le
        (((geometry.determination sign j).logarithm r z).im - z.im * P.rate r z.re)
        (z.im * P.rate r z.re)
    rw [abs_mul, abs_of_pos hrpos] at htriangle
    have himBound : |((geometry.determination sign j).logarithm r z).im| ≤ 1 := by
      calc
        _ ≤ 2 * |z.im| * P.rate r z.re := by
          have hpay := mul_le_mul_of_nonneg_right herror.le
            (mul_nonneg (abs_nonneg z.im) hrpos.le)
          nlinarith
        _ ≤ 2 * (geometry.constant / P.rate j z.re) * P.rate r z.re :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (geometry.angular_width sign j z hz) (by norm_num)) hrpos.le
        _ ≤ 2 * (D / P.rate j z.re) * P.rate r z.re :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hconstant hjpos.le) (by norm_num)) hrpos.le
        _ = (2 * D * P.rate r z.re) / P.rate j z.re := by ring
        _ ≤ 1 := (div_le_one hjpos).mpr (by linarith [lt_of_not_ge hcompare])
    have hsquare : (((geometry.determination sign j).logarithm r z).im) ^ 2 ≤ 1 := by
      have h := (abs_le.mp himBound)
      nlinarith
    calc
      c / (1 + P.rate r z.re) ≤ c := div_le_self hc.le (by linarith)
      _ ≤ 1 / 2 := min_le_left _ _
      _ ≤ Real.cos (((geometry.determination sign j).logarithm r z).im) := by
        linarith [Real.one_sub_sq_div_two_le_cos (x :=
          ((geometry.determination sign j).logarithm r z).im)]

/-- Every real power at least two has the same quadratic inverse bound
on the positive half-plane, without an upper bound on the power. -/
theorem norm_inverseLogPower_le_inverse_re_sq {K : ℝ} {L : ℂ}
    (hK : 2 ≤ K) (hL : 1 ≤ L.re) :
    ‖inverseLogPower K L‖ ≤ 1 / L.re ^ 2 := by
  have hLpos : 0 < L.re := zero_lt_one.trans_le hL
  have hnorm : L.re ≤ ‖L‖ := Complex.re_le_norm L
  have hlog : 0 ≤ Real.log ‖L‖ := Real.log_nonneg (hL.trans hnorm)
  have hlogRe : Real.log L.re ≤ Real.log ‖L‖ := Real.log_le_log hLpos hnorm
  have hpower : 2 * Real.log L.re ≤ K * Real.log ‖L‖ := by nlinarith
  rw [inverseLogPower, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
    Complex.ofReal_im, neg_zero, zero_mul, sub_zero, Complex.log_re]
  calc
    _ ≤ Real.exp (-(2 * Real.log L.re)) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / L.re ^ 2 := by
      have hlogpow : Real.log (L.re ^ 2) = 2 * Real.log L.re := by
        rw [Real.log_pow]
        norm_num
      rw [← hlogpow, Real.exp_neg, Real.exp_log (pow_pos hLpos _), one_div]

/-- A fixed polylogarithmic speed is small compared with the quadratic
logarithmic denominator, uniformly after one numerical threshold. -/
theorem exists_polylog_speed_quadratic_threshold (D c : ℝ) (N : ℕ)
    (hD : 0 < D) (hc : 0 < c) :
    ∃ T : ℝ, 4 ≤ T ∧ ∀ f r : ℝ, T ≤ f →
      r ≤ D * f * (1 + Real.log f) ^ N →
      16 * (1 + r) ≤ c * (f - 2) ^ 2 := by
  let δ := c / (128 * D * (2 : ℝ) ^ N)
  have hδ : 0 < δ := div_pos hc (by positivity)
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    ((Real.isLittleO_pow_log_id_atTop (n := N)).bound hδ)
  refine ⟨max 4 (max (Real.exp 1) (max (128 / c) U)), le_max_left _ _, ?_⟩
  intro f r hf hr
  have hf4 : 4 ≤ f := (le_max_left _ _).trans hf
  have hfe : Real.exp 1 ≤ f := (le_max_left _ _).trans ((le_max_right _ _).trans hf)
  have hfc : 128 / c ≤ f :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hf))
  have hfU : U ≤ f :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hf))
  have hlog1 : 1 ≤ Real.log f := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hfe
  have hbound := hU f hfU
  simp only [id_eq] at hbound
  rw [Real.norm_of_nonneg (pow_nonneg (by linarith) _), Real.norm_of_nonneg (by linarith)] at hbound
  have hpow : (1 + Real.log f) ^ N ≤ (2 : ℝ) ^ N * Real.log f ^ N := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have hcoeff : D * (2 : ℝ) ^ N * δ = c / 128 := by
    dsimp only [δ]
    field_simp
  have hrate : r ≤ (c / 128) * f ^ 2 := by
    calc
      _ ≤ D * f * (1 + Real.log f) ^ N := hr
      _ ≤ D * f * ((2 : ℝ) ^ N * Real.log f ^ N) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (D * (2 : ℝ) ^ N) * f * Real.log f ^ N := by ring
      _ ≤ (D * (2 : ℝ) ^ N) * f * (δ * f) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = (D * (2 : ℝ) ^ N * δ) * f ^ 2 := by ring
      _ = (c / 128) * f ^ 2 := by rw [hcoeff]
  have hcf : 128 ≤ c * f := by
    simpa only [mul_comm] using (div_le_iff₀ hc).mp hfc
  have hcf2 : 128 ≤ c * f ^ 2 := by
    nlinarith [mul_nonneg hc.le (show 0 ≤ f * (f - 1) from mul_nonneg (by linarith) (by linarith))]
  have hquadratic : f ^ 2 ≤ 4 * (f - 2) ^ 2 := by nlinarith
  have hscaled := mul_le_mul_of_nonneg_left hquadratic hc.le
  nlinarith

/-- Small later real parts suffice for positivity of the full barrier;
no bound on their imaginary parts is needed in this step. -/
theorem barrier_re_ge_half_of_small_real_later_scales {m : ℕ} (p : Fin m)
    (raw scale : Fin m → ℂ) (L : ℂ) {W K B : ℝ}
    (hW : 0 ≤ W) (hWB : 1 + W * m ≤ B) (hcurrent : 8 * B ≤ (raw p).re)
    (hlater : ∀ r, p < r → (raw r).re ≤ (raw p).re / (8 * B))
    (hscale : ∀ r, p ≤ r → ‖scale r - raw r‖ ≤ 1)
    (hquotient : ‖scale p / Complex.exp ((K : ℂ) * Complex.log L)‖ ≤ (raw p).re / 8) :
    (raw p).re / 2 ≤
      (scale p - (W : ℂ) * ∑ r ∈ Finset.univ.filter (p < ·), scale r -
        scale p / Complex.exp ((K : ℂ) * Complex.log L)).re := by
  let P := (raw p).re
  have hWm : 0 ≤ W * (m : ℝ) := mul_nonneg hW (Nat.cast_nonneg _)
  have hB : 0 < B := by linarith
  have hP : 0 ≤ P := by dsimp only [P]; linarith
  have hcurrentReal := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hscale p le_rfl))).1
  simp only [Complex.sub_re] at hcurrentReal
  have hsum : (∑ r ∈ Finset.univ.filter (p < ·), scale r).re ≤
      (m : ℝ) * (P / (8 * B) + 1) := by
    change Complex.reCLM (∑ r ∈ Finset.univ.filter (p < ·), scale r) ≤ _
    rw [map_sum]
    calc
      _ ≤ ∑ _r ∈ Finset.univ.filter (p < ·), (P / (8 * B) + 1) := by
        apply Finset.sum_le_sum
        intro r hr
        have hpr := (Finset.mem_filter.mp hr).2
        have hreal := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hscale r hpr.le))).2
        simp only [Complex.sub_re] at hreal
        change (scale r).re ≤ _
        linarith [hlater r hpr]
      _ ≤ ∑ _r : Fin m, (P / (8 * B) + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = _ := by simp; ring
  have hweighted : ((W : ℂ) * ∑ r ∈ Finset.univ.filter (p < ·), scale r).re ≤ P / 8 + W * m := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    calc
      _ ≤ W * ((m : ℝ) * (P / (8 * B) + 1)) := mul_le_mul_of_nonneg_left hsum hW
      _ = (W * m) * (P / (8 * B)) + W * m := by ring
      _ ≤ B * (P / (8 * B)) + W * m := add_le_add
        (mul_le_mul_of_nonneg_right (by linarith : W * (m : ℝ) ≤ B) (by positivity)) le_rfl
      _ = P / 8 + W * m := by field_simp [ne_of_gt hB]
  have hquotientReal := (Complex.re_le_norm _).trans hquotient
  simp only [Complex.sub_re]
  dsimp only [P] at hcurrentReal hweighted
  linarith

/-- A retained cosine floor and quadratic speed control make the full
power quotient small relative to the unperturbed current real scale. -/
theorem norm_power_quotient_le_eighth_of_cosine {rawLog scale L : ℂ} {f c rate K : ℝ}
    (hf : 4 ≤ f) (_hc : 0 < c) (hrate : 0 ≤ rate) (hK : 2 ≤ K)
    (hraw : f - 1 ≤ rawLog.re)
    (hcos : c / (1 + rate) ≤ Real.cos rawLog.im)
    (hquadratic : 16 * (1 + rate) ≤ c * (f - 2) ^ 2)
    (hscale : ‖scale - Complex.exp rawLog‖ ≤ 1) (hlog : ‖L - rawLog‖ ≤ 1) :
    ‖scale / Complex.exp ((K : ℂ) * Complex.log L)‖ ≤ (Complex.exp rawLog).re / 8 := by
  have hf2 : 0 < f - 2 := by linarith
  have hlogReal := (abs_le.mp ((Complex.abs_re_le_norm _).trans hlog)).1
  simp only [Complex.sub_re] at hlogReal
  have hL : f - 2 ≤ L.re := by linarith
  have hLone : 1 ≤ L.re := by linarith
  have hrawNorm : 1 ≤ ‖Complex.exp rawLog‖ := by
    rw [Complex.norm_exp]
    exact Real.one_le_exp (by linarith)
  have hscaleNorm : ‖scale‖ ≤ 2 * ‖Complex.exp rawLog‖ := by
    have htriangle := norm_add_le (scale - Complex.exp rawLog) (Complex.exp rawLog)
    rw [sub_add_cancel] at htriangle
    linarith
  have hinverse : (Complex.exp ((K : ℂ) * Complex.log L))⁻¹ = inverseLogPower K L := by
    simp only [inverseLogPower, neg_mul, Complex.exp_neg]
  have hden : ‖inverseLogPower K L‖ ≤ 1 / (f - 2) ^ 2 := by
    apply (norm_inverseLogPower_le_inverse_re_sq hK hLone).trans
    exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hf2)
      (sq_le_sq₀ hf2.le (by linarith) |>.mpr hL)
  have hcurrent : ‖Complex.exp rawLog‖ * (c / (1 + rate)) ≤ (Complex.exp rawLog).re := by
    rw [Complex.norm_exp, Complex.exp_re]
    exact mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le
  calc
    _ = ‖scale‖ * ‖inverseLogPower K L‖ := by rw [div_eq_mul_inv, hinverse, norm_mul]
    _ ≤ (2 * ‖Complex.exp rawLog‖) * (1 / (f - 2) ^ 2) :=
      mul_le_mul hscaleNorm hden (norm_nonneg _) (by positivity)
    _ = ‖Complex.exp rawLog‖ * (2 / (f - 2) ^ 2) := by ring
    _ ≤ ‖Complex.exp rawLog‖ * ((c / (1 + rate)) / 8) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [div_div]
      exact (div_le_div_iff₀ (sq_pos_of_pos hf2)
        (mul_pos (show 0 < 1 + rate by linarith) (by norm_num))).mpr (by nlinarith)
    _ = (‖Complex.exp rawLog‖ * (c / (1 + rate))) / 8 := by ring
    _ ≤ (Complex.exp rawLog).re / 8 := div_le_div_of_nonneg_right hcurrent (by norm_num)

variable {Tag : Type} {n : ℕ} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- On every original pure band below its good contour, arbitrary common
absolute approximants have a positive full barrier after one permitted
threshold. The estimate includes all real powers at least two and retains
half of the actual current real scale. -/
theorem exists_belowGood_barrier_positive_threshold (base : CoupledFarThreshold G)
    (Q : CoupledQuantitativeControl G) (error : VanishingModulus) (weightBound : ℝ) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i sign j z (scale : Fin m → ℂ) (L : ℂ) (W K : ℝ),
        j ≤ p → z ∈ ((A.test i).geometry.room sign j).domain →
        0 ≤ signedHeight sign z →
        signedHeight sign z ≤ ((A.test i).geometry.room sign j).good z.re →
        far.threshold.Ready (A.test i).path z.re → 0 ≤ W → W ≤ weightBound → 2 ≤ K →
        (∀ r, p ≤ r →
          ‖scale r - ((A.test i).geometry.determination sign j).scale r z‖ ≤ error.value z.re) →
        ‖L - ((A.test i).geometry.determination sign j).logarithm p z‖ ≤ error.value z.re →
        let barrier := scale p - (W : ℂ) * ∑ r ∈ Finset.univ.filter (p < ·), scale r -
          scale p / Complex.exp ((K : ℂ) * Complex.log L)
        0 < barrier.re ∧
          (((A.test i).geometry.determination sign j).scale p z).re / 2 ≤ barrier.re := by
  obtain ⟨e, he, hepsilon⟩ := exists_common_epsilon_lower Q
  let c := min (1 / 2 : ℝ) (e / (4 * A.commonBound))
  have hc : 0 < c := lt_min (by norm_num)
    (div_pos he (mul_pos (by norm_num) A.commonBound_positive))
  let B := 1 + |weightBound| * (m : ℝ)
  have hB : 0 < B := by dsimp only [B]; positivity
  let δ := 1 / (8 * B)
  have hδ : 0 < δ := div_pos zero_lt_one (by positivity)
  obtain ⟨tail, _, hgeometry, htail⟩ := exists_belowGood_tail_threshold G Q hδ
  obtain ⟨Tquad, hTquad, hquadratic⟩ := exists_polylog_speed_quadratic_threshold
    A.commonBound c Q.polylogPower A.commonBound_positive hc
  let a := c / (8 * B * Real.exp 1)
  have ha : 0 < a := div_pos hc (by positivity)
  obtain ⟨Tsize, hTsize, hsize⟩ := exists_exp_half_le_scaled_exp_div_of_polylog
    (1 + A.commonBound) a Q.polylogPower (by linarith [A.commonBound_positive]) ha
  obtain ⟨Uerror, herror⟩ := eventually_atTop.mp
    (error.tends_zero.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨clock, hclockBase, hfloor⟩ := exists_coupled_threshold_real_floor
    (combineCoupledFarThreshold base tail) Uerror
  let level := max Tquad Tsize
  let far := enlargeCoupledFarThreshold clock level
  have hclock {i : ι} {u : ℝ} (h : far.threshold.Ready (A.test i).path u) :
      clock.threshold.Ready (A.test i).path u := raiseComparisonThreshold_ready_base h
  have htailReady {i : ι} {u : ℝ} (h : far.threshold.Ready (A.test i).path u) :
      tail.threshold.Ready (A.test i).path u :=
    (combineCoupledFarThreshold_ready (hclockBase i u (hclock h))).2
  refine ⟨far, fun i u h =>
    (combineCoupledFarThreshold_ready (hclockBase i u (hclock h))).1, ?_⟩
  intro i sign j z scale L W K hjp hz hheight hgood hready hW hWupper hK hscale hlog
  let geometry := (A.test i).geometry
  let f := (A.test i).path.referenceLog p z.re
  let rate := (A.test i).path.rate p z.re
  let raw (r : Fin m) := (geometry.determination sign j).scale r z
  let rawLog := (geometry.determination sign j).logarithm p z
  have hstart : geometry.commonStart < z.re := by
    have hroomStart : (geometry.room sign j).start < z.re := hz.1
    simpa only [geometry.common_start] using hroomStart
  have hpath := geometry.path_start.trans_lt hstart
  have herr : geometry.error.value z.re ≤ 1 / 2 :=
    (hgeometry i z.re (htailReady hready) hstart).1
  have hsmall : error.value z.re ≤ 1 := (herror z.re
    (hfloor i z.re hpath.le (hclock hready)).le).le
  have hscaleOne : ∀ r, p ≤ r → ‖scale r - raw r‖ ≤ 1 := fun r hr => (hscale r hr).trans hsmall
  have hlogOne : ‖L - rawLog‖ ≤ 1 := hlog.trans hsmall
  obtain ⟨eLog, heLog, hLogExpr⟩ := A.logarithm_comparisons p
  have hlevel := raiseComparisonThreshold_level hready heLog
  rw [hLogExpr] at hlevel
  change level ≤ f at hlevel
  have hfquad : Tquad ≤ f := (le_max_left _ _).trans hlevel
  have hfsize : Tsize ≤ f := (le_max_right _ _).trans hlevel
  have hf4 : 4 ≤ f := hTquad.trans hfquad
  have hf1 : 1 ≤ f := by linarith
  have hrstart : (geometry.room sign p).start < z.re := by rwa [geometry.common_start]
  have hrate : 0 < rate := geometry.rates_positive sign p z.re hrstart
  have hpoly := rate_le_common_polylog Q p hstart hf1
  have hquad := hquadratic f rate hfquad hpoly
  have hcos : c / (1 + rate) ≤ Real.cos rawLog.im :=
    cosine_ge_inverse_retained_speed_of_below geometry A.commonBound_positive he
      (A.geometry_bound i) (hepsilon i j) hz hjp hheight hgood (by linarith)
  have hraw : f - 1 ≤ rawLog.re := by
    have h := (abs_le.mp (geometry.angular_real sign j p z hjp hz)).1
    dsimp only [f, rawLog]
    linarith
  have hquotient : ‖scale p / Complex.exp ((K : ℂ) * Complex.log L)‖ ≤ (raw p).re / 8 :=
    norm_power_quotient_le_eighth_of_cosine hf4 hc hrate.le hK hraw hcos hquad
      (hscaleOne p le_rfl) hlogOne
  have hPbound : Real.exp (f - 1) * c / (1 + rate) ≤ (raw p).re := by
    change _ ≤ (Complex.exp rawLog).re
    rw [Complex.exp_re]
    calc
      _ = Real.exp (f - 1) * (c / (1 + rate)) := by ring
      _ ≤ Real.exp rawLog.re * (c / (1 + rate)) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hraw) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le
  have hpolyOne : 1 + rate ≤ (1 + A.commonBound) * f * (1 + Real.log f) ^ Q.polylogPower := by
    have hpow : 1 ≤ (1 + Real.log f) ^ Q.polylogPower :=
      one_le_pow₀ (by linarith [Real.log_nonneg hf1])
    have hfactor : 1 ≤ f * (1 + Real.log f) ^ Q.polylogPower := one_le_mul_of_one_le_of_one_le hf1 hpow
    nlinarith
  have hexp := hsize f (1 + rate) hfsize (by positivity) hpolyOne
  have hPbig : 8 * B ≤ (raw p).re := by
    apply le_trans ?_ hPbound
    calc
      8 * B ≤ (8 * B) * Real.exp (f / 2) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (Real.one_le_exp (show 0 ≤ f / 2 by linarith)) (show 0 ≤ 8 * B by positivity)
      _ ≤ (8 * B) * (a * (Real.exp f / (1 + rate))) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = Real.exp (f - 1) * c / (1 + rate) := by
        rw [Real.exp_sub]
        dsimp only [a]
        field_simp
  have hlater : ∀ r, p < r → (raw r).re ≤ (raw p).re / (8 * B) := by
    intro r hr
    have h := htail i sign j p r z hz (htailReady hready) hjp hr hheight hgood
    dsimp only [δ] at h
    simpa only [one_div, inv_mul_eq_div] using h
  have hWB : 1 + W * (m : ℝ) ≤ B := add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (hWupper.trans (le_abs_self _)) (Nat.cast_nonneg _))
  have hbound := barrier_re_ge_half_of_small_real_later_scales p raw scale L hW hWB
    hPbig hlater hscaleOne hquotient
  exact ⟨(show 0 < (raw p).re / 2 by linarith).trans_le hbound, hbound⟩

end Hilbert16.Separation

#print axioms Hilbert16.Separation.cosine_ge_inverse_retained_speed_of_below
#print axioms Hilbert16.Separation.norm_inverseLogPower_le_inverse_re_sq
#print axioms Hilbert16.Separation.exists_polylog_speed_quadratic_threshold

#print axioms Hilbert16.Separation.barrier_re_ge_half_of_small_real_later_scales
#print axioms Hilbert16.Separation.norm_power_quotient_le_eighth_of_cosine

#print axioms Hilbert16.Separation.exists_belowGood_barrier_positive_threshold
