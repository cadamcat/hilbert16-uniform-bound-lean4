import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.BelowGoodTails
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ComparisonThresholds
import Hilbert16.PackageProofs.HolomorphicProxies.Top.PolylogThresholds
import Hilbert16.PackageProofs.HolomorphicProxies.Top.PowerBarrierBounds
import Hilbert16.PackageProofs.HolomorphicProxies.Top.SignedPhase
/-!
# Positive full barriers below the good contours

Source: 03-separation.tex:379–433; 02-flags.tex:581–597,636–697.
-/

noncomputable section

namespace Hilbert16.PackageProofs.HolomorphicProxies

open Set Filter Asymptotics Hilbert16.Blueprint
open scoped Topology BigOperators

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
  obtain ⟨tail, htailBase, hgeometry, htail⟩ := exists_belowGood_tail_threshold base Q hδ
  obtain ⟨Tquad, hTquad, hquadratic⟩ := exists_polylog_speed_quadratic_threshold
    A.commonBound c Q.polylogPower A.commonBound_positive hc
  let a := c / (8 * B * Real.exp 1)
  have ha : 0 < a := div_pos hc (by positivity)
  obtain ⟨Tsize, hTsize, hsize⟩ := exists_exp_half_le_scaled_exp_div_of_polylog
    (1 + A.commonBound) a Q.polylogPower (by linarith [A.commonBound_positive]) ha
  obtain ⟨Uerror, herror⟩ := eventually_atTop.mp
    (error.tends_zero.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨clock, hclockBase, hfloor⟩ := exists_coupled_threshold_real_floor
    tail Uerror
  let level := max Tquad Tsize
  let far := enlargeCoupledFarThreshold clock level
  have hclock {i : ι} {u : ℝ} (h : far.threshold.Ready (A.test i).path u) :
      clock.threshold.Ready (A.test i).path u := raiseComparisonThreshold_ready_base h
  have htailReady {i : ι} {u : ℝ} (h : far.threshold.Ready (A.test i).path u) :
      tail.threshold.Ready (A.test i).path u :=
    hclockBase i u (hclock h)
  refine ⟨far, fun i u h =>
    htailBase i u (hclockBase i u (hclock h)), ?_⟩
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


end Hilbert16.PackageProofs.HolomorphicProxies
