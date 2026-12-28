import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.LaterScaleSpeeds
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InnerBarrierAngle
import Hilbert16.Separation.InnerLevels
import Hilbert16.Separation.InnerMaximum
import Hilbert16.Separation.Pending.InnerGoodBandPiece
import Hilbert16.Separation.Pending.InnerGoodProxyDomain
import Hilbert16.Separation.Pending.InnerLateralGrowth
/-!
On a column where the exceptional constant `D_q` is at most
`Z_{q+1}(u) / f_{q+1}(u)^{K+3}`, it is absorbed by the next rate: far out, `D_q`
is at most `Re Ẑ_{q+1}` throughout the level-`q` good-contour domain on that
column. Source: 03-separation.tex:483–485; 02-flags.tex:705–722.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

set_option maxHeartbeats 400000 in
private theorem inner_owning_cosine_ge_half_on_collar {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) {sign : Bool} {j : Fin m}
    {u v : ℝ} (hu : (geometry.room sign j).start < u)
    (hroom : atHeight sign u v ∈ (geometry.room sign j).domain)
    (hheight : 0 ≤ v)
    (htop : v < (geometry.room sign j).good u + (geometry.room sign j).collarWidth u)
    (herr : geometry.error.value u ≤ 1 / 2)
    (hcollar : (geometry.room sign j).collarWidth u ≤
      geometry.epsilon j / (4 * P.rate j u ^ 2)) :
    geometry.epsilon j / (2 * P.rate j u) ≤
      Real.cos (((geometry.determination sign j).logarithm j
        (atHeight sign u v)).im) := by
  have hrate := geometry.rates_positive sign j u hu
  by_cases hbelow : v ≤ (geometry.room sign j).good u
  · have hcos := cosine_ge_good_of_below geometry hroom (le_rfl)
      (by simpa only [signedHeight_atHeight] using hheight)
      (by simpa only [signedHeight_atHeight, atHeight_re] using hbelow)
      (by simpa only [atHeight_re] using lt_of_le_of_lt herr (by norm_num))
    have hhalf : geometry.epsilon j / (2 * P.rate j u) ≤
        geometry.epsilon j / P.rate j u := by
      apply div_le_div_of_nonneg_left (geometry.epsilon_positive j).le hrate
      nlinarith
    have hcosU : geometry.epsilon j / P.rate j u ≤
        Real.cos (((geometry.determination sign j).logarithm j
          (atHeight sign u v)).im) := by
      simpa only [atHeight_re] using hcos
    exact hhalf.trans hcosU
  · have hgood : (geometry.room sign j).good u ≤ v := le_of_not_ge hbelow
    let good := (geometry.room sign j).good u
    let phase := signedPhase geometry sign j j u
    have hgoodMem := good_height_mem_band (geometry.room sign j) hu
    have hroomData := (atHeight_mem_band_iff _ _ _).mp hroom
    have hgoodData := (atHeight_mem_band_iff _ _ _).mp hgoodMem
    have hstrict : v < (geometry.room sign j).upper u := hroomData.2.2
    have hmono := (signedPhase_strictMonoOn geometry hu (le_rfl)
      (lt_of_le_of_lt herr (by norm_num))).monotoneOn
    have hphaseMono : phase good ≤ phase v := hmono hgoodData.2 hroomData.2 hgood
    have hinc := signedPhase_increment_le geometry hu (le_rfl)
      (t₁ := good) (t₂ := v) hgoodData.2.1 hgood hstrict
    have hdelta : 0 ≤ v - good := by dsimp only [good]; linarith
    have hdeltaBound : v - good ≤ (geometry.room sign j).collarWidth u := by
      dsimp only [good]
      linarith
    have hincBound : phase v - phase good ≤
        (3 / 2) * P.rate j u * (v - good) := by
      have hcoef : 1 + geometry.error.value u ≤ (3 : ℝ) / 2 := by linarith
      have hcoefRate : (1 + geometry.error.value u) * P.rate j u ≤
          (3 / 2) * P.rate j u :=
        mul_le_mul_of_nonneg_right hcoef hrate.le
      exact hinc.trans (mul_le_mul_of_nonneg_right hcoefRate hdelta)
    have hincSmall : phase v - phase good ≤
        (3 / 8) * (geometry.epsilon j / P.rate j u) := by
      have h1 := mul_le_mul_of_nonneg_left hdeltaBound
        (show 0 ≤ (3 / 2) * P.rate j u by positivity)
      have h2 := h1.trans (mul_le_mul_of_nonneg_left hcollar
        (show 0 ≤ (3 / 2) * P.rate j u by positivity))
      have h3 : (3 / 2) * P.rate j u *
          (geometry.epsilon j / (4 * P.rate j u ^ 2)) =
            (3 / 8) * (geometry.epsilon j / P.rate j u) := by
        field_simp
        ring
      rw [h3] at h2
      exact hincBound.trans h2
    have hgoodCos : Real.cos (phase good) =
        geometry.epsilon j / P.rate j u := by
      have h := geometry.good_equation sign j u hu
      cases sign <;> simpa [phase, signedPhase, lateralSign, good] using h
    have hcosDiff := Real.abs_cos_sub_cos_le (phase v) (phase good)
    have hcosLower : geometry.epsilon j / P.rate j u -
        Real.cos (phase v) ≤ phase v - phase good := by
      have habs : |phase v - phase good| = phase v - phase good :=
        abs_of_nonneg (by linarith [hphaseMono])
      have hcosDiff' : |Real.cos (phase good) - Real.cos (phase v)| ≤
          phase v - phase good := by
        calc
          _ = |Real.cos (phase v) - Real.cos (phase good)| := by rw [abs_sub_comm]
          _ ≤ |phase v - phase good| := hcosDiff
          _ = phase v - phase good := habs
      rw [← hgoodCos]
      exact (le_abs_self (Real.cos (phase good) - Real.cos (phase v))).trans hcosDiff'
    have hcosPhase : geometry.epsilon j / (2 * P.rate j u) ≤ Real.cos (phase v) := by
      have htarget : geometry.epsilon j / (2 * P.rate j u) =
          (geometry.epsilon j / P.rate j u) / 2 := by ring
      rw [htarget]
      linarith [hcosLower, hincSmall]
    have hcosEq : Real.cos (phase v) =
        Real.cos (((geometry.determination sign j).logarithm j
          (atHeight sign u v)).im) := by
      cases sign <;> simp [phase, signedPhase, lateralSign, Real.cos_neg]
    simpa only [hcosEq] using hcosPhase

set_option maxHeartbeats 400000 in
private theorem inner_later_cosine_ge_owning {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) {sign : Bool}
    {j r : Fin m} {u h : ℝ} (hjr : j < r)
    (hroom : atHeight sign u h ∈ (geometry.room sign j).domain)
    (hh : 0 ≤ h)
    (htop : h < (geometry.room sign j).good u + (geometry.room sign j).collarWidth u)
    (herr : geometry.error.value u ≤ 1 / 2)
    (hcollar : (geometry.room sign j).collarWidth u ≤
      geometry.epsilon j / (4 * P.rate j u ^ 2)) :
    Real.cos (((geometry.determination sign j).logarithm j
      (atHeight sign u h)).im) ≤
      Real.cos (((geometry.determination sign j).logarithm r
        (atHeight sign u h)).im) := by
  have herr' : geometry.error.value u < 1 := lt_of_le_of_lt herr (by norm_num)
  let phaseJ := signedPhase geometry sign j j u h
  let phaseR := signedPhase geometry sign j r u h
  have hphaseJ0 := signedPhase_nonnegative geometry hroom (le_rfl) hh herr'.le
  have hphaseR0 := signedPhase_nonnegative geometry hroom (le_of_lt hjr) hh herr'.le
  have hroomData := (atHeight_mem_band_iff _ _ _).mp hroom
  have hphaseJupper := signedPhase_le_pi_div_two_of_collar geometry hroomData.1
    hroomData.2.1 htop herr hcollar
  have hgap := signedPhase_gap_ge geometry hroom hjr hh
  have hphaseLe : phaseR ≤ phaseJ := by
    have hcoef : 0 ≤ 1 - geometry.error.value u := by linarith [herr]
    have hu : (geometry.room sign j).start < u := by
      simpa only [atHeight_re] using hroom.1
    have hrateOrder := geometry.real_rate_order sign j j r u hu hjr
    have hgapNonneg := mul_nonneg hcoef
      (mul_nonneg hh (sub_nonneg.mpr hrateOrder.le))
    linarith [hgap, hgapNonneg]
  have hcosPhase := Real.cos_le_cos_of_nonneg_of_le_pi hphaseR0
    (hphaseJupper.trans (by linarith [Real.pi_pos])) hphaseLe
  have hcosJ : Real.cos phaseJ =
      Real.cos (((geometry.determination sign j).logarithm j
        (atHeight sign u h)).im) := by
    cases sign <;> simp [phaseJ, signedPhase, lateralSign, Real.cos_neg]
  have hcosR : Real.cos phaseR =
      Real.cos (((geometry.determination sign j).logarithm r
        (atHeight sign u h)).im) := by
    cases sign <;> simp [phaseR, signedPhase, lateralSign, Real.cos_neg]
  have hcosPhase' : Real.cos phaseJ ≤ Real.cos phaseR := by
    simpa [phaseJ, phaseR] using hcosPhase
  rw [hcosJ, hcosR] at hcosPhase'
  exact hcosPhase'

set_option maxHeartbeats 400000 in
private theorem inner_scale_re_lower_of_collar {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) {sign : Bool}
    {j r : Fin m} (hjr : j < r) {u h : ℝ}
    (hu : geometry.commonStart < u)
    (hroom : atHeight sign u h ∈ (geometry.room sign j).domain)
    (hh : 0 ≤ h)
    (htop : h < (geometry.room sign j).good u + (geometry.room sign j).collarWidth u)
    (herr : geometry.error.value u ≤ 1 / 8)
    (hcollar : (geometry.room sign j).collarWidth u ≤
      geometry.epsilon j / (4 * P.rate j u ^ 2))
    (hrate : 4 * geometry.epsilon j ≤ P.rate j u) :
    Real.exp (P.referenceLog r u - geometry.error.value u) *
        min (1 / 3) (geometry.epsilon j / (2 * Real.pi * P.rate r u)) ≤
      ((geometry.determination sign j).scale r (atHeight sign u h)).re := by
  have huRoom : (geometry.room sign j).start < u := by
    simpa only [atHeight_re] using hroom.1
  have hstart : (geometry.room sign j).start < u := huRoom
  have hrstart : (geometry.room sign r).start < u := by
    rw [geometry.common_start sign r]
    exact hu
  have hrateJ := geometry.rates_positive sign j u hstart
  have hrateR := geometry.rates_positive sign r u hrstart
  have herrHalf : geometry.error.value u ≤ 1 / 2 := by linarith
  have hcosR : min (1 / 3) (geometry.epsilon j / (2 * Real.pi * P.rate r u)) ≤
      Real.cos (((geometry.determination sign j).logarithm r
        (atHeight sign u h)).im) := by
    by_cases hfast : 2 * P.rate r u ≤ P.rate j u
    · let good := (geometry.room sign j).good u
      have hgoodMem := good_height_mem_band (geometry.room sign j) hstart
      have hg0 : 0 < good := (geometry.room sign j).collar_small u hstart |>.1
      have hgoodData := (atHeight_mem_band_iff _ _ _).mp hgoodMem
      have htopGood : h < good + (geometry.room sign j).collarWidth u := by
        simpa only [good] using htop
      have hgoodPhaseLower :
          (1 - geometry.error.value u) * good * P.rate j u ≤
            signedPhase geometry sign j j u good := by
        have hangular := geometry.angular_imaginary sign j j
          (atHeight sign u good) (le_rfl) hgoodMem
        rw [atHeight_re, atHeight_im] at hangular
        have himAbs : |lateralSign sign * good| = good := by
          rw [abs_mul, abs_lateralSign, one_mul, abs_of_nonneg hg0.le]
        rw [himAbs] at hangular
        cases sign with
        | false =>
          have hupper := (abs_le.mp hangular).2
          simp only [signedPhase, lateralSign, Bool.false_eq_true, ↓reduceIte,
            one_mul, neg_one_mul] at hupper ⊢
          nlinarith
        | true =>
          have hlower := (abs_le.mp hangular).1
          simp only [signedPhase, lateralSign, ↓reduceIte, one_mul] at hlower ⊢
          nlinarith
      have herrBound : (7 : ℝ) / 8 ≤ 1 - geometry.error.value u := by linarith
      have hgoodRate : good * P.rate j u ≤ 4 * Real.pi / 7 := by
        have hprodNonneg := mul_nonneg hg0.le hrateJ.le
        have h1 := mul_le_mul_of_nonneg_right herrBound hprodNonneg
        have hgoodPhase := geometry.good_phase sign j u hstart
        have hgoodUpper : signedPhase geometry sign j j u good < Real.pi / 2 := by
          simpa [signedPhase] using hgoodPhase.2
        nlinarith [hgoodPhaseLower, hgoodUpper]
      have hepsRate : geometry.epsilon j ≤ P.rate j u / 4 := by linarith
      have hcollarRate : (geometry.room sign j).collarWidth u * P.rate j u ≤ 1 / 16 := by
        have h1 := mul_le_mul_of_nonneg_right hcollar hrateJ.le
        have h2 : geometry.epsilon j / (4 * P.rate j u) ≤ 1 / 16 := by
          apply (div_le_iff₀ (by positivity)).2
          nlinarith [hepsRate]
        have h3 : geometry.epsilon j / (4 * P.rate j u ^ 2) * P.rate j u =
            geometry.epsilon j / (4 * P.rate j u) := by field_simp
        rw [h3] at h1
        exact h1.trans h2
      have hheightRate : h * P.rate j u < 4 * Real.pi / 7 + 1 / 16 := by
        have htopMul := mul_lt_mul_of_pos_right htopGood hrateJ
        have hrew : (good + (geometry.room sign j).collarWidth u) * P.rate j u =
            good * P.rate j u + (geometry.room sign j).collarWidth u * P.rate j u := by ring
        rw [hrew] at htopMul
        nlinarith [hgoodRate, hcollarRate]
      have hhalfRate : h * P.rate r u ≤ (h * P.rate j u) / 2 := by
        have h := mul_le_mul_of_nonneg_left hfast hh
        nlinarith
      have hphaseRUpper : signedPhase geometry sign j r u h < Real.pi / 3 := by
        have hphase := signedPhase_le_height_rate geometry hroom (le_of_lt hjr) hh
        have herrCoeff : 1 + geometry.error.value u ≤ 9 / 8 := by linarith
        have herrNonneg := geometry.error.nonnegative u
        have h1 := mul_le_mul_of_nonneg_left hhalfRate
          (show 0 ≤ 1 + geometry.error.value u by linarith)
        have h1' := mul_le_mul_of_nonneg_right herrCoeff
          (show 0 ≤ h * P.rate j u / 2 by positivity)
        have hphase' : signedPhase geometry sign j r u h ≤
            (1 + geometry.error.value u) * (h * P.rate r u) := by
          nlinarith [hphase]
        have h2 := hphase'.trans h1
        have hπ : Real.pi > 3 := Real.pi_gt_three
        nlinarith [h2, h1', hheightRate]
      have hphaseR0 := signedPhase_nonnegative geometry hroom (le_of_lt hjr) hh
        (by linarith [herr])
      have hcosPhase := Real.cos_le_cos_of_nonneg_of_le_pi hphaseR0
        (by linarith [Real.pi_pos]) hphaseRUpper.le
      have hcosBound : (1 : ℝ) / 2 ≤
          Real.cos (((geometry.determination sign j).logarithm r
            (atHeight sign u h)).im) := by
        have hcosEq : Real.cos (signedPhase geometry sign j r u h) =
            Real.cos (((geometry.determination sign j).logarithm r
              (atHeight sign u h)).im) := by
          cases sign <;> simp [signedPhase, lateralSign, Real.cos_neg]
        rw [hcosEq, Real.cos_pi_div_three] at hcosPhase
        exact hcosPhase
      exact (min_le_left _ _).trans
        ((by norm_num : (1 : ℝ) / 3 ≤ 1 / 2).trans hcosBound)
    · have hslow : P.rate j u < 2 * P.rate r u := lt_of_not_ge hfast
      have hcosOwn := inner_owning_cosine_ge_half_on_collar geometry hstart hroom hh htop
        herrHalf hcollar
      have hcosLater := inner_later_cosine_ge_owning geometry hjr hroom hh htop herrHalf hcollar
      have hpi2 : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      have hden : P.rate j u ≤ Real.pi * P.rate r u := by nlinarith
      have hratio : geometry.epsilon j / (2 * Real.pi * P.rate r u) ≤
          geometry.epsilon j / (2 * P.rate j u) := by
        apply div_le_div_of_nonneg_left (geometry.epsilon_positive j).le
          (mul_pos (by norm_num) hrateJ)
        nlinarith [hden]
      exact (min_le_right _ _).trans (hratio.trans (hcosOwn.trans hcosLater))
  have hreal := geometry.angular_real sign j r (atHeight sign u h) (le_of_lt hjr) hroom
  have hrealAtU : |((geometry.determination sign j).logarithm r
      (atHeight sign u h)).re - P.referenceLog r u| ≤ geometry.error.value u := by
    simpa only [atHeight_re] using hreal
  have hrealLower : P.referenceLog r u - geometry.error.value u ≤
      ((geometry.determination sign j).logarithm r (atHeight sign u h)).re := by
    have := (abs_le.mp hrealAtU).1
    linarith
  rw [BandDetermination.scale, Complex.exp_re]
  exact mul_le_mul (Real.exp_le_exp.mpr hrealLower) hcosR
    (lt_min (by norm_num : (0 : ℝ) < 1 / 3)
      (div_pos (geometry.epsilon_positive j)
        (mul_pos (mul_pos (by norm_num) Real.pi_pos) hrateR))).le
    (Real.exp_pos _).le

set_option maxHeartbeats 400000 in
private theorem exists_inner_absorption_threshold (a : ℝ) (N : ℕ) (ha : 0 < a) :
    ∃ X : ℝ, 1 ≤ X ∧ 3 * a ≤ X ∧ ∀ f : ℝ, X ≤ f →
      Real.exp f / f ^ 5 + 1 / 8 ≤
        Real.exp (f - 1 / 8) * (a / (f * (1 + Real.log f) ^ N)) := by
  let δ : ℝ := 1 / (2 : ℝ) ^ N
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨Ulog, hUlog⟩ := Filter.eventually_atTop.mp
    ((Real.isLittleO_pow_log_id_atTop (n := N)).bound hδ)
  obtain ⟨Uexp, hUexp⟩ := Filter.eventually_atTop.mp
    (eventually_mul_one_add_pow_le_exp (1 : ℝ) 5)
  let U0 := max (max 1 (Real.exp 1)) Ulog
  let U1 := max U0 Uexp
  let c := a * Real.exp (-(1 / 8 : ℝ))
  let X := max U1 (max (3 * a) (2 / c))
  have hOneU0 : 1 ≤ U0 := by
    dsimp [U0]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hExpU0 : Real.exp 1 ≤ U0 := by
    dsimp [U0]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hLogU0 : Ulog ≤ U0 := by
    dsimp [U0]
    exact le_max_right _ _
  have hU0U1 : U0 ≤ U1 := by
    dsimp [U1]
    exact le_max_left _ _
  have hExpU1 : Uexp ≤ U1 := by
    dsimp [U1]
    exact le_max_right _ _
  have hU1X : U1 ≤ X := by
    dsimp [X]
    exact le_max_left _ _
  have h3aX : 3 * a ≤ X := by
    change 3 * a ≤ max U1 (max (3 * a) (2 / c))
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hX1 : 1 ≤ X := by
    exact hOneU0.trans (hU0U1.trans hU1X)
  refine ⟨X, hX1, h3aX, ?_⟩
  intro f hf
  have hf1 : 1 ≤ f := hX1.trans hf
  have hfe : Real.exp 1 ≤ f := hExpU0.trans (hU0U1.trans (hU1X.trans hf))
  have hfUlog : Ulog ≤ f := hLogU0.trans (hU0U1.trans (hU1X.trans hf))
  have hfUexp : Uexp ≤ f := hExpU1.trans (hU1X.trans hf)
  have hlog1 : 1 ≤ Real.log f := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hfe
  have hlogBound := hUlog f hfUlog
  simp only [id_eq] at hlogBound
  rw [Real.norm_of_nonneg (pow_nonneg (by linarith : 0 ≤ Real.log f) _),
    Real.norm_of_nonneg (by linarith : 0 ≤ f)] at hlogBound
  have hpolylog : (1 + Real.log f) ^ N ≤ f := by
    have hpow : (1 + Real.log f) ^ N ≤ (2 : ℝ) ^ N * (Real.log f) ^ N := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) (by linarith) _
    calc
      _ ≤ (2 : ℝ) ^ N * (Real.log f) ^ N := hpow
      _ ≤ (2 : ℝ) ^ N * (δ * f) := mul_le_mul_of_nonneg_left hlogBound (by positivity)
      _ = f := by dsimp [δ]; field_simp
  have hExp := hUexp f hfUexp
  have hf5 : f ^ 5 ≤ Real.exp f := by
    calc
      f ^ 5 ≤ (1 + f) ^ 5 := by
        exact pow_le_pow_left₀ (by linarith) (by linarith) _
      _ ≤ Real.exp f := by simpa using hExp
  have hfpos : 0 < f := by linarith
  have hdenpos : 0 < f ^ 5 := pow_pos hfpos _
  have hlarge : 1 ≤ Real.exp f / f ^ 5 := by
    rw [le_div_iff₀ hdenpos]
    simpa using hf5
  have hc : 0 < c := by dsimp [c]; positivity
  have hfactorThreshold : 2 / c ≤ X := by
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hcf : 2 ≤ c * f := by
    have h := (div_le_iff₀ hc).1 (hfactorThreshold.trans hf)
    nlinarith [h]
  have hfSquare : 1 ≤ f ^ 2 := one_le_pow₀ hf1
  have hfCube : f ≤ f ^ 3 := by
    have h := mul_le_mul_of_nonneg_left hfSquare hfpos.le
    nlinarith [h]
  have hnum : 2 ≤ c * f ^ 3 := by
    have h := mul_le_mul_of_nonneg_left hfCube hc.le
    nlinarith [hcf, h]
  have hpolypos : 0 < (1 + Real.log f) ^ N := by positivity
  have hfactor : 2 ≤ c * f ^ 4 / (1 + Real.log f) ^ N := by
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ c * f ^ 4)
      hpolypos hpolylog
    have heq : c * f ^ 4 / f = c * f ^ 3 := by field_simp
    rw [heq] at hdiv
    exact hnum.trans hdiv
  have hrewrite : Real.exp (f - 1 / 8) *
      (a / (f * (1 + Real.log f) ^ N)) =
      (Real.exp f / f ^ 5) * (c * f ^ 4 / (1 + Real.log f) ^ N) := by
    rw [Real.exp_sub]
    dsimp [c]
    field_simp
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hrewrite]
  have htwice := mul_le_mul_of_nonneg_left hfactor
    (div_nonneg (Real.exp_pos f).le (le_of_lt hdenpos))
  nlinarith [hlarge, htwice]

-- Proof sketch. Let r = innerNext p q hq, M = Q.inner_proxies hp, f = referenceLog r u.
-- (1) `innerGood_band_piece` (hq) gives sign, j ≤ q < r with z = atHeight sign u h in room j,
--     0 ≤ h < good_j + collarWidth_j (`atHeight_signedHeight`); `Q.collar_upper hp` is `hcollar`.
-- (2) A local collar estimate bounds Re (det_j scale r z) below by
--     e^{f - geometry.error} min (1/3, ε_j/(2πΛ_r)); its phase split uses the
--     owning cosine on the upper collar and the later rate gap. Then
--     `M.scale_approximation` (l = r, `innerGood_mem_proxyDomain`) loses at most 1/8.
-- (3) `real_rate_bounds`: Λ_r ≤ Cb f (1 + log f)^Q.polylogPower (Cb = A.commonBound, `geometry_bound`);
--     `sidePower_lower` and f ≥ 1 give rpow f (sidePower + 3) ≥ f^5, so the hypothesis gives
--     D ≤ e^f / f^5 ≤ e^{f-1/8} min (1/3, ε_min / (2π Cb f (1+log f)^P)) - 1/8 once f ≥ X₀
--     (ε_min = min of Q.epsilon, `epsilon_fixed`).
-- (4) One threshold read at the point: (.logarithm r, X₀), (.speed j, 4 ε_j) (all j),
--     `M.far.threshold`, and the far position after which both errors are at most 1/8.
set_option maxHeartbeats 1000000 in
theorem innerLevel_exceptional_absorbed_within (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (q : Fin m) (hq : q < p) :
    ∃ (s : ℝ) (Hz : RateThreshold m), 0 ≤ s ∧ s ≤ 1 ∧
      (∀ e ∈ Hz.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i u, (A.test i).geometry.commonStart + s ≤ u → Hz.Ready (A.test i).path u →
      (A.test i).path.exceptional q ≤
        (A.test i).path.scale (innerNext p q hq) u /
          Real.rpow ((A.test i).path.referenceLog (innerNext p q hq) u)
            ((A.test i).geometry.sidePower + 3) →
      ∀ z ∈ innerGoodDomain (A.test i).geometry q, z.re = u →
        (A.test i).path.exceptional q ≤
          ((Q.inner_proxies hp).scale i (innerNext p q hq) z).re := by
  let M := Q.inner_proxies hp
  let r := innerNext p q hq
  let Cb := max A.commonBound 1
  have hCb : 1 ≤ Cb := le_max_right _ _
  have hCbpos : 0 < Cb := by linarith
  have hCbA : A.commonBound ≤ Cb := le_max_left _ _
  have hindices : (Finset.univ : Finset (Fin m)).Nonempty := by
    refine ⟨⟨0, by have := p.isLt; have := hp; omega⟩, Finset.mem_univ _⟩
  let epsilonValues : Finset ℝ := Finset.univ.image Q.epsilon
  have hEpsValues : epsilonValues.Nonempty :=
    Finset.image_nonempty.mpr hindices
  let epsilonMin := epsilonValues.min' hEpsValues
  have hEpsMinMem : epsilonMin ∈ epsilonValues :=
    Finset.min'_mem epsilonValues hEpsValues
  obtain ⟨jMin, -, hjMinEq⟩ := Finset.mem_image.mp hEpsMinMem
  have hEpsilonMin : 0 < epsilonMin := by
    rw [← hjMinEq]
    exact Q.epsilon_positive jMin
  have hEpsilonMinLe (j : Fin m) : epsilonMin ≤ Q.epsilon j := by
    dsimp only [epsilonMin, epsilonValues]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  let a := epsilonMin / (2 * Real.pi * Cb)
  have ha : 0 < a := by
    dsimp only [a]
    positivity
  obtain ⟨X₀, hX₀, hX₀large, hAbsorb⟩ :=
    exists_inner_absorption_threshold a Q.polylogPower ha
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp
    ((M.error.tends_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))).and
      (A.geometry_error.tends_zero.eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))))
  let speedRequests : List (RateExpression m × ℝ) :=
    (Finset.univ : Finset (Fin m)).toList.map
      (fun j => (RateExpression.speed j, 4 * Q.epsilon j))
  let extraRequests : List (RateExpression m × ℝ) :=
    [(RateExpression.logarithm r, X₀)] ++ speedRequests
  let H : RateThreshold m := ⟨M.far.threshold.comparisons ++ extraRequests⟩
  have hmap : ∀ e ∈ H.comparisons,
      ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    intro e he
    change e ∈ M.far.threshold.comparisons ++
      ([(RateExpression.logarithm r, X₀)] ++ speedRequests) at he
    rcases List.mem_append.mp he with hfar | hextra
    · exact M.far.expressions e hfar
    · rcases List.mem_append.mp hextra with hlog | hspeed
      · simp only [List.mem_singleton] at hlog
        rcases hlog with rfl
        obtain ⟨t, ht, heq⟩ := A.logarithm_comparisons r
        exact ⟨t, ht, heq.symm⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hspeed
        obtain ⟨t, ht, heqSpeed⟩ := A.speed_comparisons j
        exact ⟨t, ht, heqSpeed.symm⟩
  -- the threshold and the far position `U` of the two errors, read at the point
  let Hpos : RateThreshold m := farAt p (⟨[]⟩ : RateThreshold m) U 0
  have hHpos : ∀ e ∈ Hpos.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 :=
    farAt_gate p (by simp) _ _
  let s : ℝ := 1
  refine ⟨s, ⟨H.comparisons ++ Hpos.comparisons⟩, by dsimp [s]; norm_num, le_rfl, gate_append hmap hHpos, ?_⟩
  intro i u hu hzr hsmall z hz hzu
  let geom := (A.test i).geometry
  let P := (A.test i).path
  have hcu : geom.commonStart < u := by dsimp only [s] at hu; linarith
  have hstartU : P.start < u := geom.path_start.trans_lt hcu
  have hreadyAt : H.Ready P u := (ready_append.mp hzr).1
  have huU : U ≤ u := by
    have h := (farAt_ready (ready_append.mp hzr).2 hstartU).1
    linarith
  have hfar : M.far.threshold.Ready P u := by
    intro e he
    exact hreadyAt e (List.mem_append_left _ he)
  have hlogReady : X₀ ≤ P.referenceLog r u := by
    have hmem : (RateExpression.logarithm r, X₀) ∈ H.comparisons := by
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton_self _))
    have h := hreadyAt (RateExpression.logarithm r, X₀) hmem
    simpa [RateExpression.eval] using h
  have hspeedReady (j : Fin m) : 4 * Q.epsilon j ≤ P.rate j u := by
    have hmem : (RateExpression.speed j, 4 * Q.epsilon j) ∈ H.comparisons := by
      apply List.mem_append_right
      apply List.mem_append_right
      apply List.mem_map.mpr
      exact ⟨j, Finset.mem_toList.mpr (Finset.mem_univ j), rfl⟩
    have h := hreadyAt (RateExpression.speed j, 4 * Q.epsilon j) hmem
    simpa [RateExpression.eval] using h
  have herrors := hU u huU
  have hMerror : M.error.value u ≤ 1 / 8 := herrors.1.le
  have hstart : geom.commonStart < u := by
    have hzStart := hz.1
    rw [hzu] at hzStart
    exact hzStart
  have hgeomError : geom.error.value u ≤ 1 / 8 :=
    (A.geometry_error_bound i u ((A.test i).geometry_backstep.ge.trans hstart.le)).trans herrors.2.le
  have hstartZ : geom.commonStart < z.re := by
    rw [hzu]
    exact hstart
  have hgoodZ : ∀ sign, signedHeight sign z ≤ (geom.room sign q).good z.re := by
    intro sign
    exact (hz.2 sign).le
  have hgood : ∀ sign, signedHeight sign z ≤ (geom.room sign q).good u := by
    intro sign
    have h := (hz.2 sign).le
    simpa [hzu] using h
  have hproxyData := innerGood_mem_proxyDomain geom q hstartZ hgoodZ
  have hproxyDomain : z ∈ innerProxyDomain geom q := hproxyData.1
  obtain ⟨sign, j, hh, hjq, hroom, htopj, -⟩ :=
    innerGood_band_piece geom q p hq hstartZ hgoodZ
  have htopq (sign : Bool) : signedHeight sign z <
      (geom.room sign q).good z.re + (geom.room sign q).collarWidth z.re :=
    hproxyData.2 sign
  have hAtRoom : atHeight sign u (signedHeight sign z) ∈ (geom.room sign j).domain := by
    rw [← hzu, atHeight_signedHeight]
    exact hroom
  have htopjU : signedHeight sign z <
      (geom.room sign j).good u + (geom.room sign j).collarWidth u := by
    simpa [hzu] using htopj
  have hjStart : (geom.room sign j).start < u := by
    rw [geom.common_start]
    exact hstart
  have hcollar := Q.collar_upper hp i sign j u hjStart
  rw [← Q.epsilon_fixed i j] at hcollar
  have hratej : 4 * geom.epsilon j ≤ P.rate j u := by
    rw [Q.epsilon_fixed i j]
    exact hspeedReady j
  have hqr : q < r := by
    change q.val < r.val
    simp [r, innerNext]
  have hjr : j < r := lt_of_le_of_lt hjq hqr
  have hscaleRaw := inner_scale_re_lower_of_collar geom hjr hstart hAtRoom hh
    htopjU hgeomError hcollar hratej
  let f := P.referenceLog r u
  have hlogReadyF : X₀ ≤ f := by simpa [f] using hlogReady
  have hf1 : 1 ≤ f := hX₀.trans hlogReadyF
  have hfpos : 0 < f := by linarith
  have hpow : f ^ 5 ≤ Real.rpow f (geom.sidePower + 3) := by
    calc
      f ^ 5 = Real.rpow f (5 : ℝ) := by norm_num
      _ ≤ Real.rpow f (geom.sidePower + 3) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [geom.sidePower_lower])
  have hscaleEq : P.scale r u = Real.exp f := by
    simp [P, f, FreePath.scale]
  have hsmall' : P.exceptional q ≤
      P.scale r u / Real.rpow f (geom.sidePower + 3) := by
    simpa [P, r, f] using hsmall
  have hDexp : P.exceptional q ≤ Real.exp f / f ^ 5 := by
    have hfrac := div_le_div_of_nonneg_left (Real.exp_pos f).le (pow_pos hfpos 5) hpow
    calc
      P.exceptional q ≤ P.scale r u / Real.rpow f (geom.sidePower + 3) := hsmall'
      _ ≤ P.scale r u / f ^ 5 := by
        rw [hscaleEq]
        exact hfrac
      _ = Real.exp f / f ^ 5 := by rw [hscaleEq]
  have hroomU : (geom.room sign j).start < u := by
    simpa [hzu] using hroom.1
  have hrateBound : P.rate r u ≤ Cb * f * (1 + Real.log f) ^ Q.polylogPower := by
    have hrate := (geom.real_rate_bounds sign j r u hroomU).2
    have hC : geom.constant ≤ Cb := (A.geometry_bound i).trans hCbA
    have hpowLog : (1 + Real.log f) ^ geom.polylogPower ≤
        (1 + Real.log f) ^ Q.polylogPower :=
      pow_le_pow_right₀ (by linarith [Real.log_nonneg hf1]) (Q.polylog_bound i)
    calc
      P.rate r u ≤ geom.constant * f * (1 + Real.log f) ^ geom.polylogPower := by
        simpa [P, f] using hrate
      _ ≤ Cb * f * (1 + Real.log f) ^ geom.polylogPower := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC hfpos.le)
          (pow_nonneg (by linarith [Real.log_nonneg hf1]) _)
      _ ≤ Cb * f * (1 + Real.log f) ^ Q.polylogPower :=
        mul_le_mul_of_nonneg_left hpowLog (mul_nonneg hCbpos.le hfpos.le)
  let x := a / (f * (1 + Real.log f) ^ Q.polylogPower)
  have hrateR : 0 < P.rate r u := by
    have hstartR : (geom.room sign r).start < u := by
      rw [geom.common_start sign r]
      exact hstart
    exact geom.rates_positive sign r u hstartR
  have hxsmall : x ≤ 1 / 3 := by
    have hlog0 : 0 ≤ Real.log f := Real.log_nonneg hf1
    have hpowLog : 1 ≤ (1 + Real.log f) ^ Q.polylogPower :=
      one_le_pow₀ (by linarith)
    have hden : 3 * a ≤ f * (1 + Real.log f) ^ Q.polylogPower := by
      have h1 := mul_le_mul_of_nonneg_left hpowLog hfpos.le
      have h2 : 3 * a ≤ f := by
        have hX : 3 * a ≤ X₀ := by
          exact hX₀large
        exact hX.trans hlogReadyF
      linarith only [h1, h2]
    dsimp only [x]
    rw [div_le_iff₀ (mul_pos hfpos (by positivity))]
    nlinarith only [hden]
  have hxRate : x ≤ Q.epsilon j / (2 * Real.pi * P.rate r u) := by
    have hbase : 0 < 1 + Real.log f := by linarith [Real.log_nonneg hf1]
    have hpoly0 : 0 < (1 + Real.log f) ^ Q.polylogPower := pow_pos hbase _
    have hdenBase : 0 < 2 * Real.pi * Cb * f * (1 + Real.log f) ^ Q.polylogPower := by
      positivity
    have hdenRate : 0 < 2 * Real.pi * P.rate r u :=
      mul_pos (mul_pos (by norm_num) Real.pi_pos) hrateR
    have hrateScaled := mul_le_mul_of_nonneg_left hrateBound
      (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    have hdenOrder : 2 * Real.pi * P.rate r u ≤
        2 * Real.pi * Cb * f * (1 + Real.log f) ^ Q.polylogPower := by
      calc
        _ ≤ (2 * Real.pi) * (Cb * f * (1 + Real.log f) ^ Q.polylogPower) :=
          hrateScaled
        _ = 2 * Real.pi * Cb * f * (1 + Real.log f) ^ Q.polylogPower := by ring
    have hnumer : epsilonMin / (2 * Real.pi * Cb * f *
        (1 + Real.log f) ^ Q.polylogPower) ≤
        Q.epsilon j / (2 * Real.pi * Cb * f *
          (1 + Real.log f) ^ Q.polylogPower) :=
      div_le_div_of_nonneg_right (hEpsilonMinLe j) hdenBase.le
    have hdenom : Q.epsilon j / (2 * Real.pi * Cb * f *
        (1 + Real.log f) ^ Q.polylogPower) ≤
        Q.epsilon j / (2 * Real.pi * P.rate r u) :=
      div_le_div_of_nonneg_left (Q.epsilon_positive j).le hdenRate hdenOrder
    have hxEq : x = epsilonMin / (2 * Real.pi * Cb * f *
        (1 + Real.log f) ^ Q.polylogPower) := by
      dsimp [x, a]
      rw [div_div]
      congr 1
      ring
    rw [hxEq]
    exact hnumer.trans hdenom
  have hminLower : x ≤ min (1 / 3)
      (Q.epsilon j / (2 * Real.pi * P.rate r u)) := le_min hxsmall hxRate
  have hAbsorbAt := hAbsorb f hlogReadyF
  have hAbsorbAtX : Real.exp f / f ^ 5 + 1 / 8 ≤
      Real.exp (f - 1 / 8) * x := by
    change Real.exp f / f ^ 5 + 1 / 8 ≤
      Real.exp (f - 1 / 8) * (a / (f * (1 + Real.log f) ^ Q.polylogPower))
    exact hAbsorbAt
  have hDplusBase : P.exceptional q + 1 / 8 ≤ Real.exp f / f ^ 5 + 1 / 8 :=
    add_le_add hDexp (le_rfl : (1 / 8 : ℝ) ≤ 1 / 8)
  have hDplus : P.exceptional q + 1 / 8 ≤
      Real.exp (f - 1 / 8) * x := by
    calc
      _ ≤ Real.exp f / f ^ 5 + 1 / 8 := hDplusBase
      _ ≤ Real.exp (f - 1 / 8) * x := hAbsorbAtX
  have hlogNonneg : 0 ≤ Real.log f := Real.log_nonneg hf1
  have hpolyNonneg : 0 ≤ (1 + Real.log f) ^ Q.polylogPower :=
    pow_nonneg (by linarith) _
  have hxNonneg : 0 ≤ x := by
    dsimp only [x]
    exact div_nonneg ha.le (mul_nonneg hfpos.le hpolyNonneg)
  have hproduct : Real.exp (f - 1 / 8) * x ≤
      Real.exp (f - geom.error.value u) *
        min (1 / 3) (Q.epsilon j / (2 * Real.pi * P.rate r u)) := by
    apply mul_le_mul
    · exact Real.exp_le_exp.mpr (by linarith [hgeomError])
    · exact hminLower
    · exact hxNonneg
    · exact (Real.exp_pos _).le
  have hscaleRawQ : Real.exp (f - geom.error.value u) *
      min (1 / 3) (Q.epsilon j / (2 * Real.pi * P.rate r u)) ≤
        ((geom.determination sign j).scale r (atHeight sign u (signedHeight sign z))).re := by
    rw [← Q.epsilon_fixed i j]
    simpa [P, geom, f] using hscaleRaw
  have hrawBound : P.exceptional q + 1 / 8 ≤
      ((geom.determination sign j).scale r (atHeight sign u (signedHeight sign z))).re :=
    hDplus.trans (hproduct.trans hscaleRawQ)
  have happrox := M.scale_approximation i q r sign j z hq
    (Or.inr (by simp [r, innerNext])) (by
      have hjqval := Fin.le_iff_val_le_val.mp hjq
      omega) hproxyDomain hh (htopq sign) hroom htopj
    (by rw [hzu]; exact hfar)
  have hrealApprox : |(M.scale i r z).re -
      ((geom.determination sign j).scale r z).re| ≤ M.error.value u := by
    have h := (Complex.abs_re_le_norm (M.scale i r z -
      (geom.determination sign j).scale r z)).trans happrox
    simpa only [Complex.sub_re, hzu] using h
  have happroxLower := (abs_le.mp hrealApprox).1
  have hresult : P.exceptional q ≤ (M.scale i r z).re := by
    have hrealEq : atHeight sign u (signedHeight sign z) = z := by
      rw [← hzu, atHeight_signedHeight]
    rw [hrealEq] at hrawBound
    linarith [hrawBound, happroxLower, hMerror]
  simpa [M, r] using hresult

/-- `innerLevel_exceptional_absorbed_within` without the bound of its width. -/
theorem innerLevel_exceptional_absorbed (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (q : Fin m) (hq : q < p) :
    ∃ (s : ℝ) (Hz : RateThreshold m), 0 ≤ s ∧
      (∀ e ∈ Hz.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i u, (A.test i).geometry.commonStart + s ≤ u → Hz.Ready (A.test i).path u →
      (A.test i).path.exceptional q ≤
        (A.test i).path.scale (innerNext p q hq) u /
          Real.rpow ((A.test i).path.referenceLog (innerNext p q hq) u)
            ((A.test i).geometry.sidePower + 3) →
      ∀ z ∈ innerGoodDomain (A.test i).geometry q, z.re = u →
        (A.test i).path.exceptional q ≤
          ((Q.inner_proxies hp).scale i (innerNext p q hq) z).re := by
  obtain ⟨s, Hz, hs, -, hHz, h⟩ := innerLevel_exceptional_absorbed_within G Q hp q hq
  exact ⟨s, Hz, hs, hHz, h⟩

end Hilbert16.Separation
