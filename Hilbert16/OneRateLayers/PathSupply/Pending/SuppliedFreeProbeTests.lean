import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorExponential
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorForwardStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryRoomStrips
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.BackgroundRealPoint
import Hilbert16.Blueprint.Pending.ExplicitRulesVariation
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftExp
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthExp
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagContours.MonoRoot
import Hilbert16.FlagContours.PhaseRoot
import Hilbert16.FlagContours.Slice
import Hilbert16.FlagPaths.AffineSum
import Hilbert16.FlagPaths.Blocks
import Hilbert16.FlagPaths.PathConstruction
import Hilbert16.FlagPaths.PathEstimates
import Hilbert16.FlagPaths.Pending.ExplicitGlobalRules
import Hilbert16.FlagPaths.RealBlockEnd
import Hilbert16.FlagPaths.RealCapped
import Hilbert16.FlagPaths.RealDependent
import Hilbert16.FlagPaths.RealFree
import Hilbert16.FlagPaths.RealGood
import Hilbert16.FlagPaths.RealInduction
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.Tail
import Hilbert16.FlagPaths.TaylorPoly
import Hilbert16.FlagPaths.TowerCompare
import Hilbert16.FlagPaths.VariationCapControl
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartDomain
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.FamilyStarts
import Hilbert16.OneRateLayers.PathSupply.FreeRuleStateData
import Hilbert16.OneRateLayers.PathSupply.OnPath.PathEstimates
import Hilbert16.OneRateLayers.PathSupply.PathStart
import Hilbert16.OneRateLayers.PathSupply.Pending.AngularRangeOpen
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartBackgroundDefect
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartBackgroundReal
import Hilbert16.OneRateLayers.PathSupply.Pending.FlagLogReal
import Hilbert16.OneRateLayers.PathSupply.Pending.FlagLogSmoothReal
import Hilbert16.OneRateLayers.PathSupply.Pending.ProbeScalarDerivative
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.OneRateLayers.PathSupply.Pending.TaylorVectorDefect
import Hilbert16.OneRateLayers.PathSupply.RealRates
import Hilbert16.OneRateLayers.PathSupply.SeedBackgrounds
import Hilbert16.OneRateLayers.PathSupply.Seeds
import Hilbert16.OneRateLayers.PathSupply.SuppliedFamilies
import Hilbert16.OneRateLayers.Pending.FlagLogDependent
import Hilbert16.OneRateLayers.Pending.FlagLogFree
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialRoomControls
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialStripData
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.RoomRayStart
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart4
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.PacketCalculus.ValueOffsetProfiles
/-! # Exponential probe families of selected chart tests -/

noncomputable section

namespace Hilbert16.OneRateLayers.ChartDispersal

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open scoped Topology

namespace AimedContours

section
open Hilbert16.FlagContours

open Real

private theorem cos_le_cos_add (a b : ℝ) : cos b ≤ cos a + |a - b| := by
  have := abs_cos_sub_cos_le b a
  rw [abs_sub_comm b a] at this
  linarith [(abs_le.1 this).2]

private theorem arcsin_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ≤ arcsin x ∧ arcsin x ≤ π / 2 * x := by
  have h0 : 0 ≤ arcsin x := arcsin_nonneg.2 hx0
  have h1 : arcsin x ≤ π / 2 := arcsin_le_pi_div_two x
  have hs : sin (arcsin x) = x := sin_arcsin (by linarith) hx1
  constructor
  · have := sin_le h0
    rwa [hs] at this
  · have := mul_le_sin h0 h1
    rw [hs] at this
    have hpi : 0 < π := pi_pos
    have : arcsin x ≤ x / (2 / π) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc arcsin x ≤ x / (2 / π) := this
      _ = π / 2 * x := by field_simp

/-- Two-sided comparison of the cosine with the distance to `π/2`. -/
private theorem cos_bounds_near_vertical {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2) :
    2 / π * (π / 2 - θ) ≤ cos θ ∧ cos θ ≤ π / 2 - θ := by
  have hc : cos θ = sin (π / 2 - θ) := (sin_pi_div_two_sub θ).symm
  rw [hc]
  exact ⟨mul_le_sin (by linarith) (by linarith), sin_le (by linarith)⟩

/-- Below the level `arccos c`, the cosine stays at least `c`. -/
private theorem le_cos_of_le_arccos {c θ : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hθ0 : -(π / 2) ≤ θ) (hθ : θ ≤ arccos c) : min c (cos θ) ≤ cos θ ∧
      (0 ≤ θ → c ≤ cos θ) := by
  refine ⟨min_le_right _ _, fun h => ?_⟩
  have hπ : arccos c ≤ π := arccos_le_pi c
  have := cos_le_cos_of_nonneg_of_le_pi h hπ hθ
  rwa [cos_arccos (by linarith) hc1] at this

private theorem cos_arccos_of {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : cos (arccos c) = c :=
  cos_arccos (by linarith) hc1

private theorem arccos_mem {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    0 < arccos c ∧ arccos c < π / 2 :=
  ⟨arccos_pos.2 hc1, arccos_lt_pi_div_two.2 hc0⟩

/-- Distance of `arccos c` below `π/2`. -/
private theorem pi_div_two_sub_arccos {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    c ≤ π / 2 - arccos c ∧ π / 2 - arccos c ≤ π / 2 * c := by
  rw [arccos_eq_pi_div_two_sub_arcsin, sub_sub_cancel]
  exact arcsin_bounds hc0 hc1

/-- Lower levels are reached first. -/
private theorem arccos_sub_arccos {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    b - a ≤ arccos a - arccos b := by
  rw [arccos_eq_pi_div_two_sub_arcsin, arccos_eq_pi_div_two_sub_arcsin]
  -- arcsin b - arcsin a ≥ b - a since sin is 1-Lipschitz
  have hA : arcsin a ∈ Set.Icc (-(π / 2)) (π / 2) := ⟨neg_pi_div_two_le_arcsin a, arcsin_le_pi_div_two a⟩
  have hB : arcsin b ∈ Set.Icc (-(π / 2)) (π / 2) := ⟨neg_pi_div_two_le_arcsin b, arcsin_le_pi_div_two b⟩
  have hsa : sin (arcsin a) = a := sin_arcsin (by linarith) (by linarith)
  have hsb : sin (arcsin b) = b := sin_arcsin (by linarith) hb
  have hl := abs_sin_sub_sin_le (arcsin b) (arcsin a)
  rw [hsa, hsb] at hl
  have hmono : arcsin a ≤ arcsin b := arcsin_le_arcsin hab
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hl
  linarith

/-- The sine near the vertical direction. -/
private theorem sin_ge_of_cos_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π) {c : ℝ} (hc : |cos θ| ≤ c)
    (hc1 : c ≤ 1) : 1 - c ^ 2 ≤ sin θ := by
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 h1
  have hsq := sin_sq_add_cos_sq θ
  have hcc : cos θ ^ 2 ≤ c ^ 2 := by
    have := sq_abs (cos θ); rw [← this]
    exact pow_le_pow_left₀ (abs_nonneg _) hc 2
  have hs1 : sin θ ≤ 1 := sin_le_one θ
  nlinarith

open Complex in
private theorem norm_exp_div_cpowK (L : ℂ) (K : ℝ) (hL : L ≠ 0) :
    ‖exp L / exp ((K : ℂ) * log L)‖ = Real.exp L.re * ‖L‖ ^ (-K) := by
  rw [norm_div, Complex.norm_exp, Complex.norm_exp]
  have hre : ((K : ℂ) * log L).re = K * Real.log ‖L‖ := by
    simp [Complex.log_re]
  rw [hre, Real.rpow_def_of_pos (norm_pos_iff.2 hL), div_eq_mul_inv, ← Real.exp_neg]
  congr 1; ring_nf

open Complex in
private theorem re_exp_div_cpowK (L : ℂ) (K : ℝ) (hL : L ≠ 0) :
    (exp L / exp ((K : ℂ) * log L)).re =
      Real.exp L.re * ‖L‖ ^ (-K) * Real.cos (L.im - K * arg L) := by
  rw [← Complex.exp_sub, Complex.exp_re]
  have hre : (L - (K : ℂ) * log L).re = L.re - K * Real.log ‖L‖ := by
    simp [Complex.log_re]
  have him : (L - (K : ℂ) * log L).im = L.im - K * arg L := by
    simp [Complex.log_im]
  rw [hre, him, Real.rpow_def_of_pos (norm_pos_iff.2 hL), ← Real.exp_add]
  congr 2; ring

/-- The argument of a point of the right half plane with small imaginary part. -/
private theorem arg_bounds {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t) :
    t / ‖(ρ : ℂ) + t * Complex.I‖ ≤ Complex.arg ((ρ : ℂ) + t * Complex.I) ∧
      Complex.arg ((ρ : ℂ) + t * Complex.I) ≤ π / 2 * (t / ‖(ρ : ℂ) + t * Complex.I‖) := by
  set L : ℂ := (ρ : ℂ) + t * Complex.I with hL
  have hLre : L.re = ρ := by simp [hL]
  have hLim : L.im = t := by simp [hL]
  have hnorm : 0 < ‖L‖ := by
    rw [norm_pos_iff]; intro h; rw [h] at hLre; simp at hLre; linarith
  have harg : Complex.arg L = Real.arcsin (L.im / ‖L‖) :=
    Complex.arg_of_re_nonneg (by rw [hLre]; exact hρ.le)
  have hle : t ≤ ‖L‖ := by
    have := Complex.abs_im_le_norm L
    rw [hLim, abs_of_nonneg ht] at this; exact this
  rw [harg, hLim]
  exact arcsin_bounds (div_nonneg ht hnorm.le) ((div_le_one hnorm).2 hle)

private theorem norm_le_of_small_im {ρ t : ℝ} (hρ : 0 < ρ) :
    ρ ≤ ‖(ρ : ℂ) + t * Complex.I‖ ∧ ‖(ρ : ℂ) + t * Complex.I‖ ≤ ρ + |t| := by
  constructor
  · have := Complex.abs_re_le_norm ((ρ : ℂ) + t * Complex.I)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] at this
    rwa [abs_of_pos hρ] at this
  · calc ‖(ρ : ℂ) + t * Complex.I‖ ≤ ‖(ρ : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = ρ + |t| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hρ]

/-- The cosine factor of the polynomial margin, for nonnegative phase. -/
private theorem margin_cos_lower {ρ t K : ℝ} (hρ : 10 ≤ ρ) (ht0 : 0 ≤ t) (ht : t ≤ π / 2)
    (hK0 : 0 ≤ K) (hK : K ≤ 4) (hK2 : 2 ≤ K) :
    1 / (2 * ρ) ≤ Real.cos (t - K * Complex.arg ((ρ : ℂ) + t * Complex.I)) := by
  have hρ0 : 0 < ρ := by linarith
  set φ := Complex.arg ((ρ : ℂ) + t * Complex.I) with hφ
  obtain ⟨hφ1, hφ2⟩ := arg_bounds hρ0 ht0
  obtain ⟨hn1, hn2⟩ := norm_le_of_small_im (t := t) hρ0
  set n := ‖(ρ : ℂ) + t * Complex.I‖ with hn
  have hn0 : 0 < n := by linarith
  have hpi : π < 3.15 := pi_lt_d2
  have hpi' : 3 < π := pi_gt_three
  have htn : t / n ≤ t / ρ := div_le_div_of_nonneg_left ht0 hρ0 hn1
  -- K φ ≤ 2 π t / ρ ≤ 0.63 t
  have hKφ : K * φ ≤ 2 * π * (t / ρ) := by
    have h1 : φ ≤ π / 2 * (t / ρ) := le_trans hφ2 (by
      apply mul_le_mul_of_nonneg_left htn (by positivity))
    have hφ0 : 0 ≤ φ := le_trans (div_nonneg ht0 hn0.le) hφ1
    calc K * φ ≤ 4 * (π / 2 * (t / ρ)) := mul_le_mul hK h1 hφ0 (by norm_num)
      _ = 2 * π * (t / ρ) := by ring
  have hφ0 : 0 ≤ φ := le_trans (div_nonneg ht0 hn0.le) hφ1
  have htρ : t / ρ ≤ t / 10 := div_le_div_of_nonneg_left ht0 (by norm_num) hρ
  have hKφ' : K * φ ≤ 0.63 * t := by
    have : 2 * π * (t / ρ) ≤ 2 * 3.15 * (t / 10) := by
      apply mul_le_mul (by linarith) htρ (div_nonneg ht0 hρ0.le) (by norm_num)
    linarith
  have hKφ0 : 0 ≤ K * φ := mul_nonneg hK0 hφ0
  have harg0 : 0 ≤ t - K * φ := by linarith
  have harg1 : t - K * φ ≤ π / 2 := by linarith
  by_cases ht1 : t ≤ 1
  · -- the cosine is bounded below by `cos 1`
    have hc : Real.cos 1 ≤ Real.cos (t - K * φ) :=
      cos_le_cos_of_nonneg_of_le_pi harg0 (by linarith) (by linarith)
    have hc1 : (2 : ℝ) / 5 ≤ Real.cos 1 := by
      have := Real.cos_bound (x := 1) (by norm_num)
      norm_num at this
      have h2 := (abs_le.1 this).1
      linarith
    have : 1 / (2 * ρ) ≤ 2 / 5 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  · -- the margin `K φ` is of size `1/ρ`
    push Not at ht1
    have hb := (cos_bounds_near_vertical harg0 harg1).1
    have hφl : 1 / (ρ + π / 2) ≤ φ := by
      have h1 : 1 / n ≤ t / n := div_le_div_of_nonneg_right ht1.le hn0.le
      have h2 : 1 / (ρ + π / 2) ≤ 1 / n := by
        apply one_div_le_one_div_of_le hn0
        calc n ≤ ρ + |t| := hn2
          _ = ρ + t := by rw [abs_of_nonneg ht0]
          _ ≤ ρ + π / 2 := by linarith
      linarith
    have hKφl : 2 / (ρ + π / 2) ≤ K * φ := by
      calc 2 / (ρ + π / 2) = 2 * (1 / (ρ + π / 2)) := by ring
        _ ≤ K * φ := mul_le_mul hK2 hφl (by positivity) hK0
    have : 1 / (2 * ρ) ≤ 2 / π * (2 / (ρ + π / 2)) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h3 : 2 / π * (2 / (ρ + π / 2)) ≤ 2 / π * (π / 2 - (t - K * φ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    linarith

/-- The polynomial margin is positive of the size `exp ρ / ρ^(K+1)`. -/
private theorem margin_re_lower_of_nonneg {ρ t K : ℝ} (hρ : 10 ≤ ρ) (ht0 : 0 ≤ t) (ht : t ≤ π / 2)
    (hK2 : 2 ≤ K) (hK : K ≤ 4) :
    Real.exp ρ / (4 * ρ ^ (K + 1)) ≤
      (Complex.exp ((ρ : ℂ) + t * Complex.I) /
        Complex.exp ((K : ℂ) * Complex.log ((ρ : ℂ) + t * Complex.I))).re := by
  have hρ0 : 0 < ρ := by linarith
  set L : ℂ := (ρ : ℂ) + t * Complex.I with hL
  have hLre : L.re = ρ := by simp [hL]
  have hLim : L.im = t := by simp [hL]
  obtain ⟨hn1, hn2⟩ := norm_le_of_small_im (t := t) hρ0
  have hL0 : L ≠ 0 := by
    intro h; have := congrArg Complex.re h; rw [hLre] at this; simp at this; linarith
  rw [re_exp_div_cpowK L K hL0, hLre, hLim]
  have hc := margin_cos_lower hρ ht0 ht (by linarith) hK hK2
  set n := ‖L‖ with hn
  have hn0 : 0 < n := by linarith
  have hpi : π < 3.15 := pi_lt_d2
  have hnle : n ≤ ρ * (1.16 : ℝ) := by
    have : |t| ≤ π / 2 := by rw [abs_of_nonneg ht0]; exact ht
    nlinarith [hn2]
  -- `n ^ (-K) ≥ (1.16 ρ) ^ (-K) ≥ ρ ^ (-K) / 2`
  have hpow : ρ ^ (-K) / 2 ≤ n ^ (-K) := by
    have h1 : (ρ * 1.16) ^ (-K) ≤ n ^ (-K) :=
      Real.rpow_le_rpow_of_nonpos hn0 hnle (by linarith)
    have h2 : (ρ * 1.16) ^ (-K) = ρ ^ (-K) * (1.16 : ℝ) ^ (-K) :=
      Real.mul_rpow hρ0.le (by norm_num)
    have h3 : (1.16 : ℝ) ^ (-(4 : ℝ)) ≤ (1.16 : ℝ) ^ (-K) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h4 : (1 : ℝ) / 2 ≤ (1.16 : ℝ) ^ (-(4 : ℝ)) := by
      rw [Real.rpow_neg (by norm_num)]
      have : (1.16 : ℝ) ^ (4 : ℝ) = 1.16 ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast]; norm_num
      rw [this]; norm_num
    have hρK : 0 < ρ ^ (-K) := Real.rpow_pos_of_pos hρ0 _
    nlinarith
  have hsplit : ρ ^ (K + 1) = ρ ^ K * ρ := by
    rw [Real.rpow_add hρ0, Real.rpow_one]
  have hneg : ρ ^ (-K) = (ρ ^ K)⁻¹ := Real.rpow_neg hρ0.le K
  have hρK : 0 < ρ ^ K := Real.rpow_pos_of_pos hρ0 K
  have he : 0 < Real.exp ρ := Real.exp_pos ρ
  rw [hsplit]
  have key : Real.exp ρ / (4 * (ρ ^ K * ρ)) = Real.exp ρ * (ρ ^ (-K) / 2) * (1 / (2 * ρ)) := by
    rw [hneg]; field_simp; ring
  rw [key]
  apply mul_le_mul (mul_le_mul_of_nonneg_left hpow he.le) hc (by positivity)
  exact mul_nonneg he.le (Real.rpow_nonneg hn0.le _)

/-- The margin only sees the size of the phase. -/
private theorem margin_re_neg {ρ t K : ℝ} (hρ : 0 < ρ) :
    (Complex.exp ((ρ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) /
        Complex.exp ((K : ℂ) * Complex.log ((ρ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I))).re =
      (Complex.exp ((ρ : ℂ) + t * Complex.I) /
        Complex.exp ((K : ℂ) * Complex.log ((ρ : ℂ) + t * Complex.I))).re := by
  have hconj : (ρ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I =
      (starRingEnd ℂ) ((ρ : ℂ) + (t : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp
  have hne : ∀ x : ℝ, (ρ : ℂ) + (x : ℂ) * Complex.I ≠ 0 := by
    intro x h; have := congrArg Complex.re h; simp at this; linarith
  have harg : Complex.arg ((ρ : ℂ) + (t : ℂ) * Complex.I) ≠ Real.pi := by
    intro h
    have := Complex.arg_eq_pi_iff.1 h
    simp at this; linarith [this.1]
  rw [re_exp_div_cpowK _ K (hne (-t)), re_exp_div_cpowK _ K (hne t), hconj,
    Complex.arg_conj, if_neg harg, Complex.norm_conj]
  simp only [Complex.conj_re, Complex.conj_im, Complex.add_im, Complex.ofReal_im,
    Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, zero_add,
    mul_one, zero_mul, add_zero, Complex.add_re, Complex.mul_re, sub_zero]
  rw [show -t - K * -Complex.arg ((ρ : ℂ) + (t : ℂ) * Complex.I) =
    -(t - K * Complex.arg ((ρ : ℂ) + (t : ℂ) * Complex.I)) by ring, Real.cos_neg]

/-- The polynomial margin for a logarithm with phase in `[-π/2, π/2]`. -/
private theorem margin_re_lower {L : ℂ} {K : ℝ} (hρ : 10 ≤ L.re) (ht : |L.im| ≤ π / 2)
    (hK2 : 2 ≤ K) (hK : K ≤ 4) :
    Real.exp L.re / (4 * L.re ^ (K + 1)) ≤
      (Complex.exp L / Complex.exp ((K : ℂ) * Complex.log L)).re := by
  have hL : L = (L.re : ℂ) + (L.im : ℂ) * Complex.I := (Complex.re_add_im L).symm
  rcases le_or_gt 0 L.im with h0 | h0
  · rw [hL]; simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero] at *
    rw [abs_of_nonneg h0] at ht
    exact margin_re_lower_of_nonneg hρ h0 ht hK2 hK
  · have hL' : L = (L.re : ℂ) + ((-(-L.im) : ℝ) : ℂ) * Complex.I := by
      rw [neg_neg]; exact hL
    rw [abs_of_neg h0] at ht
    have key := margin_re_lower_of_nonneg (K := K) hρ (t := -L.im) (by linarith) ht hK2 hK
    rw [← margin_re_neg (by linarith), ← hL'] at key
    exact key

end

section
open Hilbert16.FlagContours

open Real

/-- A later phase differs from the own phase by at most the rate gap. -/
private theorem later_cos_upper {e s R Λj Λi θj θi : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1) (hR : 0 < R)
    (hΛ : Λi ≤ Λj) (hs : |s| ≤ 2 / R)
    (hgap : |θj - θi - s * (Λj - Λi)| ≤ e * |s| * (Λj - Λi)) :
    cos θi ≤ cos θj + 4 * (Λj - Λi) / R := by
  have h1 : |θj - θi| ≤ |s| * (Λj - Λi) * (1 + e) := by
    have h := abs_sub_abs_le_abs_sub (θj - θi) (s * (Λj - Λi))
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hΛ)] at h
    nlinarith [abs_nonneg s]
  have h2 : |s| * (Λj - Λi) * (1 + e) ≤ 4 * (Λj - Λi) / R := by
    have hd : 0 ≤ Λj - Λi := sub_nonneg.2 hΛ
    calc |s| * (Λj - Λi) * (1 + e) ≤ 2 / R * (Λj - Λi) * 2 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hs hd) (by linarith)
            (by linarith) (by positivity)
      _ = 4 * (Λj - Λi) / R := by ring
  linarith [cos_le_cos_add θj θi]

/-- For nonnegative height a later phase lies between `0` and the own phase. -/
private theorem later_phase_between {e s Λj Λi θj θi : ℝ} (he : e ≤ 1) (hs0 : 0 ≤ s)
    (hΛi : 0 ≤ Λi) (hΛ : Λi ≤ Λj)
    (hθi : |θi - s * Λi| ≤ e * |s| * Λi)
    (hgap : |θj - θi - s * (Λj - Λi)| ≤ e * |s| * (Λj - Λi)) :
    0 ≤ θi ∧ θi ≤ θj := by
  rw [abs_of_nonneg hs0] at hθi hgap
  have hd : 0 ≤ Λj - Λi := sub_nonneg.2 hΛ
  constructor
  · nlinarith [(abs_le.1 hθi).1, mul_nonneg hs0 hΛi]
  · nlinarith [(abs_le.1 hgap).1, mul_nonneg hs0 hd]

/-- Lower bound for a later cosine once the height is at least `c/Λj`. -/
private theorem later_cos_lower {e s c Λj Λi θj θi : ℝ} (he : e ≤ 1 / 100) (hs0 : 0 ≤ s)
    (hsc : c / Λj ≤ s) (hΛi : 0 ≤ Λi) (hΛ : Λi ≤ Λj)
    (hθj : θj ≤ π / 2)
    (hθi : |θi - s * Λi| ≤ e * |s| * Λi)
    (hgap : |θj - θi - s * (Λj - Λi)| ≤ e * |s| * (Λj - Λi)) :
    2 / π * (c * (99 / 100) * ((Λj - Λi) / Λj)) ≤ cos θi := by
  obtain ⟨h0, h1⟩ := later_phase_between (by linarith) hs0 hΛi hΛ hθi hgap
  have hb := (cos_bounds_near_vertical h0 (le_trans h1 hθj)).1
  rw [abs_of_nonneg hs0] at hgap
  have hd : 0 ≤ Λj - Λi := sub_nonneg.2 hΛ
  have hsd : c * ((Λj - Λi) / Λj) ≤ s * (Λj - Λi) := by
    have : c / Λj * (Λj - Λi) ≤ s * (Λj - Λi) := mul_le_mul_of_nonneg_right hsc hd
    calc c * ((Λj - Λi) / Λj) = c / Λj * (Λj - Λi) := by ring
      _ ≤ _ := this
  have hgl : s * (Λj - Λi) * (99 / 100) ≤ θj - θi := by
    nlinarith [(abs_le.1 hgap).1, mul_nonneg hs0 hd]
  have : c * (99 / 100) * ((Λj - Λi) / Λj) ≤ π / 2 - θi := by nlinarith
  calc 2 / π * (c * (99 / 100) * ((Λj - Λi) / Λj)) ≤ 2 / π * (π / 2 - θi) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ ≤ cos θi := hb

/-- The later real parts on a good contour. -/
private theorem good_later_cos {e s a Λj Λi θj θi : ℝ} (he : e ≤ 1 / 100) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1 / 10) (hθj : θj = arccos a) (hs0 : 0 ≤ s) (hs : s ≤ 2 / Λj)
    (hΛj : 0 < Λj) (hΛi : 0 ≤ Λi) (hΛ : Λi ≤ Λj)
    (hθjs : |θj - s * Λj| ≤ e * |s| * Λj)
    (hθi : |θi - s * Λi| ≤ e * |s| * Λi)
    (hgap : |θj - θi - s * (Λj - Λi)| ≤ e * |s| * (Λj - Λi)) :
    1 / 2 * (a + (Λj - Λi) / Λj) ≤ cos θi ∧ cos θi ≤ 4 * (a + (Λj - Λi) / Λj) := by
  obtain ⟨h0, h1⟩ := later_phase_between (by linarith) hs0 hΛi hΛ hθi hgap
  have hθ2 : θj ≤ π / 2 := by rw [hθj]; exact arccos_le_pi_div_two.2 ha0
  obtain ⟨ha_lo, ha_hi⟩ := pi_div_two_sub_arccos ha0 (by linarith)
  rw [← hθj] at ha_lo ha_hi
  have hpi : π < 3.15 := pi_lt_d2
  have hpi' : 3 < π := pi_gt_three
  rw [abs_of_nonneg hs0] at hθjs hgap
  have hd : 0 ≤ Λj - Λi := sub_nonneg.2 hΛ
  -- the height is at least `1/Λj`
  have hsl : 1 / Λj ≤ s := by
    have hθl : 1.01 ≤ θj := by nlinarith
    have : 1.01 ≤ s * Λj * (1 + e) := by nlinarith [(abs_le.1 hθjs).2]
    have hsΛ : 0 ≤ s * Λj := mul_nonneg hs0 hΛj.le
    have := mul_le_mul_of_nonneg_left he hsΛ
    rw [div_le_iff₀ hΛj]; nlinarith
  have hsd1 : (Λj - Λi) / Λj ≤ s * (Λj - Λi) := by
    have := mul_le_mul_of_nonneg_right hsl hd
    calc (Λj - Λi) / Λj = 1 / Λj * (Λj - Λi) := by ring
      _ ≤ _ := this
  have hsd2 : s * (Λj - Λi) ≤ 2 * ((Λj - Λi) / Λj) := by
    have := mul_le_mul_of_nonneg_right hs hd
    calc s * (Λj - Λi) ≤ 2 / Λj * (Λj - Λi) := this
      _ = 2 * ((Λj - Λi) / Λj) := by ring
  have hgl : s * (Λj - Λi) * (99 / 100) ≤ θj - θi := by
    nlinarith [(abs_le.1 hgap).1, mul_nonneg hs0 hd]
  have hgu : θj - θi ≤ s * (Λj - Λi) * (101 / 100) := by
    nlinarith [(abs_le.1 hgap).2, mul_nonneg hs0 hd]
  obtain ⟨hb1, hb2⟩ := cos_bounds_near_vertical h0 (le_trans h1 hθ2)
  set D := (Λj - Λi) / Λj
  have hD : 0 ≤ D := div_nonneg hd hΛj.le
  constructor
  · have hx : (99 / 100) * (a + D) ≤ π / 2 - θi := by nlinarith
    have : 1 / 2 * (a + D) ≤ 2 / π * ((99 / 100) * (a + D)) := by
      rw [show 2 / π * ((99 / 100) * (a + D)) = (99 / 50) / π * (a + D) by ring]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [le_div_iff₀ (by positivity)]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hx (show (0:ℝ) ≤ 2 / π by positivity)]
  · have hx : π / 2 - θi ≤ 4 * (a + D) := by nlinarith
    linarith

/-- The sine of a phase near the vertical direction. -/
private theorem sin_near_vertical {θ c : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2) (hc0 : 0 ≤ c)
    (hc : cos θ ≤ c) (hc1 : c ≤ 1 / 10) : 99 / 100 ≤ sin θ := by
  have hcos0 : 0 ≤ cos θ := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) h1
  have := sin_ge_of_cos_le h0 (by linarith [pi_pos]) (c := c) (by rwa [abs_of_nonneg hcos0])
    (by linarith)
  nlinarith

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

/-- The polylogarithmic weight. -/
private def plg (Pw : ℕ) (x : ℝ) : ℝ := (1 + Real.log x) ^ Pw

/-- The ratio of a later real part to an earlier one across a gap `x`. -/
private def gapRatio (C : ℝ) (Pw : ℕ) (x : ℝ) : ℝ := 2 * Real.exp (-x) * (1 + 4 * C * x * plg Pw x)

/-- Largeness of one node value. -/
private def Qf (m : ℕ) (C w εmin : ℝ) (Pw : ℕ) (f : ℝ) : Prop :=
  100 ≤ f ∧ 1000 * m * w * C * plg Pw f ≤ εmin * f ∧ 66 * (4 * C * plg Pw f) ^ 5 ≤ f ^ 3

/-- Largeness of one gap. -/
private def Qg (m : ℕ) (C w εmin : ℝ) (Pw : ℕ) (G : ℝ) : Prop :=
  10 ≤ G ∧ 100 * m * w * gapRatio C Pw G ≤ εmin

private theorem one_le_plg {Pw : ℕ} {x : ℝ} (hx : 1 ≤ x) : 1 ≤ plg Pw x :=
  one_le_pow₀ (by have := Real.log_nonneg hx; linarith)

private theorem plg_nonneg {Pw : ℕ} {x : ℝ} (hx : 1 ≤ x) : 0 ≤ plg Pw x :=
  le_trans zero_le_one (one_le_plg hx)

private theorem plg_mono_pow {P Q : ℕ} (hPQ : P ≤ Q) {x : ℝ} (hx : 1 ≤ x) : plg P x ≤ plg Q x :=
  pow_le_pow_right₀ (by have := Real.log_nonneg hx; linarith) hPQ

private theorem plg_mono {Pw : ℕ} {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) : plg Pw x ≤ plg Pw y :=
  pow_le_pow_left₀ (by have := Real.log_nonneg hx; linarith)
    (by have := Real.log_le_log (by linarith) hxy; linarith) Pw

private theorem gapRatio_nonneg {C : ℝ} (hC : 0 ≤ C) {Pw : ℕ} {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ gapRatio C Pw x := by
  unfold gapRatio
  have := plg_nonneg (Pw := Pw) hx
  positivity

/-- Polylogarithms are eventually below any linear function. -/
private theorem eventually_plg_le (A : ℝ) (P : ℕ) : ∀ᶠ x in atTop, A * plg P x ≤ x := by
  have h := Real.tendsto_log_atTop.eventually (Hilbert16.FlagPaths.eventually_poly_le_exp A P)
  filter_upwards [h, eventually_gt_atTop 0] with x hx hx0
  rwa [Real.exp_log hx0] at hx

private theorem eventually_Qf (m : ℕ) {C w εmin : ℝ} (hC : 0 ≤ C) (hε : 0 < εmin) (Pw : ℕ) :
    ∀ᶠ f in atTop, Qf m C w εmin Pw f := by
  have h1 := eventually_plg_le (1000 * m * w * C / εmin) Pw
  have h2 := eventually_plg_le (66 * (4 * C) ^ 5) (5 * Pw)
  filter_upwards [h1, h2, eventually_ge_atTop (100 : ℝ)] with f hf1 hf2 hf3
  refine ⟨hf3, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ hε] at hf1; linarith
  · have hp : (4 * C * plg Pw f) ^ 5 = (4 * C) ^ 5 * plg (5 * Pw) f := by
      unfold plg; rw [mul_pow, ← pow_mul, mul_comm Pw 5]
    rw [hp, ← mul_assoc]
    have hf1' : (1 : ℝ) ≤ f := by linarith
    calc 66 * (4 * C) ^ 5 * plg (5 * Pw) f ≤ f := hf2
      _ ≤ f ^ 3 := by
        have h1 : f ≤ f * f := le_mul_of_one_le_right (by linarith) hf1'
        have h2 : f * f ≤ f * f * f := le_mul_of_one_le_right (by positivity) hf1'
        calc f ≤ f * f * f := h1.trans h2
          _ = f ^ 3 := by ring

private theorem tendsto_gapRatio {C : ℝ} (hC0 : 0 ≤ C) (Pw : ℕ) : Tendsto (gapRatio C Pw) atTop (𝓝 0) := by
  -- `plg Pw x ≤ x ^ Pw` for `x ≥ 1`, and `x ^ (Pw+1) e^{-x} → 0`.
  have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (Pw + 1)
  have hlim : Tendsto (fun x : ℝ => 2 * (x ^ 0 * Real.exp (-x)) +
      8 * |C| * (x ^ (Pw + 1) * Real.exp (-x))) atTop (𝓝 0) := by
    have := (h0.const_mul 2).add (h1.const_mul (8 * |C|))
    simpa using this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => (0 : ℝ)) tendsto_const_nhds hlim
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact gapRatio_nonneg hC0 hx
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    unfold gapRatio
    have hl : plg Pw x ≤ x ^ Pw := by
      unfold plg
      apply pow_le_pow_left₀ (by have := Real.log_nonneg hx; linarith)
      have := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < x); linarith
    have hp := plg_nonneg (Pw := Pw) hx
    have he := Real.exp_pos (-x)
    have hC : C ≤ |C| := le_abs_self C
    have hx0 : 0 ≤ x := by linarith
    have : C * x * plg Pw x ≤ |C| * x ^ (Pw + 1) := by
      rw [pow_succ]
      calc C * x * plg Pw x ≤ |C| * x * plg Pw x :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hx0) hp
        _ ≤ |C| * x * x ^ Pw := mul_le_mul_of_nonneg_left hl (by positivity)
        _ = |C| * (x ^ Pw * x) := by ring
    simp only [pow_zero, one_mul]
    nlinarith

private theorem eventually_Qg (m : ℕ) {C w εmin : ℝ} (hC : 0 ≤ C) (hw : 0 < w) (hε : 0 < εmin)
    (Pw : ℕ) : ∀ᶠ G in atTop, Qg m C w εmin Pw G := by
  have hpos : 0 < εmin / (100 * ((m : ℝ) + 1) * w) := by positivity
  have h := (tendsto_gapRatio hC Pw).eventually (ge_mem_nhds hpos)
  filter_upwards [h, eventually_ge_atTop (10 : ℝ)] with G hG hG10
  refine ⟨hG10, ?_⟩
  have hr := gapRatio_nonneg hC (Pw := Pw) (by linarith : (1 : ℝ) ≤ G)
  rw [le_div_iff₀ (by positivity)] at hG
  have : (m : ℝ) * w * gapRatio C Pw G ≤ ((m : ℝ) + 1) * w * gapRatio C Pw G := by
    apply mul_le_mul_of_nonneg_right _ hr
    apply mul_le_mul_of_nonneg_right _ hw.le
    linarith
  nlinarith

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}

/-- All node values and gaps are large, and the angular error is small. -/
private structure Regime (H : PathEstimates P D N width start) (C : ℝ) (Pw : ℕ) (w εmin : ℝ)
    (u : ℝ) : Prop where
  start_lt : start < u
  err : H.error.value u ≤ 1 / 100
  big : ∀ i, Qf m C w εmin Pw (P.referenceLog i u)
  gap : ∀ i l, i < l → Qg m C w εmin Pw (P.referenceLog i u - P.referenceLog l u)

namespace Regime

variable {H : PathEstimates P D N width start} {C : ℝ} {Pw : ℕ} {w εmin u : ℝ}

private theorem f_ge (hR : Regime H C Pw w εmin u) (i : Fin m) : 100 ≤ P.referenceLog i u :=
  (hR.big i).1

private theorem gap_ge (hR : Regime H C Pw w εmin u) {i l : Fin m} (h : i < l) :
    10 ≤ P.referenceLog i u - P.referenceLog l u :=
  (hR.gap i l h).1

private theorem ref_lt (hR : Regime H C Pw w εmin u) {i l : Fin m} (h : i < l) :
    P.referenceLog l u < P.referenceLog i u := by
  have := hR.gap_ge h; linarith

private theorem ref_le (hR : Regime H C Pw w εmin u) {i l : Fin m} (h : i ≤ l) :
    P.referenceLog l u ≤ P.referenceLog i u := by
  rcases h.lt_or_eq with h | h
  · exact (hR.ref_lt h).le
  · rw [h]

private theorem err_nonneg (_hR : Regime H C Pw w εmin u) : 0 ≤ H.error.value u :=
  H.error.nonnegative u

private theorem rate_lower (hR : Regime H C Pw w εmin u) (i : Fin m) :
    P.referenceLog i u / 2 ≤ P.rate i u :=
  (H.first_bounds i u hR.start_lt).1

private theorem rate_pos' (hR : Regime H C Pw w εmin u) (i : Fin m) : 0 < P.rate i u := by
  have := hR.rate_lower i; have := hR.f_ge i; linarith

private theorem rate_upper (hR : Regime H C Pw w εmin u) (hC : H.constant ≤ C) (hP : H.polylogPower ≤ Pw)
    (i : Fin m) : P.rate i u ≤ C * P.referenceLog i u * plg Pw (P.referenceLog i u) := by
  have h := (H.first_bounds i u hR.start_lt).2
  have hf : 1 ≤ P.referenceLog i u := by have := hR.f_ge i; linarith
  have h1 : (1 + Real.log (P.referenceLog i u)) ^ H.polylogPower ≤ plg Pw (P.referenceLog i u) :=
    plg_mono_pow hP hf
  have h0 : 0 ≤ (1 + Real.log (P.referenceLog i u)) ^ H.polylogPower := by
    have := Real.log_nonneg hf; positivity
  calc P.rate i u ≤ H.constant * P.referenceLog i u *
        (1 + Real.log (P.referenceLog i u)) ^ H.polylogPower := h
    _ ≤ C * P.referenceLog i u * plg Pw (P.referenceLog i u) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right hC (by linarith)) h1 h0
      have := H.constant_positive; nlinarith

private theorem rate_lt (hR : Regime H C Pw w εmin u) {i l : Fin m} (h : i < l) :
    P.rate l u < P.rate i u :=
  H.rate_order i l u h hR.start_lt

private theorem rate_le (hR : Regime H C Pw w εmin u) {i l : Fin m} (h : i ≤ l) :
    P.rate l u ≤ P.rate i u := by
  rcases h.lt_or_eq with h | h
  · exact (hR.rate_lt h).le
  · rw [h]

private theorem gap_rate_lower (hR : Regime H C Pw w εmin u) {i l : Fin m} (h : i < l) :
    (P.referenceLog i u - P.referenceLog l u) / 2 ≤ P.rate i u - P.rate l u :=
  (H.gaps i l u h hR.start_lt).1

private theorem gap_rate_upper (hR : Regime H C Pw w εmin u) (hC : H.constant ≤ C)
    (hP : H.polylogPower ≤ Pw) {i l : Fin m} (h : i < l) :
    P.rate i u - P.rate l u ≤ C * (P.referenceLog i u - P.referenceLog l u) *
      plg Pw (P.referenceLog i u - P.referenceLog l u) := by
  have hg := (H.gaps i l u h hR.start_lt).2
  have hG : 1 ≤ P.referenceLog i u - P.referenceLog l u := by
    have := hR.gap_ge h; linarith
  have h1 := plg_mono_pow (x := P.referenceLog i u - P.referenceLog l u) hP hG
  have h0 : 0 ≤ (1 + Real.log (P.referenceLog i u - P.referenceLog l u)) ^ H.polylogPower := by
    have := Real.log_nonneg hG; positivity
  calc P.rate i u - P.rate l u ≤ H.constant * (P.referenceLog i u - P.referenceLog l u) *
        (1 + Real.log (P.referenceLog i u - P.referenceLog l u)) ^ H.polylogPower := hg
    _ ≤ _ := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right hC (by linarith)) h1 h0
      have := H.constant_positive; nlinarith

end Regime

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start} {C : ℝ} {Pw : ℕ} {w εmin u : ℝ}

private theorem in_range (hR : Regime H C Pw w εmin u) (hw : 4 ≤ width) {j : Fin m} {s : ℝ}
    (hs : |s| ≤ 2 / P.rate j u) : |s| < width / P.rate j u :=
  lt_of_le_of_lt hs (div_lt_div_of_pos_right (by linarith) (hR.rate_pos' j))

private theorem scale_re_eq (L : BandDetermination P) (σ : Bool) (i : Fin m) (u s : ℝ) :
    (L.scale i (atHeight σ u s)).re = Real.exp (rl L σ i u s) * Real.cos (th L σ i u s) := by
  rw [BandDetermination.scale]; exact exp_lg_re L σ i u s

private theorem rl_bounds (hR : Regime H C Pw w εmin u) (hw : 4 ≤ width) (σ : Bool) {j i : Fin m}
    (hji : j ≤ i) {s : ℝ} (hs : |s| ≤ 2 / P.rate j u) :
    P.referenceLog i u - H.error.value u ≤ rl (D σ j) σ i u s ∧
      rl (D σ j) σ i u s ≤ P.referenceLog i u + H.error.value u := by
  have h := abs_le.1 (rl_close H σ hji hR.start_lt (in_range hR hw hs))
  constructor <;> linarith [h.1, h.2]

/-- Later real parts are controlled by the own cosine and the rate gap. -/
private theorem later_re_upper (hR : Regime H C Pw w εmin u) (hw : 4 ≤ width) (σ : Bool)
    {j i : Fin m} (hji : j < i) {s : ℝ} (hs : |s| ≤ 2 / P.rate j u)
    (hcos : 0 ≤ Real.cos (th (D σ j) σ j u s)) :
    ((D σ j).scale i (atHeight σ u s)).re ≤
      Real.exp (P.referenceLog i u + H.error.value u) *
        (Real.cos (th (D σ j) σ j u s) + 4 * (P.rate j u - P.rate i u) / P.rate j u) := by
  have hr := in_range hR hw hs
  have hgap := th_gap_close H σ (le_refl j) hji hR.start_lt hr
  have hc := later_cos_upper (H.error.nonnegative u) (by linarith [hR.err]) (hR.rate_pos' j)
    (hR.rate_le hji.le) hs hgap
  rw [scale_re_eq]
  have hρ := (rl_bounds hR hw σ hji.le hs).2
  have hD : 0 ≤ 4 * (P.rate j u - P.rate i u) / P.rate j u := by
    have := hR.rate_le hji.le; have := hR.rate_pos' j
    apply div_nonneg _ this.le; linarith
  rcases le_or_gt 0 (Real.cos (th (D σ j) σ i u s)) with h0 | h0
  · calc Real.exp (rl (D σ j) σ i u s) * Real.cos (th (D σ j) σ i u s)
        ≤ Real.exp (P.referenceLog i u + H.error.value u) * Real.cos (th (D σ j) σ i u s) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hρ) h0
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
  · have : Real.exp (rl (D σ j) σ i u s) * Real.cos (th (D σ j) σ i u s) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h0.le
    exact le_trans this (mul_nonneg (Real.exp_pos _).le (add_nonneg hcos hD))

/-- For nonnegative height the later phases lie between `0` and the own phase. -/
private theorem later_phase (hR : Regime H C Pw w εmin u) (hw : 4 ≤ width) (σ : Bool)
    {j i : Fin m} (hji : j ≤ i) {s : ℝ} (hs : |s| ≤ 2 / P.rate j u) (hs0 : 0 ≤ s) :
    0 ≤ th (D σ j) σ i u s ∧ th (D σ j) σ i u s ≤ th (D σ j) σ j u s := by
  have hr := in_range hR hw hs
  rcases hji.lt_or_eq with hji | hji
  · exact later_phase_between (by linarith [hR.err]) hs0 (hR.rate_pos' i).le
      (hR.rate_le hji.le) (th_close H σ hji.le hR.start_lt hr)
      (th_gap_close H σ (le_refl j) hji hR.start_lt hr)
  · subst hji
    have h := th_close H σ (le_refl j) hR.start_lt hr
    rw [abs_of_nonneg hs0] at h
    refine ⟨?_, le_rfl⟩
    have := hR.rate_pos' j
    have he := hR.err
    nlinarith [(abs_le.1 h).1, mul_nonneg hs0 this.le]

/-- Later real parts are nonnegative for nonnegative height below the vertical. -/
private theorem later_re_nonneg (hR : Regime H C Pw w εmin u) (hw : 4 ≤ width) (σ : Bool)
    {j i : Fin m} (hji : j ≤ i) {s : ℝ} (hs : |s| ≤ 2 / P.rate j u) (hs0 : 0 ≤ s)
    (hθ : th (D σ j) σ j u s ≤ Real.pi / 2) :
    0 ≤ ((D σ j).scale i (atHeight σ u s)).re := by
  obtain ⟨h0, h1⟩ := later_phase hR hw σ hji hs hs0
  rw [scale_re_eq]
  exact mul_nonneg (Real.exp_pos _).le
    (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith))

/-- One later term of the barrier is a small multiple of the own real part. -/
private theorem later_term_small (hR : Regime H C Pw w εmin u) (hC : H.constant ≤ C)
    (hP : H.polylogPower ≤ Pw) (hw : 4 ≤ width) (hwt : 0 ≤ w) {ε : ℝ} (hε : εmin ≤ ε)
    (hε2 : ε ≤ 1 / 2) (hεm : 0 < εmin) (σ : Bool) {j i : Fin m} (hji : j < i) {s : ℝ}
    (hs : |s| ≤ 2 / P.rate j u)
    (hcos : ε / (2 * P.rate j u) ≤ Real.cos (th (D σ j) σ j u s)) :
    w * ((D σ j).scale i (atHeight σ u s)).re ≤
      Real.exp (P.referenceLog j u) * Real.cos (th (D σ j) σ j u s) / (50 * m) := by
  set c := Real.cos (th (D σ j) σ j u s) with hcdef
  have hΛj := hR.rate_pos' j
  have hε0 : 0 < ε := by linarith
  have hc0 : 0 < c := lt_of_lt_of_le (div_pos hε0 (by positivity)) hcos
  have hup := later_re_upper hR hw σ hji hs hc0.le
  set G := P.referenceLog j u - P.referenceLog i u with hG
  have hG10 := hR.gap_ge hji
  have hQ := (hR.gap j i hji).2
  rw [← hG] at hQ hG10
  have hgu := hR.gap_rate_upper hC hP hji
  rw [← hG] at hgu
  have hpl := plg_nonneg (Pw := Pw) (show (1 : ℝ) ≤ G by linarith)
  have hm : (1 : ℝ) ≤ m := by
    have : 0 < m := Fin.pos j
    exact_mod_cast this
  -- `1/Λ ≤ 2c/ε`
  have hinv : 1 / P.rate j u ≤ 2 * c / ε := by
    rw [div_le_div_iff₀ hΛj (by linarith)]
    rw [div_le_iff₀ (by positivity)] at hcos
    linarith
  have hD : 4 * (P.rate j u - P.rate i u) / P.rate j u ≤
      c * (8 * C * G * plg Pw G / ε) := by
    have h1 : 4 * (P.rate j u - P.rate i u) / P.rate j u ≤
        4 * (C * G * plg Pw G) * (1 / P.rate j u) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hCG : 0 ≤ C * G * plg Pw G := by
      have := (hR.gap_rate_lower hji); rw [← hG] at this
      nlinarith
    calc _ ≤ 4 * (C * G * plg Pw G) * (1 / P.rate j u) := h1
      _ ≤ 4 * (C * G * plg Pw G) * (2 * c / ε) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = c * (8 * C * G * plg Pw G / ε) := by ring
  have hsum : c + 4 * (P.rate j u - P.rate i u) / P.rate j u ≤
      c * (2 / ε) * (1 + 4 * C * G * plg Pw G) := by
    have h2 : 1 ≤ 2 / ε := by rw [le_div_iff₀ (by linarith)]; linarith
    have hCG : 0 ≤ C * G * plg Pw G := by
      have := (hR.gap_rate_lower hji); rw [← hG] at this
      have := hR.gap_rate_upper hC hP hji; rw [← hG] at this
      nlinarith
    have : c * (8 * C * G * plg Pw G / ε) = c * (2 / ε) * (4 * C * G * plg Pw G) := by ring
    nlinarith [mul_le_mul_of_nonneg_left h2 hc0.le]
  have hexp : Real.exp (P.referenceLog i u + H.error.value u) ≤
      Real.exp (P.referenceLog j u) * Real.exp (-G) * (51 / 50) := by
    rw [← Real.exp_add]
    have : P.referenceLog i u + H.error.value u = P.referenceLog j u + -G + H.error.value u := by
      rw [hG]; ring
    rw [this, Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have : Real.exp (H.error.value u) ≤ Real.exp (1 / 100) := Real.exp_le_exp.2 hR.err
    have h2 : Real.exp (1 / 100 : ℝ) ≤ 51 / 50 := by
      have := Real.exp_bound' (x := (1 / 100 : ℝ)) (by norm_num) (by norm_num) (n := 2)
        (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    linarith
  have hgr : Real.exp (-G) * (1 + 4 * C * G * plg Pw G) = gapRatio C Pw G / 2 := by
    unfold gapRatio; ring
  have hQ' : w * gapRatio C Pw G ≤ εmin / (100 * m) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hfin : w * (Real.exp (P.referenceLog i u + H.error.value u) *
      (c + 4 * (P.rate j u - P.rate i u) / P.rate j u)) ≤
      Real.exp (P.referenceLog j u) * c / (50 * m) := by
    have hX := Real.exp_pos (P.referenceLog j u)
    have hgr0 : 0 ≤ gapRatio C Pw G := gapRatio_nonneg (by nlinarith [H.constant_positive])
      (by linarith)
    calc w * (Real.exp (P.referenceLog i u + H.error.value u) *
          (c + 4 * (P.rate j u - P.rate i u) / P.rate j u))
        ≤ w * (Real.exp (P.referenceLog j u) * Real.exp (-G) * (51 / 50) *
          (c * (2 / ε) * (1 + 4 * C * G * plg Pw G))) := by
          apply mul_le_mul_of_nonneg_left _ hwt
          have hD0 : 0 ≤ 4 * (P.rate j u - P.rate i u) / P.rate j u := by
            have := hR.rate_le hji.le
            apply div_nonneg _ hΛj.le; linarith
          apply mul_le_mul hexp hsum (by linarith) (by positivity)
      _ = Real.exp (P.referenceLog j u) * c * (51 / 50) * (1 / ε) *
          (w * gapRatio C Pw G) := by unfold gapRatio; field_simp
      _ ≤ Real.exp (P.referenceLog j u) * c * (51 / 50) * (1 / ε) * (εmin / (100 * m)) := by
          apply mul_le_mul_of_nonneg_left hQ'
          have : 0 < 1 / ε := by apply div_pos one_pos; linarith
          have := mul_pos (mul_pos hX hc0) (show (0:ℝ) < 51 / 50 by norm_num)
          positivity
      _ ≤ Real.exp (P.referenceLog j u) * c / (50 * m) := by
          have : (1 / ε) * εmin ≤ 1 := by
            rw [div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]; exact hε
          rw [div_eq_mul_one_div (Real.exp (P.referenceLog j u) * c)]
          have hXc : 0 ≤ Real.exp (P.referenceLog j u) * c := by positivity
          calc Real.exp (P.referenceLog j u) * c * (51 / 50) * (1 / ε) * (εmin / (100 * m))
              = Real.exp (P.referenceLog j u) * c * ((51 / 50) / (100 * m)) * ((1 / ε) * εmin) := by
                ring
            _ ≤ Real.exp (P.referenceLog j u) * c * ((51 / 50) / (100 * m)) * 1 :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ ≤ Real.exp (P.referenceLog j u) * c * (1 / (50 * m)) := by
                rw [mul_one]
                apply mul_le_mul_of_nonneg_left _ hXc
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                nlinarith
  calc w * ((D σ j).scale i (atHeight σ u s)).re ≤
      w * (Real.exp (P.referenceLog i u + H.error.value u) *
        (c + 4 * (P.rate j u - P.rate i u) / P.rate j u)) := mul_le_mul_of_nonneg_left hup hwt
    _ ≤ _ := hfin

/-- The real part of the barrier, term by term. -/
private theorem barrier_re (L : BandDetermination P) (j : Fin m) (A K : ℝ) (z : ℂ) :
    (L.barrier j A K z).re = (L.scale j z).re -
      A * ∑ i ∈ Finset.univ.filter (j < ·), (L.scale i z).re -
      (L.scale j z / Complex.exp ((K : ℂ) * Complex.log (L.logarithm j z))).re := by
  simp [BandDetermination.barrier, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum]

/-- The polynomial margin term in the barrier. -/
private def margin (L : BandDetermination P) (j : Fin m) (K : ℝ) (z : ℂ) : ℂ :=
  L.scale j z / Complex.exp ((K : ℂ) * Complex.log (L.logarithm j z))

private theorem rl_ge (hR : Regime H C Pw w εmin u) (hw : 4 ≤ width) (σ : Bool) (j : Fin m)
    {s : ℝ} (hs : |s| ≤ 2 / P.rate j u) : 99 ≤ rl (D σ j) σ j u s := by
  have := (rl_bounds hR hw σ (le_refl j) hs).1
  have := hR.f_ge j; have := hR.err; linarith

private theorem norm_margin (hR : Regime H C Pw w εmin u) (hw : 4 ≤ width) (σ : Bool) (j : Fin m)
    {K : ℝ} (hK2 : 2 ≤ K) {s : ℝ} (hs : |s| ≤ 2 / P.rate j u) :
    ‖margin (D σ j) j K (atHeight σ u s)‖ ≤
      Real.exp (rl (D σ j) σ j u s) / (rl (D σ j) σ j u s) ^ 2 := by
  have hρ := rl_ge hR hw σ j hs
  set L := (D σ j).logarithm j (atHeight σ u s) with hL
  have hLre : L.re = rl (D σ j) σ j u s := rfl
  have hL0 : L ≠ 0 := by intro h; rw [h] at hLre; simp at hLre; linarith
  rw [margin, BandDetermination.scale, ← hL, norm_exp_div_cpowK L K hL0, hLre]
  have hn : rl (D σ j) σ j u s ≤ ‖L‖ := by rw [← hLre]; exact Complex.re_le_norm L
  have h1 : ‖L‖ ^ (-K) ≤ (rl (D σ j) σ j u s) ^ (-K) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hn (by linarith)
  have h2 : (rl (D σ j) σ j u s) ^ (-K) ≤ (rl (D σ j) σ j u s) ^ (-(2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h3 : (rl (D σ j) σ j u s) ^ (-(2 : ℝ)) = 1 / (rl (D σ j) σ j u s) ^ 2 := by
    rw [Real.rpow_neg (by linarith), one_div]; norm_cast
  rw [div_eq_mul_one_div, ← h3]
  exact mul_le_mul_of_nonneg_left (h1.trans h2) (Real.exp_pos _).le

private theorem exp_err_le (hR : Regime H C Pw w εmin u) : Real.exp (H.error.value u) ≤ 51 / 50 := by
  have : Real.exp (H.error.value u) ≤ Real.exp (1 / 100) := Real.exp_le_exp.2 hR.err
  have h2 : Real.exp (1 / 100 : ℝ) ≤ 51 / 50 := by
    have := Real.exp_bound' (x := (1 / 100 : ℝ)) (by norm_num) (by norm_num) (n := 2)
      (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  linarith

private theorem exp_neg_err_ge (hR : Regime H C Pw w εmin u) :
    49 / 50 ≤ Real.exp (-H.error.value u) := by
  have h := Real.add_one_le_exp (-H.error.value u)
  have := hR.err; linarith

/-- The margin is small against the own real part above the level `ε/(2Λ)`. -/
private theorem margin_re_small (hR : Regime H C Pw w εmin u) (hC : H.constant ≤ C)
    (hP : H.polylogPower ≤ Pw) (hw : 4 ≤ width) (hwt : 2 ≤ w) {ε : ℝ} (hε : εmin ≤ ε)
    (hεm : 0 < εmin) (σ : Bool) (j : Fin m) {K : ℝ} (hK2 : 2 ≤ K) {s : ℝ}
    (hs : |s| ≤ 2 / P.rate j u)
    (hcos : ε / (2 * P.rate j u) ≤ Real.cos (th (D σ j) σ j u s)) :
    (margin (D σ j) j K (atHeight σ u s)).re ≤
      Real.exp (P.referenceLog j u) * Real.cos (th (D σ j) σ j u s) / 50 := by
  have hn := norm_margin hR hw σ j hK2 hs
  have hre := Complex.re_le_norm (margin (D σ j) j K (atHeight σ u s))
  set ρ := rl (D σ j) σ j u s
  set f := P.referenceLog j u
  set c := Real.cos (th (D σ j) σ j u s)
  obtain ⟨hρ1, hρ2⟩ := rl_bounds hR hw σ (le_refl j) hs
  have hf := hR.f_ge j
  have he := hR.err
  have he0 := H.error.nonnegative u
  have hΛ := hR.rate_upper hC hP j
  have hΛ0 := hR.rate_pos' j
  have hQ := (hR.big j).2.1
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Fin.pos j
  have hpl := one_le_plg (Pw := Pw) (show (1 : ℝ) ≤ f by linarith)
  -- `Λ ≤ ε f² / 2000`
  have hΛf : P.rate j u ≤ ε * f ^ 2 / 2000 := by
    have h1 : C * plg Pw f ≤ ε * f / 2000 := by
      have : 1000 * (m : ℝ) * w * (C * plg Pw f) ≤ εmin * f := by linarith
      have h2 : 2000 * (C * plg Pw f) ≤ 1000 * (m : ℝ) * w * (C * plg Pw f) := by
        have hCp : 0 ≤ C * plg Pw f := by nlinarith [H.constant_positive]
        have : (2000 : ℝ) ≤ 1000 * m * w := by nlinarith
        nlinarith
      nlinarith
    calc P.rate j u ≤ C * f * plg Pw f := hΛ
      _ = f * (C * plg Pw f) := by ring
      _ ≤ f * (ε * f / 2000) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = ε * f ^ 2 / 2000 := by ring
  have hε0 : 0 < ε := by linarith
  have hc : 1000 / f ^ 2 ≤ c := by
    calc 1000 / f ^ 2 = ε / (2 * (ε * f ^ 2 / 2000)) := by field_simp; ring
      _ ≤ ε / (2 * P.rate j u) := by
          apply div_le_div_of_nonneg_left hε0.le (by positivity) (by linarith)
      _ ≤ c := hcos
  have hX : Real.exp ρ / ρ ^ 2 ≤ Real.exp f * (51 / 50) / (f * (49 / 50)) ^ 2 := by
    apply div_le_div₀ (by positivity)
    · rw [show f + H.error.value u = f + H.error.value u from rfl] at hρ2
      calc Real.exp ρ ≤ Real.exp (f + H.error.value u) := Real.exp_le_exp.2 hρ2
        _ = Real.exp f * Real.exp (H.error.value u) := Real.exp_add _ _
        _ ≤ Real.exp f * (51 / 50) := mul_le_mul_of_nonneg_left (exp_err_le hR) (Real.exp_pos _).le
    · positivity
    · have : f * (49 / 50) ≤ ρ := by linarith
      exact pow_le_pow_left₀ (by positivity) this 2
  have hY : Real.exp f * (51 / 50) / (f * (49 / 50)) ^ 2 ≤ Real.exp f * c / 50 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hEf := Real.exp_pos f
    have : 1000 ≤ c * f ^ 2 := by rwa [div_le_iff₀ (by positivity)] at hc
    nlinarith
  linarith

/-- Positivity of the barrier while the own cosine is at least `ε/(2Λ)`. -/
private theorem barrier_re_pos (hR : Regime H C Pw w εmin u) (hC : H.constant ≤ C)
    (hP : H.polylogPower ≤ Pw) (hw : 4 ≤ width) (hwt : 2 ≤ w) {ε : ℝ} (hε : εmin ≤ ε)
    (hε2 : ε ≤ 1 / 2) (hεm : 0 < εmin) (σ : Bool) (j : Fin m) {K : ℝ} (hK2 : 2 ≤ K) {s : ℝ}
    (hs : |s| ≤ 2 / P.rate j u)
    (hcos : ε / (2 * P.rate j u) ≤ Real.cos (th (D σ j) σ j u s)) :
    0 < ((D σ j).barrier j w K (atHeight σ u s)).re := by
  rw [barrier_re]
  have hΛ0 := hR.rate_pos' j
  have hε0 : 0 < ε := by linarith
  have hc0 : 0 < Real.cos (th (D σ j) σ j u s) := lt_of_lt_of_le (by positivity) hcos
  set X := Real.exp (P.referenceLog j u) * Real.cos (th (D σ j) σ j u s) with hX
  have hX0 : 0 < X := by positivity
  have hm : (0 : ℝ) < m := by exact_mod_cast Fin.pos j
  -- the own term
  have hown : X * (49 / 50) ≤ ((D σ j).scale j (atHeight σ u s)).re := by
    rw [scale_re_eq]
    have hρ := (rl_bounds hR hw σ (le_refl j) hs).1
    have : Real.exp (P.referenceLog j u) * (49 / 50) ≤ Real.exp (rl (D σ j) σ j u s) := by
      calc Real.exp (P.referenceLog j u) * (49 / 50)
          ≤ Real.exp (P.referenceLog j u) * Real.exp (-H.error.value u) :=
            mul_le_mul_of_nonneg_left (exp_neg_err_ge hR) (Real.exp_pos _).le
        _ = Real.exp (P.referenceLog j u - H.error.value u) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ _ := Real.exp_le_exp.2 hρ
    rw [hX]; nlinarith
  -- the later terms
  have hlater : w * ∑ i ∈ Finset.univ.filter (j < ·), ((D σ j).scale i (atHeight σ u s)).re ≤
      X / 50 := by
    rw [Finset.mul_sum]
    calc ∑ i ∈ Finset.univ.filter (j < ·), w * ((D σ j).scale i (atHeight σ u s)).re
        ≤ ∑ _i ∈ Finset.univ.filter (j < ·), X / (50 * m) := by
          apply Finset.sum_le_sum
          intro i hi
          exact later_term_small hR hC hP hw (by linarith) hε hε2 hεm σ
            (Finset.mem_filter.1 hi).2 hs hcos
      _ = ((Finset.univ.filter (j < ·)).card : ℝ) * (X / (50 * m)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * (X / (50 * m)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (j < ·)
          rw [Finset.card_univ, Fintype.card_fin] at this
          exact_mod_cast this
      _ = X / 50 := by field_simp
  have hmar := margin_re_small hR hC hP hw hwt hε hεm σ j hK2 hs hcos
  rw [margin] at hmar
  linarith

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start} {C : ℝ} {Pw : ℕ} {w εmin u : ℝ}

private theorem lg_re (L : BandDetermination P) (σ : Bool) (i : Fin m) (u s : ℝ) :
    (L.logarithm i (atHeight σ u s)).re = rl L σ i u s := rfl

private theorem abs_lg_im (L : BandDetermination P) (σ : Bool) (i : Fin m) (u s : ℝ) :
    |(L.logarithm i (atHeight σ u s)).im| = |th L σ i u s| := by
  have h : (L.logarithm i (atHeight σ u s)).im = lateralSign σ * th L σ i u s := by
    rw [th, lg, ← mul_assoc, lateralSign_sq, one_mul]
  rw [h, abs_mul, abs_lateralSign, one_mul]

/-- The margin has real part at least `e^f / (5 f^(K+1))`. -/
private theorem margin_re_ge (hR : Regime H C Pw w εmin u) (hw : 4 ≤ width) (σ : Bool) (j : Fin m)
    {K : ℝ} (hK2 : 2 ≤ K) (hK4 : K ≤ 4) {s : ℝ} (hs : |s| ≤ 2 / P.rate j u)
    (hθ : |th (D σ j) σ j u s| ≤ Real.pi / 2) :
    Real.exp (P.referenceLog j u) / (5 * P.referenceLog j u ^ (K + 1)) ≤
      (margin (D σ j) j K (atHeight σ u s)).re := by
  have hρ := rl_ge hR hw σ j hs
  obtain ⟨hρ1, hρ2⟩ := rl_bounds hR hw σ (le_refl j) hs
  have hf := hR.f_ge j
  have he := hR.err
  have h := margin_re_lower (L := (D σ j).logarithm j (atHeight σ u s)) (K := K)
    (by rw [lg_re]; linarith) (by rw [abs_lg_im]; exact hθ) hK2 hK4
  rw [lg_re] at h
  rw [margin, BandDetermination.scale]
  refine le_trans ?_ h
  set ρ := rl (D σ j) σ j u s
  set f := P.referenceLog j u
  have hρf : ρ ≤ f * (10001 / 10000) := by linarith
  have hpow : ρ ^ (K + 1) ≤ f ^ (K + 1) * (1001 / 1000) := by
    have h1 : ρ ^ (K + 1) ≤ (f * (10001 / 10000)) ^ (K + 1) :=
      Real.rpow_le_rpow (by linarith) hρf (by linarith)
    have h2 : (f * (10001 / 10000)) ^ (K + 1) = f ^ (K + 1) * (10001 / 10000 : ℝ) ^ (K + 1) :=
      Real.mul_rpow (by linarith) (by norm_num)
    have h3 : (10001 / 10000 : ℝ) ^ (K + 1) ≤ (10001 / 10000 : ℝ) ^ (5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h4 : (10001 / 10000 : ℝ) ^ (5 : ℝ) ≤ 1001 / 1000 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    have hfK : 0 < f ^ (K + 1) := Real.rpow_pos_of_pos (by linarith) _
    nlinarith
  have hexp : Real.exp f * (49 / 50) ≤ Real.exp ρ := by
    calc Real.exp f * (49 / 50) ≤ Real.exp f * Real.exp (-H.error.value u) :=
          mul_le_mul_of_nonneg_left (exp_neg_err_ge hR) (Real.exp_pos _).le
      _ = Real.exp (f - H.error.value u) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp ρ := Real.exp_le_exp.2 hρ1
  have hfK : 0 < f ^ (K + 1) := Real.rpow_pos_of_pos (by linarith) _
  have hρK : 0 < ρ ^ (K + 1) := Real.rpow_pos_of_pos (by linarith) _
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hE := Real.exp_pos f
  nlinarith [mul_le_mul_of_nonneg_left hpow (show (0:ℝ) ≤ Real.exp f * 4 by positivity)]

/-- Where the barrier is nonnegative, the own real part carries the buffer. -/
private theorem buffer_of_barrier_nonneg (hR : Regime H C Pw w εmin u) (hw : 4 ≤ width) (σ : Bool)
    (j : Fin m) {K : ℝ} (hK2 : 2 ≤ K) (hK4 : K ≤ 4) {s : ℝ} (hs : |s| ≤ 2 / P.rate j u)
    (hθ : |th (D σ j) σ j u s| ≤ Real.pi / 2)
    (hB : 0 ≤ ((D σ j).barrier j w K (atHeight σ u s)).re) :
    w * (∑ i ∈ Finset.univ.filter (j < ·), ((D σ j).scale i (atHeight σ u s)).re) +
        Real.exp (P.referenceLog j u) / (5 * P.referenceLog j u ^ (K + 1)) ≤
      ((D σ j).scale j (atHeight σ u s)).re := by
  have hm := margin_re_ge hR hw σ j hK2 hK4 hs hθ
  rw [barrier_re] at hB
  rw [margin] at hm
  linarith

/-- Near the vertical direction the barrier is negative. -/
private theorem barrier_re_neg (hR : Regime H C Pw w εmin u) (hw : 4 ≤ width) (σ : Bool) (j : Fin m)
    {K : ℝ} (hK2 : 2 ≤ K) (hK4 : K ≤ 4) (hwt : 0 ≤ w) {s : ℝ} (hs : |s| ≤ 2 / P.rate j u)
    (hs0 : 0 ≤ s) (hθ : th (D σ j) σ j u s ≤ Real.pi / 2)
    (hcos : Real.cos (th (D σ j) σ j u s) ≤ 1 / (32 * P.referenceLog j u ^ (K + 1))) :
    ((D σ j).barrier j w K (atHeight σ u s)).re < 0 := by
  have hθ0 := (later_phase hR hw σ (le_refl j) hs hs0).1
  have hθa : |th (D σ j) σ j u s| ≤ Real.pi / 2 := by rw [abs_of_nonneg hθ0]; exact hθ
  have hm := margin_re_ge hR hw σ j hK2 hK4 hs hθa
  rw [barrier_re]
  rw [margin] at hm
  have hsum : 0 ≤ ∑ i ∈ Finset.univ.filter (j < ·), ((D σ j).scale i (atHeight σ u s)).re :=
    Finset.sum_nonneg fun i hi =>
      later_re_nonneg hR hw σ (Finset.mem_filter.1 hi).2.le hs hs0 hθ
  have hown : ((D σ j).scale j (atHeight σ u s)).re ≤
      Real.exp (P.referenceLog j u) * (51 / 50) * (1 / (32 * P.referenceLog j u ^ (K + 1))) := by
    rw [scale_re_eq]
    have hρ := (rl_bounds hR hw σ (le_refl j) hs).2
    have hc0 : 0 ≤ Real.cos (th (D σ j) σ j u s) :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hθ
    have he : Real.exp (rl (D σ j) σ j u s) ≤ Real.exp (P.referenceLog j u) * (51 / 50) :=
      calc Real.exp (rl (D σ j) σ j u s) ≤ Real.exp (P.referenceLog j u + H.error.value u) :=
            Real.exp_le_exp.2 hρ
        _ = Real.exp (P.referenceLog j u) * Real.exp (H.error.value u) := Real.exp_add _ _
        _ ≤ Real.exp (P.referenceLog j u) * (51 / 50) :=
            mul_le_mul_of_nonneg_left (exp_err_le hR) (Real.exp_pos _).le
    exact mul_le_mul he hcos hc0 (by positivity)
  have hfK : 0 < P.referenceLog j u ^ (K + 1) :=
    Real.rpow_pos_of_pos (by linarith [hR.f_ge j]) _
  have hE := Real.exp_pos (P.referenceLog j u)
  have key : Real.exp (P.referenceLog j u) * (51 / 50) * (1 / (32 * P.referenceLog j u ^ (K + 1)))
      < Real.exp (P.referenceLog j u) / (5 * P.referenceLog j u ^ (K + 1)) := by
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hE hfK]
  nlinarith

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The vertical derivative of a slice. -/
private def dlg (L : BandDetermination P) (σ : Bool) (i : Fin m) (u s : ℝ) : ℂ :=
  fderiv ℝ (L.logarithm i) (atHeight σ u s) (Complex.I * (lateralSign σ : ℂ))

private theorem scale_hasDerivAt (L : BandDetermination P) (σ : Bool) (i : Fin m) {u s : ℝ}
    (hz : atHeight σ u s ∈ L.domain) :
    HasDerivAt (fun t => L.scale i (atHeight σ u t))
      (Complex.exp (lg L σ i u s) * dlg L σ i u s) s :=
  (lg_hasDerivAt L σ i hz).cexp

/-- The derivative of the side barrier along a signed vertical line. -/
private theorem barrier_hasDerivAt (L : BandDetermination P) (σ : Bool) (j : Fin m) (w K : ℝ)
    {u s : ℝ} (hz : atHeight σ u s ∈ L.domain) (hslit : lg L σ j u s ∈ Complex.slitPlane) :
    HasDerivAt (fun t => (L.barrier j w K (atHeight σ u t)).re)
      ((Complex.exp (lg L σ j u s) * dlg L σ j u s).re -
        w * ∑ i ∈ Finset.univ.filter (j < ·),
          (Complex.exp (lg L σ i u s) * dlg L σ i u s).re -
        (margin L j K (atHeight σ u s) * dlg L σ j u s *
          (1 - (K : ℂ) / lg L σ j u s)).re) s := by
  have hZ := scale_hasDerivAt L σ j hz
  have hsum := HasDerivAt.fun_sum (u := Finset.univ.filter (j < ·))
    (A := fun i t => L.scale i (atHeight σ u t))
    (fun i _ => scale_hasDerivAt L σ i hz)
  have hlog : HasDerivAt (fun t => Complex.log (lg L σ j u t))
      (dlg L σ j u s / lg L σ j u s) s :=
    (lg_hasDerivAt L σ j hz).clog_real hslit
  have hE : HasDerivAt (fun t => Complex.exp ((K : ℂ) * Complex.log (lg L σ j u t)))
      (Complex.exp ((K : ℂ) * Complex.log (lg L σ j u s)) *
        ((K : ℂ) * (dlg L σ j u s / lg L σ j u s))) s :=
    (hlog.const_mul (K : ℂ)).cexp
  have hEne : Complex.exp ((K : ℂ) * Complex.log (lg L σ j u s)) ≠ 0 := Complex.exp_ne_zero _
  have hM := hZ.fun_div hE hEne
  have hB := (hZ.sub (hsum.const_mul (w : ℂ))).sub hM
  have hB' : HasDerivAt (fun t => L.barrier j w K (atHeight σ u t))
      (Complex.exp (lg L σ j u s) * dlg L σ j u s - (w : ℂ) * ∑ i ∈ Finset.univ.filter (j < ·),
          Complex.exp (lg L σ i u s) * dlg L σ i u s -
        (Complex.exp (lg L σ j u s) * dlg L σ j u s *
            Complex.exp ((K : ℂ) * Complex.log (lg L σ j u s)) -
          L.scale j (atHeight σ u s) * (Complex.exp ((K : ℂ) * Complex.log (lg L σ j u s)) *
            ((K : ℂ) * (dlg L σ j u s / lg L σ j u s)))) /
          Complex.exp ((K : ℂ) * Complex.log (lg L σ j u s)) ^ 2) s := by
    convert hB using 1
    funext t; rfl
  have hRe := HasFDerivAt.comp_hasDerivAt s Complex.reCLM.hasFDerivAt hB'
  convert hRe using 1
  have hL0 : lg L σ j u s ≠ 0 := Complex.slitPlane_ne_zero hslit
  · funext t; rfl
  · rw [Complex.reCLM_apply]
    have hQ : (Complex.exp (lg L σ j u s) * dlg L σ j u s *
          Complex.exp ((K : ℂ) * Complex.log (lg L σ j u s)) -
        L.scale j (atHeight σ u s) * (Complex.exp ((K : ℂ) * Complex.log (lg L σ j u s)) *
          ((K : ℂ) * (dlg L σ j u s / lg L σ j u s)))) /
        Complex.exp ((K : ℂ) * Complex.log (lg L σ j u s)) ^ 2 =
        margin L j K (atHeight σ u s) * dlg L σ j u s * (1 - (K : ℂ) / lg L σ j u s) := by
      rw [margin, show L.scale j (atHeight σ u s) = Complex.exp (lg L σ j u s) from rfl,
        show L.logarithm j (atHeight σ u s) = lg L σ j u s from rfl]
      field_simp
    rw [hQ, Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum]

/-- Real part of `exp L · L'` in terms of the signed phase. -/
private theorem re_exp_mul (L : BandDetermination P) (σ : Bool) (i : Fin m) (u s : ℝ) (d : ℂ) :
    (Complex.exp (lg L σ i u s) * d).re = Real.exp (rl L σ i u s) *
      (Real.cos (th L σ i u s) * d.re - Real.sin (th L σ i u s) * (lateralSign σ * d.im)) := by
  rw [lg_eq, Complex.exp_add, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_exp,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_assoc, Complex.re_ofReal_mul]
  congr 1
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.mul_im,
    Complex.ofReal_im, Complex.add_im, Complex.I_re, Complex.I_im]
  cases σ <;> simp [lateralSign, Real.cos_neg, Real.sin_neg] <;> ring

private theorem dlg_eq_smul (L : BandDetermination P) (σ : Bool) (i : Fin m) (u s : ℝ) :
    dlg L σ i u s = (lateralSign σ) • fderiv ℝ (L.logarithm i) (atHeight σ u s) Complex.I := by
  rw [dlg, show Complex.I * (lateralSign σ : ℂ) = (lateralSign σ) • Complex.I by
    rw [Complex.real_smul, mul_comm], map_smul]

/-- The signed imaginary part of the slice derivative is the phase speed. -/
private theorem signed_im_dlg (L : BandDetermination P) (σ : Bool) (i : Fin m) {u s : ℝ}
    (hz : atHeight σ u s ∈ L.domain) :
    lateralSign σ * (dlg L σ i u s).im =
      fderiv ℝ (fun w => (L.logarithm i w).im) (atHeight σ u s) Complex.I := by
  have hd := logarithm_differentiableAt L i hz
  have hg : HasFDerivAt (fun w => (L.logarithm i w).im)
      (Complex.imCLM.comp (fderiv ℝ (L.logarithm i) (atHeight σ u s))) (atHeight σ u s) :=
    Complex.imCLM.hasFDerivAt.comp _ hd.hasFDerivAt
  rw [hg.fderiv, dlg_eq_smul, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, ← mul_assoc, lateralSign_sq, one_mul]
  rfl

variable {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start} {C : ℝ} {Pw : ℕ} {w εmin u : ℝ}

private theorem norm_dlg_le (hR : Regime H C Pw w εmin u) (hC : H.constant ≤ C)
    (hP : H.polylogPower ≤ Pw) (hw : 4 ≤ width) (σ : Bool) {j i : Fin m} (hji : j ≤ i)
    {s : ℝ} (hs : |s| ≤ 2 / P.rate j u) :
    ‖dlg (D σ j) σ i u s‖ ≤ C * P.referenceLog i u * plg Pw (P.referenceLog i u) := by
  have hr := in_range hR hw hs
  have hmem := mem_det H σ j hR.start_lt hr
  rw [dlg, norm_deriv_lg (D σ j) σ i hmem]
  have h := H.vertical_jets σ j i 1 _ hji le_rfl (by norm_num)
    ((mem_angularRange_atHeight σ).2 ⟨hR.start_lt, hr⟩)
  simp only [atHeight_re, atHeight_im, realJet, Function.iterate_one] at h
  refine le_trans h ?_
  have hf : 1 ≤ P.referenceLog i u := by have := hR.f_ge i; linarith
  have h1 := plg_mono_pow (x := P.referenceLog i u) hP hf
  have h0 : 0 ≤ (1 + Real.log (P.referenceLog i u)) ^ H.polylogPower := by
    have := Real.log_nonneg hf; positivity
  apply mul_le_mul (mul_le_mul_of_nonneg_right hC (by linarith)) h1 h0
  have := H.constant_positive; nlinarith

private theorem signed_im_dlg_close (hR : Regime H C Pw w εmin u) (hw : 4 ≤ width) (σ : Bool)
    {j i : Fin m} (hji : j ≤ i) {s : ℝ} (hs : |s| ≤ 2 / P.rate j u) :
    |lateralSign σ * (dlg (D σ j) σ i u s).im - P.rate i u| ≤ H.error.value u * P.rate i u := by
  have hr := in_range hR hw hs
  have hmem := mem_det H σ j hR.start_lt hr
  rw [signed_im_dlg (D σ j) σ i hmem]
  have h := H.angular_speed σ j i _ hji ((mem_angularRange_atHeight σ).2 ⟨hR.start_lt, hr⟩)
  rwa [atHeight_re] at h

/-- `C f polylog f` is at most `f²/4000` in the regime. -/
private theorem M_le (hR : Regime H C Pw w εmin u) (hC : H.constant ≤ C) (hwt : 2 ≤ w)
    (hεh : εmin ≤ 1 / 2) (i : Fin m) :
    C * P.referenceLog i u * plg Pw (P.referenceLog i u) ≤ P.referenceLog i u ^ 2 / 4000 := by
  have hQ := (hR.big i).2.1
  have hf := hR.f_ge i
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Fin.pos i
  have hpl := one_le_plg (Pw := Pw) (show (1 : ℝ) ≤ P.referenceLog i u by linarith)
  have hCp : 0 ≤ C * plg Pw (P.referenceLog i u) := by nlinarith [H.constant_positive]
  have h2 : 2000 * (C * plg Pw (P.referenceLog i u)) ≤
      1000 * (m : ℝ) * w * (C * plg Pw (P.referenceLog i u)) := by
    have : (2000 : ℝ) ≤ 1000 * m * w := by nlinarith
    nlinarith
  have h3 : C * plg Pw (P.referenceLog i u) ≤ P.referenceLog i u / 4000 := by nlinarith
  nlinarith

private theorem rate_sq_ge (hR : Regime H C Pw w εmin u) (j : Fin m) :
    P.referenceLog j u ^ 2 ≤ 4 * P.rate j u ^ 2 := by
  have h := hR.rate_lower j; have := hR.f_ge j
  nlinarith

/-- The own term of the derivative is strongly negative near the vertical. -/
private theorem own_deriv_le (hR : Regime H C Pw w εmin u) (hC : H.constant ≤ C)
    (hP : H.polylogPower ≤ Pw) (hw : 4 ≤ width) (hwt : 2 ≤ w) {ε : ℝ} (hε2 : ε ≤ 1 / 2)
    (hεh : εmin ≤ 1 / 2) (σ : Bool) (j : Fin m) {s : ℝ} (hs : |s| ≤ 2 / P.rate j u)
    (hs0 : 0 ≤ s) (hθ : th (D σ j) σ j u s ≤ Real.pi / 2) (hε0 : 0 ≤ ε)
    (hcos : Real.cos (th (D σ j) σ j u s) ≤ ε / (2 * P.rate j u)) :
    (Complex.exp (lg (D σ j) σ j u s) * dlg (D σ j) σ j u s).re ≤
      -(19 / 20) * (Real.exp (P.referenceLog j u) * P.rate j u) := by
  rw [re_exp_mul]
  set θ := th (D σ j) σ j u s
  set d := dlg (D σ j) σ j u s
  have hΛ := hR.rate_pos' j
  have hθ0 := (later_phase hR hw σ (le_refl j) hs hs0).1
  have hc0 : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hθ
  have hΛ50 : 50 ≤ P.rate j u := by have := hR.rate_lower j; have := hR.f_ge j; linarith
  have hc1 : ε / (2 * P.rate j u) ≤ 1 / 10 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hsin := sin_near_vertical hθ0 hθ (by positivity) hcos hc1
  have hspeed := abs_le.1 (signed_im_dlg_close hR hw σ (le_refl j) hs)
  have he := hR.err
  have hsp : P.rate j u * (99 / 100) ≤ lateralSign σ * d.im := by
    nlinarith [hspeed.1, H.error.nonnegative u]
  have hM := norm_dlg_le hR hC hP hw σ (le_refl j) hs
  have hM2 := M_le hR hC hwt hεh j
  have hsq := rate_sq_ge hR j
  have hdre : d.re ≤ P.rate j u ^ 2 / 1000 := by
    have := Complex.re_le_norm d; nlinarith
  have hcd : Real.cos θ * d.re ≤ P.rate j u / 4000 := by
    rcases le_or_gt d.re 0 with h | h
    · nlinarith
    · calc Real.cos θ * d.re ≤ ε / (2 * P.rate j u) * (P.rate j u ^ 2 / 1000) :=
            mul_le_mul hcos hdre h.le (by positivity)
        _ = ε * P.rate j u / 2000 := by field_simp; ring
        _ ≤ P.rate j u / 4000 := by nlinarith
  have hin : Real.cos θ * d.re - Real.sin θ * (lateralSign σ * d.im) ≤
      -(97 / 100) * P.rate j u := by
    have : (99 / 100) * (P.rate j u * (99 / 100)) ≤ Real.sin θ * (lateralSign σ * d.im) :=
      mul_le_mul hsin hsp (by positivity) (by linarith [Real.sin_le_one θ])
    nlinarith
  have hρ := (rl_bounds hR hw σ (le_refl j) hs).1
  have hexp : Real.exp (P.referenceLog j u) * (49 / 50) ≤ Real.exp (rl (D σ j) σ j u s) := by
    calc Real.exp (P.referenceLog j u) * (49 / 50)
        ≤ Real.exp (P.referenceLog j u) * Real.exp (-H.error.value u) :=
          mul_le_mul_of_nonneg_left (exp_neg_err_ge hR) (Real.exp_pos _).le
      _ = Real.exp (P.referenceLog j u - H.error.value u) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := Real.exp_le_exp.2 hρ
  have hX := Real.exp_pos (P.referenceLog j u)
  have hneg : -(97 / 100) * P.rate j u ≤ 0 := by nlinarith
  calc Real.exp (rl (D σ j) σ j u s) * (Real.cos θ * d.re - Real.sin θ * (lateralSign σ * d.im))
      ≤ Real.exp (rl (D σ j) σ j u s) * (-(97 / 100) * P.rate j u) :=
        mul_le_mul_of_nonneg_left hin (Real.exp_pos _).le
    _ ≤ Real.exp (P.referenceLog j u) * (49 / 50) * (-(97 / 100) * P.rate j u) :=
        mul_le_mul_of_nonpos_right hexp hneg
    _ ≤ -(19 / 20) * (Real.exp (P.referenceLog j u) * P.rate j u) := by nlinarith

/-- Arithmetic core of the later-term derivative bound. -/
private theorem later_deriv_arith {w X Λ E c sn dre sim eG Cg gr M : ℝ} (hw : 0 ≤ w) (hΛ : 0 < Λ)
    (hX : 0 < X) (hc0 : 0 ≤ c) (hc : c ≤ (1 + 4 * Cg) / Λ) (hs0 : 0 ≤ sn) (hs1 : sn ≤ 1)
    (hsim0 : 0 ≤ sim) (hsim : sim ≤ Λ * (101 / 100)) (hdre : -(Λ ^ 2 / 1000) ≤ dre)
    (hE0 : 0 ≤ E) (hE : E ≤ X * eG * (51 / 50)) (hCg : 0 ≤ Cg) (heG : 0 ≤ eG)
    (hgr : eG * (1 + 4 * Cg) = gr / 2) (hM : 1 ≤ M) (hQ : w * gr ≤ 1 / (200 * M)) :
    -(X * Λ) / (300 * M) ≤ w * (E * (c * dre - sn * sim)) := by
  set Z := (1 + 4 * Cg) * Λ with hZ
  have hZ0 : Λ ≤ Z := le_mul_of_one_le_left hΛ.le (by linarith)
  have h1 : -(c * (Λ ^ 2 / 1000)) ≤ c * dre := by
    have := mul_le_mul_of_nonneg_left hdre hc0; rw [mul_neg] at this; exact this
  have h2 : sn * sim ≤ Λ * (101 / 100) := by
    calc sn * sim ≤ 1 * (Λ * (101 / 100)) := mul_le_mul hs1 hsim hsim0 (by norm_num)
      _ = Λ * (101 / 100) := one_mul _
  have h3 : c * (Λ ^ 2 / 1000) ≤ Z / 1000 := by
    calc c * (Λ ^ 2 / 1000) ≤ (1 + 4 * Cg) / Λ * (Λ ^ 2 / 1000) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = Z / 1000 := by rw [hZ]; field_simp
  have hin : -(Z * (102 / 100)) ≤ c * dre - sn * sim := by linarith
  have hZ1 : 0 ≤ Z * (102 / 100) := by linarith
  have hprod : -(X * eG * (51 / 50) * (Z * (102 / 100))) ≤ E * (c * dre - sn * sim) := by
    have h4 := mul_le_mul_of_nonneg_right hE hZ1
    have h5 := mul_le_mul_of_nonneg_left hin hE0
    rw [mul_neg] at h5
    linarith
  have heq : X * eG * (51 / 50) * (Z * (102 / 100)) =
      X * Λ * ((51 / 50) * (102 / 100) / 2) * gr := by
    have hg2 : gr = 2 * (eG * (1 + 4 * Cg)) := by linarith
    rw [hZ, hg2]; ring
  have hXΛ : 0 ≤ X * Λ * ((51 / 50) * (102 / 100) / 2) := by positivity
  have hfin : w * (X * eG * (51 / 50) * (Z * (102 / 100))) ≤ X * Λ / (300 * M) := by
    rw [heq]
    calc w * (X * Λ * ((51 / 50) * (102 / 100) / 2) * gr)
        = X * Λ * ((51 / 50) * (102 / 100) / 2) * (w * gr) := by ring
      _ ≤ X * Λ * ((51 / 50) * (102 / 100) / 2) * (1 / (200 * M)) :=
          mul_le_mul_of_nonneg_left hQ hXΛ
      _ ≤ X * Λ / (300 * M) := by
          rw [show X * Λ * ((51 / 50) * (102 / 100) / 2) * (1 / (200 * M)) =
            X * Λ * ((51 / 50) * (102 / 100) / 2 / 200) / M by field_simp,
            show X * Λ / (300 * M) = X * Λ * (1 / 300) / M by field_simp]
          apply div_le_div_of_nonneg_right _ (by linarith)
          apply mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  have h6 := mul_le_mul_of_nonneg_left hprod hw
  rw [mul_neg] at h6
  have : -(X * Λ) / (300 * M) = -(X * Λ / (300 * M)) := by ring
  rw [this]
  linarith

/-- A later term of the derivative is small against the own term. -/
private theorem later_deriv_ge (hR : Regime H C Pw w εmin u) (hC : H.constant ≤ C)
    (hP : H.polylogPower ≤ Pw) (hw : 4 ≤ width) (hwt : 2 ≤ w) {ε : ℝ} (hε2 : ε ≤ 1 / 2)
    (hεh : εmin ≤ 1 / 2) (hε0 : 0 ≤ ε) (σ : Bool) {j i : Fin m} (hji : j < i) {s : ℝ}
    (hs : |s| ≤ 2 / P.rate j u) (hs0 : 0 ≤ s) (hθ : th (D σ j) σ j u s ≤ Real.pi / 2)
    (hcos : Real.cos (th (D σ j) σ j u s) ≤ ε / (2 * P.rate j u)) :
    -(Real.exp (P.referenceLog j u) * P.rate j u) / (300 * m) ≤
      w * (Complex.exp (lg (D σ j) σ i u s) * dlg (D σ j) σ i u s).re := by
  rw [re_exp_mul]
  have hΛ := hR.rate_pos' j
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Fin.pos j
  obtain ⟨hθ0, hθ1⟩ := later_phase hR hw σ hji.le hs hs0
  have hc0 : 0 ≤ Real.cos (th (D σ j) σ i u s) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith)
  have hsin0 : 0 ≤ Real.sin (th (D σ j) σ i u s) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith)
  have hspeed := abs_le.1 (signed_im_dlg_close hR hw σ hji.le hs)
  have he := hR.err
  have he0 := H.error.nonnegative u
  have hΛi : P.rate i u ≤ P.rate j u := hR.rate_le hji.le
  have hΛi0 := hR.rate_pos' i
  have hei : H.error.value u * P.rate i u ≤ P.rate i u / 100 := by
    have := mul_le_mul_of_nonneg_right he hΛi0.le; linarith only [this]
  have hsp : lateralSign σ * (dlg (D σ j) σ i u s).im ≤ P.rate j u * (101 / 100) := by
    linarith only [hspeed.2, hei, hΛi]
  have hsp0 : 0 ≤ lateralSign σ * (dlg (D σ j) σ i u s).im := by
    linarith only [hspeed.1, hei, hΛi0]
  have hM := norm_dlg_le hR hC hP hw σ hji.le hs
  have hM2 := M_le hR hC hwt hεh i
  have hsq := rate_sq_ge hR j
  have hfij : P.referenceLog i u ≤ P.referenceLog j u := hR.ref_le hji.le
  have hfi := hR.f_ge i
  have hfsq : P.referenceLog i u ^ 2 ≤ P.referenceLog j u ^ 2 := by nlinarith
  have hdre : -(P.rate j u ^ 2 / 1000) ≤ (dlg (D σ j) σ i u s).re := by
    have := Complex.abs_re_le_norm (dlg (D σ j) σ i u s)
    have := neg_abs_le (dlg (D σ j) σ i u s).re
    linarith
  have hcu := later_cos_upper he0 (by linarith) hΛ hΛi hs
    (th_gap_close H σ (le_refl j) hji hR.start_lt (in_range hR hw hs))
  have hgu := hR.gap_rate_upper hC hP hji
  have hG10 := hR.gap_ge hji
  have hpl := one_le_plg (Pw := Pw)
    (show (1 : ℝ) ≤ P.referenceLog j u - P.referenceLog i u by linarith)
  have hgl := hR.gap_rate_lower hji
  have hCG : 0 ≤ C * (P.referenceLog j u - P.referenceLog i u) *
      plg Pw (P.referenceLog j u - P.referenceLog i u) := by nlinarith
  have hcos' : Real.cos (th (D σ j) σ i u s) ≤ (1 + 4 * (C * (P.referenceLog j u -
      P.referenceLog i u) * plg Pw (P.referenceLog j u - P.referenceLog i u))) / P.rate j u := by
    have h1 : 4 * (P.rate j u - P.rate i u) / P.rate j u ≤ 4 * (C * (P.referenceLog j u -
        P.referenceLog i u) * plg Pw (P.referenceLog j u - P.referenceLog i u)) / P.rate j u :=
      div_le_div_of_nonneg_right (by linarith) hΛ.le
    have h2 : ε / (2 * P.rate j u) ≤ 1 / P.rate j u := by
      rw [div_le_div_iff₀ (by positivity) hΛ]; nlinarith
    rw [add_div]
    linarith
  have hρ := (rl_bounds hR hw σ hji.le hs).2
  have hexp : Real.exp (rl (D σ j) σ i u s) ≤ Real.exp (P.referenceLog j u) *
      Real.exp (-(P.referenceLog j u - P.referenceLog i u)) * (51 / 50) := by
    calc Real.exp (rl (D σ j) σ i u s) ≤ Real.exp (P.referenceLog i u + H.error.value u) :=
          Real.exp_le_exp.2 hρ
      _ = Real.exp (P.referenceLog j u) * Real.exp (-(P.referenceLog j u - P.referenceLog i u)) *
          Real.exp (H.error.value u) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_err_le hR)
            (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hQ := (hR.gap j i hji).2
  have hQ' : w * gapRatio C Pw (P.referenceLog j u - P.referenceLog i u) ≤ 1 / (200 * m) := by
    rw [le_div_iff₀ (by positivity)]
    have : w * gapRatio C Pw (P.referenceLog j u - P.referenceLog i u) * (200 * m) =
        2 * (100 * m * w * gapRatio C Pw (P.referenceLog j u - P.referenceLog i u)) := by ring
    rw [this]; linarith only [hQ, hεh]
  exact later_deriv_arith (by linarith) hΛ (Real.exp_pos _) hc0 hcos' hsin0
    (Real.sin_le_one _) hsp0 hsp hdre (Real.exp_pos _).le hexp hCG (Real.exp_pos _).le
    (by unfold gapRatio; ring) hm hQ'

/-- The margin term of the derivative is negligible. -/
private theorem margin_deriv_le (hR : Regime H C Pw w εmin u) (hC : H.constant ≤ C)
    (hP : H.polylogPower ≤ Pw) (hw : 4 ≤ width) (hwt : 2 ≤ w) (hεh : εmin ≤ 1 / 2)
    (σ : Bool) (j : Fin m) {K : ℝ} (hK2 : 2 ≤ K) (hK4 : K ≤ 4) {s : ℝ}
    (hs : |s| ≤ 2 / P.rate j u) :
    |(margin (D σ j) j K (atHeight σ u s) * dlg (D σ j) σ j u s *
      (1 - (K : ℂ) / lg (D σ j) σ j u s)).re| ≤
        Real.exp (P.referenceLog j u) * P.rate j u / 1000 := by
  have hn := norm_margin hR hw σ j hK2 hs
  have hM := norm_dlg_le hR hC hP hw σ (le_refl j) hs
  have hM2 := M_le hR hC hwt hεh j
  have hρ := rl_ge hR hw σ j hs
  obtain ⟨hρ1, hρ2⟩ := rl_bounds hR hw σ (le_refl j) hs
  have hf := hR.f_ge j
  have he := hR.err
  have hΛ50 : 50 ≤ P.rate j u := by have := hR.rate_lower j; linarith
  set L := lg (D σ j) σ j u s with hL
  have hLre : L.re = rl (D σ j) σ j u s := rfl
  have hLn : 99 ≤ ‖L‖ := le_trans (by rw [← hLre] at hρ; exact hρ) (Complex.re_le_norm L)
  have hK : ‖1 - (K : ℂ) / L‖ ≤ 21 / 20 := by
    calc ‖1 - (K : ℂ) / L‖ ≤ ‖(1 : ℂ)‖ + ‖(K : ℂ) / L‖ := norm_sub_le _ _
      _ = 1 + K / ‖L‖ := by
          rw [norm_one, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      _ ≤ 21 / 20 := by
          have : K / ‖L‖ ≤ 4 / 99 := div_le_div₀ (by norm_num) hK4 (by norm_num) hLn
          linarith
  set ρ := rl (D σ j) σ j u s
  set f := P.referenceLog j u
  have hexp : Real.exp ρ ≤ Real.exp f * (51 / 50) := by
    calc Real.exp ρ ≤ Real.exp (f + H.error.value u) := Real.exp_le_exp.2 hρ2
      _ = Real.exp f * Real.exp (H.error.value u) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_err_le hR) (Real.exp_pos _).le
  have hρf : f * (99 / 100) ≤ ρ := by linarith
  have hρsq : (f * (99 / 100)) ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (by positivity) hρf 2
  have hX := Real.exp_pos f
  have h1 : ‖margin (D σ j) j K (atHeight σ u s) * dlg (D σ j) σ j u s * (1 - (K : ℂ) / L)‖ ≤
      Real.exp ρ / ρ ^ 2 * (f ^ 2 / 4000) * (21 / 20) := by
    rw [norm_mul, norm_mul]
    apply mul_le_mul (mul_le_mul hn (hM.trans hM2) (norm_nonneg _) (by positivity)) hK
      (norm_nonneg _) (by positivity)
  have h2 : Real.exp ρ / ρ ^ 2 * (f ^ 2 / 4000) * (21 / 20) ≤ Real.exp f / 3000 := by
    have hρ0 : 0 < ρ ^ 2 := by positivity
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hρ0 (by norm_num)]
    have := mul_le_mul hexp (le_refl (f ^ 2 / 4000 * (21 / 20))) (by positivity) (by positivity)
    have h3 : Real.exp f * (51 / 50) * (f ^ 2 / 4000 * (21 / 20)) * 3000 ≤
        Real.exp f * ((f * (99 / 100)) ^ 2) := by
      have : (51 / 50 : ℝ) * (1 / 4000 * (21 / 20)) * 3000 ≤ (99 / 100) ^ 2 := by norm_num
      have hf2 : 0 ≤ Real.exp f * f ^ 2 := by positivity
      calc Real.exp f * (51 / 50) * (f ^ 2 / 4000 * (21 / 20)) * 3000
          = Real.exp f * f ^ 2 * ((51 / 50 : ℝ) * (1 / 4000 * (21 / 20)) * 3000) := by ring
        _ ≤ Real.exp f * f ^ 2 * ((99 / 100) ^ 2) := mul_le_mul_of_nonneg_left this hf2
        _ = Real.exp f * ((f * (99 / 100)) ^ 2) := by ring
    have h4 : Real.exp f * ((f * (99 / 100)) ^ 2) ≤ Real.exp f * ρ ^ 2 :=
      mul_le_mul_of_nonneg_left hρsq hX.le
    calc Real.exp ρ * (f ^ 2 / 4000) * (21 / 20) * 3000
        = Real.exp ρ * (f ^ 2 / 4000 * (21 / 20)) * 3000 := by ring
      _ ≤ Real.exp f * (51 / 50) * (f ^ 2 / 4000 * (21 / 20)) * 3000 := by
          apply mul_le_mul_of_nonneg_right this (by norm_num)
      _ ≤ Real.exp f * ρ ^ 2 := h3.trans h4
  have h3 : Real.exp f / 3000 ≤ Real.exp f * P.rate j u / 1000 := by
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith
  exact (Complex.abs_re_le_norm _).trans (h1.trans (h2.trans h3))

/-- The side barrier is strictly decreasing near the vertical direction. -/
private theorem barrier_deriv_neg (hR : Regime H C Pw w εmin u) (hC : H.constant ≤ C)
    (hP : H.polylogPower ≤ Pw) (hw : 4 ≤ width) (hwt : 2 ≤ w) {ε : ℝ} (hε2 : ε ≤ 1 / 2)
    (hεh : εmin ≤ 1 / 2) (hε0 : 0 ≤ ε) (σ : Bool) (j : Fin m) {K : ℝ} (hK2 : 2 ≤ K)
    (hK4 : K ≤ 4) {s : ℝ} (hs : |s| ≤ 2 / P.rate j u) (hs0 : 0 ≤ s)
    (hθ : th (D σ j) σ j u s ≤ Real.pi / 2)
    (hcos : Real.cos (th (D σ j) σ j u s) ≤ ε / (2 * P.rate j u)) :
    ∃ d, HasDerivAt (fun t => ((D σ j).barrier j w K (atHeight σ u t)).re) d s ∧ d < 0 := by
  have hr := in_range hR hw hs
  have hmem := mem_det H σ j hR.start_lt hr
  have hslit : lg (D σ j) σ j u s ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left
    have := rl_ge hR hw σ j hs; rw [rl] at this; linarith
  refine ⟨_, barrier_hasDerivAt (D σ j) σ j w K hmem hslit, ?_⟩
  have hown := own_deriv_le hR hC hP hw hwt hε2 hεh σ j hs hs0 hθ hε0 hcos
  have hmar := abs_le.1 (margin_deriv_le hR hC hP hw hwt hεh σ j hK2 hK4 hs)
  have hm : (0 : ℝ) < m := by exact_mod_cast Fin.pos j
  set X := Real.exp (P.referenceLog j u) * P.rate j u with hX
  have hX0 : 0 < X := by rw [hX]; exact mul_pos (Real.exp_pos _) (hR.rate_pos' j)
  have hsum : -(X / 300) ≤ w * ∑ i ∈ Finset.univ.filter (j < ·),
      (Complex.exp (lg (D σ j) σ i u s) * dlg (D σ j) σ i u s).re := by
    rw [Finset.mul_sum]
    calc -(X / 300) ≤ ((Finset.univ.filter (j < ·)).card : ℝ) * (-X / (300 * m)) := by
          have hc := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (j < ·)
          rw [Finset.card_univ, Fintype.card_fin] at hc
          have hc' : ((Finset.univ.filter (j < ·)).card : ℝ) ≤ m := by exact_mod_cast hc
          have : -X / (300 * m) ≤ 0 := by
            apply div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
          calc -(X / 300) = (m : ℝ) * (-X / (300 * m)) := by field_simp
            _ ≤ _ := mul_le_mul_of_nonpos_right hc' this
      _ = ∑ _i ∈ Finset.univ.filter (j < ·), -X / (300 * m) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          apply Finset.sum_le_sum
          intro i hi
          have := later_deriv_ge hR hC hP hw hwt hε2 hεh hε0 σ (Finset.mem_filter.1 hi).2 hs hs0
            hθ hcos
          rwa [← hX] at this
  linarith

/-- Strict decrease of the barrier on a window near the vertical direction. -/
private theorem barrier_strictAntiOn (hR : Regime H C Pw w εmin u) (hC : H.constant ≤ C)
    (hP : H.polylogPower ≤ Pw) (hw : 4 ≤ width) (hwt : 2 ≤ w) {ε : ℝ} (hε2 : ε ≤ 1 / 2)
    (hεh : εmin ≤ 1 / 2) (hε0 : 0 ≤ ε) (σ : Bool) (j : Fin m) {K : ℝ} (hK2 : 2 ≤ K)
    (hK4 : K ≤ 4) {a b : ℝ} (hwin : ∀ t ∈ Set.Icc a b, |t| ≤ 2 / P.rate j u ∧ 0 ≤ t ∧
      th (D σ j) σ j u t ≤ Real.pi / 2 ∧
      Real.cos (th (D σ j) σ j u t) ≤ ε / (2 * P.rate j u)) :
    StrictAntiOn (fun t => ((D σ j).barrier j w K (atHeight σ u t)).re) (Set.Icc a b) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc a b)
  · intro t ht
    obtain ⟨h1, h2, h3, h4⟩ := hwin t ht
    obtain ⟨d, hd, _⟩ := barrier_deriv_neg hR hC hP hw hwt hε2 hεh hε0 σ j hK2 hK4 h1 h2 h3 h4
    exact hd.continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    obtain ⟨h1, h2, h3, h4⟩ := hwin t (Set.Ioo_subset_Icc_self ht)
    obtain ⟨d, hd, hneg⟩ := barrier_deriv_neg hR hC hP hw hwt hε2 hεh hε0 σ j hK2 hK4 h1 h2 h3 h4
    rw [hd.deriv]; exact hneg

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}

/-- Standing data and hypotheses of the contour construction for one request. -/
private structure Setup (H : PathEstimates P D N width start) where
  C : ℝ
  Pw : ℕ
  w : ℝ
  K : ℝ
  ε : Fin m → ℝ
  εmin : ℝ
  S0 : ℝ
  hC : H.constant ≤ C
  hP : H.polylogPower ≤ Pw
  hw : 4 ≤ width
  hwt : 2 ≤ w
  hK2 : 2 ≤ K
  hK4 : K ≤ 4
  hεmin : 0 < εmin
  hεh : εmin ≤ 1 / 2
  hε : ∀ j, εmin ≤ ε j ∧ ε j ≤ 1 / 2
  hS0 : start ≤ S0
  regime : ∀ u, S0 < u → Regime H C Pw w εmin u

private theorem barrier_re_continuousAt₂ (L : BandDetermination P) (σ : Bool) (j : Fin m) (A K : ℝ)
    {u s : ℝ} (hz : atHeight σ u s ∈ L.domain) (hslit : lg L σ j u s ∈ Complex.slitPlane) :
    ContinuousAt (fun p : ℝ × ℝ => (L.barrier j A K (atHeight σ p.1 p.2)).re) (u, s) := by
  have hl : ∀ i, ContinuousAt (fun p : ℝ × ℝ => L.logarithm i (atHeight σ p.1 p.2)) (u, s) :=
    fun i => lg_continuousAt₂ L σ i hz
  have hZ : ∀ i, ContinuousAt (fun p : ℝ × ℝ => L.scale i (atHeight σ p.1 p.2)) (u, s) :=
    fun i => Complex.continuous_exp.continuousAt.comp (hl i)
  have hsum : ContinuousAt (fun p : ℝ × ℝ => ∑ i ∈ Finset.univ.filter (j < ·),
      L.scale i (atHeight σ p.1 p.2)) (u, s) :=
    tendsto_finsetSum _ (fun i _ => hZ i)
  have hlog : ContinuousAt (fun p : ℝ × ℝ => Complex.log (L.logarithm j (atHeight σ p.1 p.2)))
      (u, s) := (hl j).clog hslit
  have hE : ContinuousAt (fun p : ℝ × ℝ =>
      Complex.exp ((K : ℂ) * Complex.log (L.logarithm j (atHeight σ p.1 p.2)))) (u, s) :=
    Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul hlog)
  have hB : ContinuousAt (fun p : ℝ × ℝ => L.barrier j A K (atHeight σ p.1 p.2)) (u, s) := by
    unfold BandDetermination.barrier
    exact ((hZ j).sub (continuousAt_const.mul hsum)).sub
      ((hZ j).div hE (Complex.exp_ne_zero _))
  exact Complex.continuous_re.continuousAt.comp hB

private theorem refLog_continuous (P : FreePath F) (j : Fin m) : Continuous (P.referenceLog j) :=
  ContDiff.continuous (P.referenceLog_smooth j)

namespace Setup

variable {H : PathEstimates P D N width start} (T : Setup H)

private theorem reg {u : ℝ} (hu : T.S0 < u) : Regime H T.C T.Pw T.w T.εmin u := T.regime u hu

private theorem start_lt {u : ℝ} (hu : T.S0 < u) : start < u := (T.reg hu).start_lt

private theorem ε_pos (j : Fin m) : 0 < T.ε j := lt_of_lt_of_le T.hεmin (T.hε j).1

/-- The four phase levels of a band: good contour, end of the positive region, start
of the vertical zone, upper boundary. -/
private def level (j : Fin m) : Fin 4 → ℝ → ℝ
  | 0 => fun u => T.ε j / P.rate j u
  | 1 => fun u => T.ε j / (2 * P.rate j u)
  | 2 => fun u => 1 / (32 * P.referenceLog j u ^ (T.K + 1))
  | 3 => fun u => 1 / (64 * P.referenceLog j u ^ (T.K + 1))

private theorem level_continuousOn (j : Fin m) (l : Fin 4) :
    ContinuousOn (T.level j l) (Ioi T.S0) := by
  have hΛ : ∀ u ∈ Ioi T.S0, P.rate j u ≠ 0 := fun u hu => ((T.reg hu).rate_pos' j).ne'
  have hf : ∀ u ∈ Ioi T.S0, 0 < P.referenceLog j u := fun u hu => by
    have := (T.reg hu).f_ge j; linarith
  have hrc := (rate_continuous P j).continuousOn (s := Ioi T.S0)
  have hfc := (refLog_continuous P j).continuousOn (s := Ioi T.S0)
  have hpow : ContinuousOn (fun u => P.referenceLog j u ^ (T.K + 1)) (Ioi T.S0) :=
    hfc.rpow_const (fun u hu => Or.inl (hf u hu).ne')
  fin_cases l
  · exact continuousOn_const.div hrc hΛ
  · exact continuousOn_const.div (continuousOn_const.mul hrc) (fun u hu => by
      have := hΛ u hu; positivity)
  · exact continuousOn_const.div (continuousOn_const.mul hpow) (fun u hu => by
      have := Real.rpow_pos_of_pos (hf u hu) (T.K + 1); positivity)
  · exact continuousOn_const.div (continuousOn_const.mul hpow) (fun u hu => by
      have := Real.rpow_pos_of_pos (hf u hu) (T.K + 1); positivity)

/-- `f^(K+1)` is at least `f^3`. -/
private theorem fpow_ge {u : ℝ} (hu : T.S0 < u) (j : Fin m) :
    P.referenceLog j u ^ (3 : ℝ) ≤ P.referenceLog j u ^ (T.K + 1) :=
  Real.rpow_le_rpow_of_exponent_le (by have := (T.reg hu).f_ge j; linarith)
    (by linarith [T.hK2])

private theorem fpow_pos {u : ℝ} (hu : T.S0 < u) (j : Fin m) :
    0 < P.referenceLog j u ^ (T.K + 1) :=
  Real.rpow_pos_of_pos (by have := (T.reg hu).f_ge j; linarith) _

/-- The rate is at most `ε f² / 2000`. -/
private theorem rate_le_sq {u : ℝ} (hu : T.S0 < u) (j : Fin m) :
    P.rate j u ≤ T.ε j * P.referenceLog j u ^ 2 / 2000 := by
  have hR := T.reg hu
  have hΛ := hR.rate_upper T.hC T.hP j
  have hQ := (hR.big j).2.1
  have hf := hR.f_ge j
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Fin.pos j
  have hpl := one_le_plg (Pw := T.Pw) (show (1 : ℝ) ≤ P.referenceLog j u by linarith)
  have hCp : 0 ≤ T.C * plg T.Pw (P.referenceLog j u) := by
    have := H.constant_positive; have := T.hC; nlinarith
  have hwt := T.hwt
  have h2 : 2000 * (T.C * plg T.Pw (P.referenceLog j u)) ≤
      1000 * (m : ℝ) * T.w * (T.C * plg T.Pw (P.referenceLog j u)) := by
    have : (2000 : ℝ) ≤ 1000 * m * T.w := by nlinarith
    nlinarith
  have h1 : T.C * plg T.Pw (P.referenceLog j u) ≤ T.ε j * P.referenceLog j u / 2000 := by
    have := (T.hε j).1
    nlinarith
  calc P.rate j u ≤ T.C * P.referenceLog j u * plg T.Pw (P.referenceLog j u) := hΛ
    _ = P.referenceLog j u * (T.C * plg T.Pw (P.referenceLog j u)) := by ring
    _ ≤ P.referenceLog j u * (T.ε j * P.referenceLog j u / 2000) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = T.ε j * P.referenceLog j u ^ 2 / 2000 := by ring

private theorem rate_ge_50 {u : ℝ} (hu : T.S0 < u) (j : Fin m) : 50 ≤ P.rate j u := by
  have := (T.reg hu).rate_lower j; have := (T.reg hu).f_ge j; linarith

/-- The levels are strictly ordered and lie in `(0, 1/100]`. -/
private theorem level_bounds {u : ℝ} (hu : T.S0 < u) (j : Fin m) :
    0 < T.level j 3 u ∧ T.level j 3 u < T.level j 2 u ∧ T.level j 2 u < T.level j 1 u ∧
      T.level j 1 u < T.level j 0 u ∧ T.level j 0 u ≤ 1 / 100 := by
  have hΛ := T.rate_ge_50 hu j
  have hε := T.ε_pos j
  have hεh := (T.hε j).2
  have hp := T.fpow_pos hu j
  have hp3 := T.fpow_ge hu j
  have hf := (T.reg hu).f_ge j
  simp only [level]
  refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · -- `2Λ < 32 ε f^(K+1)`
    have hsq := T.rate_le_sq hu j
    have hf3 : P.referenceLog j u ^ (3 : ℝ) = P.referenceLog j u ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hf3] at hp3
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : P.referenceLog j u ^ 2 ≤ P.referenceLog j u ^ 3 := by
      have : (0:ℝ) ≤ P.referenceLog j u ^ 2 := by positivity
      nlinarith
    nlinarith
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith

private theorem level_pos {u : ℝ} (hu : T.S0 < u) (j : Fin m) (l : Fin 4) : 0 < T.level j l u := by
  obtain ⟨h3, h32, h21, h10, -⟩ := T.level_bounds hu j
  fin_cases l <;> simp <;> linarith

private theorem level_le {u : ℝ} (hu : T.S0 < u) (j : Fin m) (l : Fin 4) : T.level j l u ≤ 1 / 100 := by
  obtain ⟨h3, h32, h21, h10, h0⟩ := T.level_bounds hu j
  fin_cases l <;> simp <;> linarith

/-- Each phase level is reached on a continuous curve. -/
private theorem exists_levelRoot (σ : Bool) (j : Fin m) (l : Fin 4) :
    ∃ r : ℝ → ℝ, ContinuousOn r (Ioi T.S0) ∧ ∀ u, T.S0 < u →
      0 < r u ∧ r u < 2 / P.rate j u ∧
        th (D σ j) σ j u (r u) = Real.arccos (T.level j l u) := by
  apply phase_root H T.hw σ j T.hS0 (fun u hu => by have := (T.reg hu).err; linarith)
    (Real.continuous_arccos.comp_continuousOn (T.level_continuousOn j l))
  intro u hu
  have h0 := T.level_pos hu j l
  have h1 := T.level_le hu j l
  exact ⟨Real.arccos_pos.2 (by linarith), Real.arccos_le_pi_div_two.2 h0.le⟩

/-- The level curves of the band phases. -/
private def lroot (σ : Bool) (j : Fin m) (l : Fin 4) : ℝ → ℝ := (T.exists_levelRoot σ j l).choose

private theorem lroot_cont (σ : Bool) (j : Fin m) (l : Fin 4) :
    ContinuousOn (T.lroot σ j l) (Ioi T.S0) :=
  (T.exists_levelRoot σ j l).choose_spec.1

private theorem lroot_spec (σ : Bool) (j : Fin m) (l : Fin 4) {u : ℝ} (hu : T.S0 < u) :
    0 < T.lroot σ j l u ∧ T.lroot σ j l u < 2 / P.rate j u ∧
      th (D σ j) σ j u (T.lroot σ j l u) = Real.arccos (T.level j l u) :=
  (T.exists_levelRoot σ j l).choose_spec.2 u hu

/-- Heights within `2/Λ` lie in the broad range. -/
private theorem mem_Ioo_range {u : ℝ} (hu : T.S0 < u) (j : Fin m) {t : ℝ}
    (ht : |t| ≤ 2 / P.rate j u) :
    t ∈ Ioo (-(width / P.rate j u)) (width / P.rate j u) :=
  abs_lt.1 (in_range (T.reg hu) T.hw ht)

private theorem th_lt_iff {u : ℝ} (hu : T.S0 < u) (σ : Bool) {j i : Fin m} (hji : j ≤ i) {a b : ℝ}
    (ha : |a| ≤ 2 / P.rate j u) (hb : |b| ≤ 2 / P.rate j u) :
    th (D σ j) σ i u a < th (D σ j) σ i u b ↔ a < b :=
  (th_strictMonoOn H σ hji (T.start_lt hu) (by linarith [(T.reg hu).err])).lt_iff_lt
    (T.mem_Ioo_range hu j ha) (T.mem_Ioo_range hu j hb)

private theorem th_le_iff {u : ℝ} (hu : T.S0 < u) (σ : Bool) {j i : Fin m} (hji : j ≤ i) {a b : ℝ}
    (ha : |a| ≤ 2 / P.rate j u) (hb : |b| ≤ 2 / P.rate j u) :
    th (D σ j) σ i u a ≤ th (D σ j) σ i u b ↔ a ≤ b :=
  (th_strictMonoOn H σ hji (T.start_lt hu) (by linarith [(T.reg hu).err])).le_iff_le
    (T.mem_Ioo_range hu j ha) (T.mem_Ioo_range hu j hb)

private theorem abs_lroot_le (σ : Bool) (j : Fin m) (l : Fin 4) {u : ℝ} (hu : T.S0 < u) :
    |T.lroot σ j l u| ≤ 2 / P.rate j u := by
  obtain ⟨h0, h1, -⟩ := T.lroot_spec σ j l hu
  rw [abs_of_pos h0]; exact h1.le

private theorem arccos_level_lt {u : ℝ} (hu : T.S0 < u) (j : Fin m) {l l' : Fin 4} (h : l < l') :
    Real.arccos (T.level j l u) < Real.arccos (T.level j l' u) := by
  obtain ⟨h3, h32, h21, h10, h0⟩ := T.level_bounds hu j
  have hlt : T.level j l' u < T.level j l u := by
    fin_cases l <;> fin_cases l' <;> simp at h ⊢ <;> linarith
  exact Real.arccos_lt_arccos (by linarith [T.level_pos hu j l']) hlt
    (by linarith [T.level_le hu j l])

/-- The level curves are ordered. -/
private theorem lroot_lt (σ : Bool) (j : Fin m) {l l' : Fin 4} (h : l < l') {u : ℝ} (hu : T.S0 < u) :
    T.lroot σ j l u < T.lroot σ j l' u := by
  have := T.arccos_level_lt hu j h
  rw [← (T.lroot_spec σ j l hu).2.2, ← (T.lroot_spec σ j l' hu).2.2] at this
  exact (T.th_lt_iff hu σ (le_refl j) (T.abs_lroot_le σ j l hu) (T.abs_lroot_le σ j l' hu)).1 this

private theorem arccos_level_le_pi_div_two {u : ℝ} (hu : T.S0 < u) (j : Fin m) (l : Fin 4) :
    Real.arccos (T.level j l u) < Real.pi / 2 :=
  Real.arccos_lt_pi_div_two.2 (T.level_pos hu j l)

private theorem slit_of_range {u : ℝ} (hu : T.S0 < u) (σ : Bool) (j : Fin m) {t : ℝ}
    (ht : |t| ≤ 2 / P.rate j u) : lg (D σ j) σ j u t ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; left
  have := rl_ge (T.reg hu) T.hw σ j ht; rw [rl] at this; linarith

/-- On the window between the levels `ε/(2Λ)` and the vertical zone, the phase is near
`π/2` from below. -/
private theorem window_props (σ : Bool) (j : Fin m) {u : ℝ} (hu : T.S0 < u) {t : ℝ}
    (ht : t ∈ Icc (T.lroot σ j 1 u) (T.lroot σ j 2 u)) :
    |t| ≤ 2 / P.rate j u ∧ 0 ≤ t ∧ th (D σ j) σ j u t ≤ Real.pi / 2 ∧
      Real.cos (th (D σ j) σ j u t) ≤ T.ε j / (2 * P.rate j u) := by
  obtain ⟨h10, h11, h12⟩ := T.lroot_spec σ j 1 hu
  obtain ⟨h20, h21, h22⟩ := T.lroot_spec σ j 2 hu
  have ht0 : 0 ≤ t := le_trans h10.le ht.1
  have hta : |t| ≤ 2 / P.rate j u := by rw [abs_of_nonneg ht0]; exact le_trans ht.2 h21.le
  have hθ2 : th (D σ j) σ j u t ≤ Real.arccos (T.level j 2 u) := by
    rw [← h22]; exact (T.th_le_iff hu σ (le_refl j) hta (T.abs_lroot_le σ j 2 hu)).2 ht.2
  have hθ1 : Real.arccos (T.level j 1 u) ≤ th (D σ j) σ j u t := by
    rw [← h12]; exact (T.th_le_iff hu σ (le_refl j) (T.abs_lroot_le σ j 1 hu) hta).2 ht.1
  have hpi := T.arccos_level_le_pi_div_two hu j 2
  refine ⟨hta, ht0, by linarith, ?_⟩
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _)
    (by linarith [Real.pi_pos]) hθ1
  rw [Real.cos_arccos (by linarith [T.level_pos hu j 1]) (by linarith [T.level_le hu j 1])] at hc
  exact hc

/-- The side curve: the zero of the side barrier in the vertical window. -/
private theorem exists_side (σ : Bool) (j : Fin m) :
    ∃ r : ℝ → ℝ, ContinuousOn r (Ioi T.S0) ∧ ∀ u, T.S0 < u →
      T.lroot σ j 1 u < r u ∧ r u < T.lroot σ j 2 u ∧
        ((D σ j).barrier j T.w T.K (atHeight σ u (r u))).re = 0 := by
  obtain ⟨r, hr, hrc⟩ := continuous_root (S := T.S0) (lo := T.lroot σ j 1) (hi := T.lroot σ j 2)
    (F := fun u t => -((D σ j).barrier j T.w T.K (atHeight σ u t)).re)
    (fun u hu => T.lroot_lt σ j (by decide) hu) (T.lroot_cont σ j 1) (T.lroot_cont σ j 2)
    (by
      intro u t hu h1 h2
      have hw := T.window_props σ j hu ⟨h1, h2⟩
      have hmem := mem_det H σ j (T.start_lt hu) (in_range (T.reg hu) T.hw hw.1)
      exact (barrier_re_continuousAt₂ (D σ j) σ j T.w T.K hmem (T.slit_of_range hu σ j hw.1)).neg)
    (by
      intro u hu
      have hanti := barrier_strictAntiOn (T.reg hu) T.hC T.hP T.hw T.hwt (T.hε j).2 T.hεh
        (T.ε_pos j).le σ j T.hK2 T.hK4 (fun t ht => T.window_props σ j hu ht)
      intro a ha b hb hab
      simp only
      linarith [hanti ha hb hab])
    (by
      intro u hu
      left
      have hR := T.reg hu
      obtain ⟨h10, h11, h12⟩ := T.lroot_spec σ j 1 hu
      obtain ⟨h20, h21, h22⟩ := T.lroot_spec σ j 2 hu
      constructor
      · have hcos : T.ε j / (2 * P.rate j u) ≤ Real.cos (th (D σ j) σ j u (T.lroot σ j 1 u)) := by
          rw [h12, Real.cos_arccos (by linarith [T.level_pos hu j 1])
            (by linarith [T.level_le hu j 1])]
          simp [level]
        have := barrier_re_pos hR T.hC T.hP T.hw T.hwt (T.hε j).1 (T.hε j).2 T.hεmin σ j T.hK2
          (T.abs_lroot_le σ j 1 hu) hcos
        beta_reduce; linarith
      · have hcos : Real.cos (th (D σ j) σ j u (T.lroot σ j 2 u)) ≤
            1 / (32 * P.referenceLog j u ^ (T.K + 1)) := by
          rw [h22, Real.cos_arccos (by linarith [T.level_pos hu j 2])
            (by linarith [T.level_le hu j 2])]
          simp [level]
        have hθ : th (D σ j) σ j u (T.lroot σ j 2 u) ≤ Real.pi / 2 := by
          rw [h22]; exact (T.arccos_level_le_pi_div_two hu j 2).le
        have := barrier_re_neg hR T.hw σ j T.hK2 T.hK4 (by linarith [T.hwt])
          (T.abs_lroot_le σ j 2 hu) h20.le hθ hcos
        beta_reduce; linarith)
  exact ⟨r, hrc, fun u hu => ⟨(hr u hu).1.1, (hr u hu).1.2, by linarith [(hr u hu).2]⟩⟩

end Setup

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start} {C : ℝ} {Pw : ℕ} {w εmin u : ℝ}

/-- The phase moves at speed `Λ(1 ± e)` across the broad range. -/
private theorem th_diff_bounds (hR : Regime H C Pw w εmin u) (hw : 4 ≤ width) (σ : Bool)
    {j i : Fin m} (hji : j ≤ i) {a b : ℝ} (hab : a ≤ b) (ha : |a| ≤ 2 / P.rate j u)
    (hb : |b| ≤ 2 / P.rate j u) :
    (1 - H.error.value u) * P.rate i u * (b - a) ≤ th (D σ j) σ i u b - th (D σ j) σ i u a ∧
      th (D σ j) σ i u b - th (D σ j) σ i u a ≤ (1 + H.error.value u) * P.rate i u * (b - a) := by
  rcases hab.lt_or_eq with hab | hab
  · have hin : ∀ t ∈ Icc a b, |t| ≤ 2 / P.rate j u := fun t ht =>
      (abs_le_max_abs_abs ht.1 ht.2).trans (max_le ha hb)
    have hmem : ∀ t ∈ Icc a b, atHeight σ u t ∈ (D σ j).domain := fun t ht =>
      mem_det H σ j hR.start_lt (in_range hR hw (hin t ht))
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (th (D σ j) σ i u)
      (fun t => fderiv ℝ (fun w => ((D σ j).logarithm i w).im) (atHeight σ u t) Complex.I) hab
      (fun t ht => (th_hasDerivAt (D σ j) σ i (hmem t ht)).continuousAt.continuousWithinAt)
      (fun t ht => th_hasDerivAt (D σ j) σ i (hmem t (Ioo_subset_Icc_self ht)))
    have hsp := H.angular_speed σ j i _ hji
      ((mem_angularRange_atHeight σ).2 ⟨hR.start_lt, in_range hR hw (hin c (Ioo_subset_Icc_self hc))⟩)
    rw [atHeight_re, hceq] at hsp
    have hba : 0 < b - a := sub_pos.2 hab
    have h := abs_le.1 hsp
    rw [div_sub' hba.ne', abs_div, abs_of_pos hba, div_le_iff₀ hba] at hsp
    have h2 := abs_le.1 hsp
    constructor <;> nlinarith [h2.1, h2.2]
  · subst hab; simp

/-- Arithmetic of the later ratio on the owning fringe. -/
private theorem ratio_arith {X eH ZL ZI cl ci Δ Λj Λi Cc : ℝ} (hX : 0 < X) (heH : 0 ≤ eH)
    (hΛj : 0 < Λj) (hgap : 5 ≤ Λj - Λi) (hci : (61 / 100) * ((Λj - Λi) / Λj) ≤ ci)
    (hcl : cl ≤ ci + 4 * Δ / Λj) (hΔ : Δ ≤ Cc) (hΔ0 : 0 ≤ Δ)
    (hZL : ZL ≤ X * eH * (51 / 50) * cl) (hZI : X * (49 / 50) * ci ≤ ZI) :
    ZL ≤ 2 * eH * (1 + 4 * Cc) * ZI := by
  have hD : 0 < (Λj - Λi) / Λj := div_pos (by linarith) hΛj
  have hci0 : 0 < ci := lt_of_lt_of_le (by positivity) hci
  -- `4Δ/Λj ≤ (4Δ/5) · D ≤ 1.32 Δ ci`
  have h1 : 4 * Δ / Λj ≤ (4 * Δ / 5) * ((Λj - Λi) / Λj) := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hΛj]
    nlinarith
  have h2 : (4 * Δ / 5) * ((Λj - Λi) / Λj) ≤ (4 * Δ / 5) * (ci / (61 / 100)) :=
    mul_le_mul_of_nonneg_left (by rw [le_div_iff₀ (by norm_num)]; linarith) (by positivity)
  have h3 : cl ≤ ci * (1 + (400 / 305) * Δ) := by
    have : (4 * Δ / 5) * (ci / (61 / 100)) = ci * ((400 / 305) * Δ) := by ring
    nlinarith
  have hcc : ci * (1 + (400 / 305) * Δ) ≤ ci * (1 + 4 * Cc) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hci0.le
  have hXe : 0 ≤ X * eH * (51 / 50) := by positivity
  have h4 : ZL ≤ X * eH * (51 / 50) * (ci * (1 + 4 * Cc)) :=
    hZL.trans (mul_le_mul_of_nonneg_left (h3.trans hcc) hXe)
  have hC0 : 0 ≤ 1 + 4 * Cc := by linarith
  have h5 : X * eH * (51 / 50) * (ci * (1 + 4 * Cc)) ≤ 2 * eH * (1 + 4 * Cc) * ZI := by
    have := mul_le_mul_of_nonneg_left hZI (show (0 : ℝ) ≤ 2 * eH * (1 + 4 * Cc) by positivity)
    nlinarith [mul_nonneg (mul_nonneg hX.le heH) (mul_nonneg hci0.le hC0)]
  linarith

/-- Arithmetic of the later join cost on the collar. -/
private theorem join_arith {X eG ZI cj Λj Λi Cc ε : ℝ} (hX : 0 < X) (heG : 0 ≤ eG) (hΛj : 0 < Λj)
    (hε : ε ≤ 1 / 2) (hcj : cj ≤ (126 / 100) * ε / Λj) (hΛ : Λj - Λi ≤ Cc) (hΛ0 : 0 ≤ Λj - Λi)
    (hZ0 : 0 ≤ ZI) (hZ : ZI ≤ X * eG * (51 / 50) * (cj + 4 * (Λj - Λi) / Λj)) :
    |ZI| ≤ 2 * eG * (1 + 4 * Cc) * (X / Λj) := by
  rw [abs_of_nonneg hZ0]
  have h1 : cj + 4 * (Λj - Λi) / Λj ≤ ((126 / 100) * ε + 4 * Cc) / Λj := by
    rw [add_div]
    have : 4 * (Λj - Λi) / Λj ≤ 4 * Cc / Λj := div_le_div_of_nonneg_right (by linarith) hΛj.le
    linarith
  have hXe : 0 ≤ X * eG * (51 / 50) := by positivity
  have h2 := hZ.trans (mul_le_mul_of_nonneg_left h1 hXe)
  have h3 : X * eG * (51 / 50) * (((126 / 100) * ε + 4 * Cc) / Λj) ≤
      2 * eG * (1 + 4 * Cc) * (X / Λj) := by
    have hCc : 0 ≤ Cc := le_trans hΛ0 hΛ
    have e1 : X * eG * (51 / 50) * (((126 / 100) * ε + 4 * Cc) / Λj) =
        (X * eG * ((51 / 50) * ((126 / 100) * ε + 4 * Cc))) / Λj := by ring
    have e2 : 2 * eG * (1 + 4 * Cc) * (X / Λj) = (X * eG * (2 * (1 + 4 * Cc))) / Λj := by ring
    rw [e1, e2]
    apply div_le_div_of_nonneg_right _ hΛj.le
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hX.le heG)
    nlinarith
  linarith

namespace Setup

variable (T : Setup H)

/-- The good contour, the side curve and the upper boundary. -/
private def good (σ : Bool) (j : Fin m) : ℝ → ℝ := T.lroot σ j 0
private def upr (σ : Bool) (j : Fin m) : ℝ → ℝ := T.lroot σ j 3
private def side (σ : Bool) (j : Fin m) : ℝ → ℝ := (T.exists_side σ j).choose

/-- The geometry constant. -/
private def Cg : ℝ := T.C + width + 100

/-- Collar and side widths. -/
private def cw (j : Fin m) (u : ℝ) : ℝ := T.ε j / (4 * P.rate j u ^ 2)
private def sw (j : Fin m) (u : ℝ) : ℝ := 1 / (T.Cg * P.rate j u * (1 + P.referenceLog j u) ^ 8)

private theorem Cg_ge : 100 ≤ T.Cg ∧ T.C ≤ T.Cg ∧ width ≤ T.Cg := by
  have hC0 : 0 < T.C := lt_of_lt_of_le H.constant_positive T.hC
  have := T.hw
  unfold Cg; constructor <;> [linarith; constructor <;> linarith]

private theorem side_spec (σ : Bool) (j : Fin m) {u : ℝ} (hu : T.S0 < u) :
    T.lroot σ j 1 u < T.side σ j u ∧ T.side σ j u < T.lroot σ j 2 u ∧
      ((D σ j).barrier j T.w T.K (atHeight σ u (T.side σ j u))).re = 0 :=
  (T.exists_side σ j).choose_spec.2 u hu

private theorem side_cont (σ : Bool) (j : Fin m) : ContinuousOn (T.side σ j) (Ioi T.S0) :=
  (T.exists_side σ j).choose_spec.1

private theorem err_le {u : ℝ} (hu : T.S0 < u) : H.error.value u ≤ 1 / 100 := (T.reg hu).err

/-- The good contour lies between `1/Λ` and `2/Λ`. -/
private theorem good_bounds (σ : Bool) (j : Fin m) {u : ℝ} (hu : T.S0 < u) :
    1 / P.rate j u ≤ T.good σ j u ∧ T.good σ j u < 2 / P.rate j u := by
  obtain ⟨h0, h1, h2⟩ := T.lroot_spec σ j 0 hu
  refine ⟨?_, h1⟩
  have hb := (height_le_of_th H σ (le_refl j) (T.start_lt hu)
    (in_range (T.reg hu) T.hw (T.abs_lroot_le σ j 0 hu)) h0.le).2
  rw [h2] at hb
  have hl := (pi_div_two_sub_arccos (T.level_pos hu j 0).le (by linarith [T.level_le hu j 0])).2
  have hlev := T.level_le hu j 0
  have hpi : 3.14 < Real.pi := Real.pi_gt_d2
  have he := T.err_le hu
  have hΛ := (T.reg hu).rate_pos' j
  rw [div_le_iff₀ hΛ]
  have hpl : Real.pi / 2 * T.level j 0 u ≤ Real.pi / 2 * (1 / 100) :=
    mul_le_mul_of_nonneg_left hlev (by positivity)
  have : (3 / 2 : ℝ) ≤ Real.arccos (T.level j 0 u) := by linarith
  show 1 ≤ T.lroot σ j 0 u * P.rate j u
  have hgΛ : 0 ≤ T.lroot σ j 0 u * P.rate j u := by positivity
  have := mul_le_mul_of_nonneg_left (show 1 + H.error.value u ≤ 101 / 100 by linarith) hgΛ
  nlinarith

private theorem cw_pos (j : Fin m) {u : ℝ} (hu : T.S0 < u) : 0 < T.cw j u := by
  have := T.ε_pos j; have := (T.reg hu).rate_pos' j; unfold cw; positivity

private theorem cw_small (σ : Bool) (j : Fin m) {u : ℝ} (hu : T.S0 < u) :
    T.cw j u ≤ T.good σ j u / 100 := by
  have hg := (T.good_bounds σ j hu).1
  have hΛ := T.rate_ge_50 hu j
  have hε := (T.hε j).2
  have hε0 := T.ε_pos j
  unfold cw
  calc T.ε j / (4 * P.rate j u ^ 2) ≤ (1 / P.rate j u) / 100 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
        nlinarith
    _ ≤ T.good σ j u / 100 := by linarith

private theorem sw_pos (j : Fin m) {u : ℝ} (hu : T.S0 < u) : 0 < T.sw j u := by
  have := (T.reg hu).rate_pos' j; have := (T.reg hu).f_ge j; have := T.Cg_ge.1
  unfold sw; positivity

/-- Between the good contour and the level `ε/(2Λ)` there is room for collar and side
width. -/
private theorem v1_sub_good (σ : Bool) (j : Fin m) {u : ℝ} (hu : T.S0 < u) :
    T.good σ j u + T.cw j u + T.sw j u < T.lroot σ j 1 u := by
  have hR := T.reg hu
  have hlt := T.lroot_lt σ j (show (0 : Fin 4) < 1 by decide) hu
  have hd := (th_diff_bounds hR T.hw σ (le_refl j) hlt.le (T.abs_lroot_le σ j 0 hu)
    (T.abs_lroot_le σ j 1 hu)).2
  rw [(T.lroot_spec σ j 1 hu).2.2, (T.lroot_spec σ j 0 hu).2.2] at hd
  have hac := arccos_sub_arccos (T.level_pos hu j 1).le (T.level_bounds hu j).2.2.2.1.le
    (by linarith [T.level_le hu j 0])
  have hΛ := T.rate_ge_50 hu j
  have hε0 := T.ε_pos j
  have he := T.err_le hu
  have hlev : T.level j 0 u - T.level j 1 u = T.ε j / (2 * P.rate j u) := by
    simp only [level]; field_simp; ring
  rw [hlev] at hac
  -- `v1 - good ≥ ε / (2.02 Λ²)`
  have hgap : T.ε j / (2 * P.rate j u) ≤ (101 / 100) * P.rate j u *
      (T.lroot σ j 1 u - T.lroot σ j 0 u) := by
    have := mul_le_mul_of_nonneg_right (show 1 + H.error.value u ≤ 101 / 100 by linarith)
      (mul_nonneg (by linarith : (0:ℝ) ≤ P.rate j u) (sub_nonneg.2 hlt.le))
    nlinarith
  -- side width is at most `ε / (5 Λ²)`
  have hsw : T.sw j u ≤ T.ε j / (5 * P.rate j u ^ 2) := by
    have hsq := T.rate_le_sq hu j
    have hf := hR.f_ge j
    have hCg := T.Cg_ge.1
    have hf8 : P.referenceLog j u ^ 2 ≤ (1 + P.referenceLog j u) ^ 8 := by
      calc P.referenceLog j u ^ 2 ≤ (1 + P.referenceLog j u) ^ 2 :=
            pow_le_pow_left₀ (by linarith) (by linarith) 2
        _ ≤ (1 + P.referenceLog j u) ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    unfold sw
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 5 * P.rate j u ^ 2 ≤ T.ε j * P.rate j u * (P.referenceLog j u ^ 2 / 400) := by
      have := mul_le_mul_of_nonneg_left hsq (show (0:ℝ) ≤ 5 * P.rate j u by linarith)
      nlinarith
    have h2 : T.ε j * P.rate j u * (P.referenceLog j u ^ 2 / 400) ≤
        T.ε j * (T.Cg * P.rate j u * (1 + P.referenceLog j u) ^ 8) := by
      have : P.referenceLog j u ^ 2 / 400 ≤ T.Cg * (1 + P.referenceLog j u) ^ 8 := by nlinarith
      have := mul_le_mul_of_nonneg_left this (show (0:ℝ) ≤ T.ε j * P.rate j u by positivity)
      nlinarith
    linarith
  have hcw : T.cw j u = T.ε j / (4 * P.rate j u ^ 2) := rfl
  have key : T.ε j / (4 * P.rate j u ^ 2) + T.ε j / (5 * P.rate j u ^ 2) <
      T.lroot σ j 1 u - T.lroot σ j 0 u := by
    have hΛ0 : 0 < P.rate j u := by linarith
    have : T.ε j / (2 * P.rate j u) / ((101 / 100) * P.rate j u) ≤
        T.lroot σ j 1 u - T.lroot σ j 0 u := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h2 : T.ε j / (4 * P.rate j u ^ 2) + T.ε j / (5 * P.rate j u ^ 2) <
        T.ε j / (2 * P.rate j u) / ((101 / 100) * P.rate j u) := by
      field_simp
      nlinarith
    linarith
  unfold good
  linarith

/-- Beyond the vertical window there is room for the side width. -/
private theorem v2_add_sw (σ : Bool) (j : Fin m) {u : ℝ} (hu : T.S0 < u) :
    T.lroot σ j 2 u + T.sw j u < T.upr σ j u := by
  have hR := T.reg hu
  have hlt := T.lroot_lt σ j (show (2 : Fin 4) < 3 by decide) hu
  have hd := (th_diff_bounds hR T.hw σ (le_refl j) hlt.le (T.abs_lroot_le σ j 2 hu)
    (T.abs_lroot_le σ j 3 hu)).2
  rw [(T.lroot_spec σ j 3 hu).2.2, (T.lroot_spec σ j 2 hu).2.2] at hd
  have hac := arccos_sub_arccos (T.level_pos hu j 3).le (T.level_bounds hu j).2.1.le
    (by linarith [T.level_le hu j 2])
  have hΛ := T.rate_ge_50 hu j
  have he := T.err_le hu
  have hf := hR.f_ge j
  have hp := T.fpow_pos hu j
  set Fk := P.referenceLog j u ^ (T.K + 1) with hFk
  have hlev : T.level j 2 u - T.level j 3 u = 1 / (64 * Fk) := by
    simp only [level]; rw [← hFk]; field_simp; ring
  rw [hlev] at hac
  have hgap : 1 / (64 * Fk) ≤ (101 / 100) * P.rate j u * (T.lroot σ j 3 u - T.lroot σ j 2 u) := by
    have := mul_le_mul_of_nonneg_right (show 1 + H.error.value u ≤ 101 / 100 by linarith)
      (mul_nonneg (by linarith : (0:ℝ) ≤ P.rate j u) (sub_nonneg.2 hlt.le))
    nlinarith
  -- `f^(K+1) ≤ (1+f)^5`
  have hF5 : Fk ≤ (1 + P.referenceLog j u) ^ 5 := by
    have h1 : Fk ≤ P.referenceLog j u ^ (5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [T.hK4])
    have h2 : P.referenceLog j u ^ (5 : ℝ) = P.referenceLog j u ^ 5 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h2] at h1
    exact h1.trans (pow_le_pow_left₀ (by linarith) (by linarith) 5)
  have hCg := T.Cg_ge.1
  have hsw : T.sw j u ≤ 1 / (100 * P.rate j u * (1 + P.referenceLog j u) ^ 8) := by
    unfold sw
    apply one_div_le_one_div_of_le (by positivity)
    apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCg (by linarith)) (by positivity)
  have h58 : (1 + P.referenceLog j u) ^ 5 * 2 ≤ (1 + P.referenceLog j u) ^ 8 := by
    have h1 : (2 : ℝ) ≤ (1 + P.referenceLog j u) ^ 3 := by
      have : (1 : ℝ) ≤ 1 + P.referenceLog j u := by linarith
      have := le_self_pow₀ this (show (3 : ℕ) ≠ 0 by norm_num)
      linarith
    calc (1 + P.referenceLog j u) ^ 5 * 2 ≤ (1 + P.referenceLog j u) ^ 5 *
          (1 + P.referenceLog j u) ^ 3 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 + P.referenceLog j u) ^ 8 := by ring
  have hΛ0 : 0 < P.rate j u := by linarith
  have : T.lroot σ j 3 u - T.lroot σ j 2 u ≥ 1 / (64 * Fk) / ((101 / 100) * P.rate j u) := by
    rw [ge_iff_le, div_le_iff₀ (by positivity)]; linarith
  have h2 : 1 / (100 * P.rate j u * (1 + P.referenceLog j u) ^ 8) <
      1 / (64 * Fk) / ((101 / 100) * P.rate j u) := by
    rw [div_div, one_div_lt_one_div (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hF5 (show (0:ℝ) ≤ 64 * (101/100) * P.rate j u by positivity),
      mul_le_mul_of_nonneg_left h58 (show (0:ℝ) ≤ 50 * P.rate j u by positivity)]
  unfold upr
  linarith

/-- Points of a room: from `-good/4` up to the upper boundary. -/
private def InRoom (σ : Bool) (j : Fin m) (u t : ℝ) : Prop :=
  -(T.good σ j u / 4) ≤ t ∧ t < T.upr σ j u

private theorem InRoom.habs {σ : Bool} {j : Fin m} {u t : ℝ} (hu : T.S0 < u)
    (ht : T.InRoom σ j u t) : |t| ≤ 2 / P.rate j u := by
  have hg := T.good_bounds σ j hu
  have hup := T.lroot_spec σ j 3 hu
  have hg0 : 0 < T.good σ j u := lt_of_lt_of_le (by have := (T.reg hu).rate_pos' j; positivity)
    hg.1
  rw [abs_le]; constructor
  · linarith [ht.1]
  · have : T.upr σ j u < 2 / P.rate j u := hup.2.1
    linarith [ht.2]

/-- Below the upper boundary the own phase is below `arccos (1/(64 f^(K+1)))`. -/
private theorem InRoom.th_lt {σ : Bool} {j : Fin m} {u t : ℝ} (hu : T.S0 < u)
    (ht : T.InRoom σ j u t) : th (D σ j) σ j u t < Real.arccos (T.level j 3 u) := by
  rw [← (T.lroot_spec σ j 3 hu).2.2]
  exact (T.th_lt_iff hu σ (le_refl j) (ht.habs T hu) (T.abs_lroot_le σ j 3 hu)).2 ht.2

/-- For negative heights in a room all phases are small. -/
private theorem InRoom.abs_th_of_neg {σ : Bool} {j i : Fin m} (hji : j ≤ i) {u t : ℝ}
    (hu : T.S0 < u) (ht : T.InRoom σ j u t) (ht0 : t < 0) :
    |th (D σ j) σ i u t| ≤ 51 / 100 := by
  have hR := T.reg hu
  have hg := (T.good_bounds σ j hu).2
  have hc := abs_le.1 (th_close H σ hji (T.start_lt hu) (in_range hR T.hw (ht.habs T hu)))
  rw [abs_of_neg ht0] at hc
  have hΛi := hR.rate_le hji
  have hΛ0 := hR.rate_pos' i
  have hΛj := hR.rate_pos' j
  have he := T.err_le hu
  have he0 := H.error.nonnegative u
  -- `-t ≤ 1/(2Λj)`
  have ht1 : -t * P.rate j u ≤ 1 / 2 := by
    have : -t ≤ T.good σ j u / 4 := by linarith [ht.1]
    have h2 : T.good σ j u / 4 * P.rate j u < 1 / 2 := by
      have := mul_lt_mul_of_pos_right hg hΛj
      rw [div_mul_cancel₀ _ hΛj.ne'] at this; linarith
    nlinarith
  have ht2 : -t * P.rate i u ≤ 1 / 2 := by nlinarith
  rw [abs_le]; constructor <;> nlinarith

private theorem cos_ge_of_abs_le {x c : ℝ} (hx : |x| ≤ c) (hc : c ≤ 2) : 1 - c ^ 2 / 2 ≤ Real.cos x := by
  have h := Real.one_sub_sq_div_two_le_cos (x := x)
  have : x ^ 2 ≤ c ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  linarith

/-- The pure arithmetic of the retained buffer in the case of comparable rates. -/
private theorem retained_arith {f Y A : ℝ} (hf : 100 ≤ f) (hY : Y = A * f) (hY1 : 1 ≤ Y)
    (hA : 66 * A ^ 5 ≤ f ^ 3) :
    66 * Y ^ 5 ≤ (1 + f) ^ 8 := by
  have hA0 : 0 ≤ A := by
    by_contra h; push Not at h
    have : A * f < 0 := mul_neg_of_neg_of_pos h (by linarith)
    linarith
  rw [hY, mul_pow]
  have h1 : 66 * A ^ 5 * f ^ 5 ≤ f ^ 3 * f ^ 5 := mul_le_mul_of_nonneg_right hA (by positivity)
  have h2 : f ^ 3 * f ^ 5 = f ^ 8 := by ring
  have h3 : f ^ 8 ≤ (1 + f) ^ 8 := pow_le_pow_left₀ (by linarith) (by linarith) 8
  calc 66 * (A ^ 5 * f ^ 5) = 66 * A ^ 5 * f ^ 5 := by ring
    _ ≤ (1 + f) ^ 8 := by linarith

/-- Every retained node has a polynomial buffer throughout the room. -/
private theorem retained (σ : Bool) {j i : Fin m} (hji : j ≤ i) {u t : ℝ} (hu : T.S0 < u)
    (ht : T.InRoom σ j u t) :
    Real.exp (P.referenceLog i u) / (1 + P.referenceLog i u) ^ 8 ≤
      ((D σ j).scale i (atHeight σ u t)).re := by
  have hR := T.reg hu
  have hta := ht.habs T hu
  have he := T.err_le hu
  have he0 := H.error.nonnegative u
  have hfi := hR.f_ge i
  -- it suffices to bound the cosine
  suffices hc : 1 / (1 + P.referenceLog i u) ^ 8 * (50 / 49) ≤ Real.cos (th (D σ j) σ i u t) by
    rw [scale_re_eq]
    have hρ := (rl_bounds hR T.hw σ hji hta).1
    have hexp : Real.exp (P.referenceLog i u) * (49 / 50) ≤ Real.exp (rl (D σ j) σ i u t) := by
      calc Real.exp (P.referenceLog i u) * (49 / 50)
          ≤ Real.exp (P.referenceLog i u) * Real.exp (-H.error.value u) :=
            mul_le_mul_of_nonneg_left (exp_neg_err_ge hR) (Real.exp_pos _).le
        _ = Real.exp (P.referenceLog i u - H.error.value u) := by rw [← Real.exp_add]; ring_nf
        _ ≤ _ := Real.exp_le_exp.2 hρ
    have hc0 : 0 ≤ 1 / (1 + P.referenceLog i u) ^ 8 * (50 / 49) := by positivity
    calc Real.exp (P.referenceLog i u) / (1 + P.referenceLog i u) ^ 8
        = Real.exp (P.referenceLog i u) * (49 / 50) *
          (1 / (1 + P.referenceLog i u) ^ 8 * (50 / 49)) := by field_simp
      _ ≤ Real.exp (rl (D σ j) σ i u t) * Real.cos (th (D σ j) σ i u t) :=
          mul_le_mul hexp hc (by positivity) (Real.exp_pos _).le
  have hsmall : 1 / (1 + P.referenceLog i u) ^ 8 * (50 / 49) ≤ 1 / 100 := by
    have : (2 : ℝ) ^ 8 ≤ (1 + P.referenceLog i u) ^ 8 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 8
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  rcases lt_or_ge t 0 with ht0 | ht0
  · have := cos_ge_of_abs_le (ht.abs_th_of_neg T hji hu ht0) (by norm_num)
    linarith
  · obtain ⟨hθ0, hθ1⟩ := later_phase hR T.hw σ hji hta ht0
    have hθj := ht.th_lt T hu
    have hpi := T.arccos_level_le_pi_div_two hu j 3
    by_cases hΛ : P.rate i u ≤ P.rate j u / 2
    · -- the later phase is at most `1.01`
      have hc := abs_le.1 (th_close H σ hji (T.start_lt hu) (in_range hR T.hw hta))
      rw [abs_of_nonneg ht0] at hc
      have hΛj := hR.rate_pos' j
      have ht2 : t * P.rate j u ≤ 2 := by
        rw [abs_of_nonneg ht0] at hta
        rwa [le_div_iff₀ hΛj] at hta
      have hθ : |th (D σ j) σ i u t| ≤ 101 / 100 := by
        rw [abs_of_nonneg hθ0]
        have h1 : t * P.rate i u ≤ t * (P.rate j u / 2) := mul_le_mul_of_nonneg_left hΛ ht0
        have h2 : H.error.value u * t * P.rate i u ≤ (1 / 100) * (t * P.rate i u) := by
          have := mul_le_mul_of_nonneg_right he (mul_nonneg ht0 (hR.rate_pos' i).le)
          linarith
        have h3 : 0 ≤ t * P.rate i u := mul_nonneg ht0 (hR.rate_pos' i).le
        linarith [hc.2]
      have := cos_ge_of_abs_le hθ (by norm_num)
      linarith
    · push Not at hΛ
      have hcj : T.level j 3 u ≤ Real.cos (th (D σ j) σ i u t) := by
        have h1 : Real.cos (th (D σ j) σ j u t) ≤ Real.cos (th (D σ j) σ i u t) :=
          Real.cos_le_cos_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos]) hθ1
        have h2 : Real.cos (Real.arccos (T.level j 3 u)) ≤ Real.cos (th (D σ j) σ j u t) :=
          Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) hθj.le
        rw [Real.cos_arccos (by linarith [T.level_pos hu j 3]) (by linarith [T.level_le hu j 3])]
          at h2
        linarith
      -- `f_j ≤ Y := 4 C f_i polylog f_i`
      set Y := 4 * T.C * P.referenceLog i u * plg T.Pw (P.referenceLog i u) with hYdef
      have hfj : P.referenceLog j u ≤ Y := by
        have h1 := hR.rate_lower j
        have h2 := hR.rate_upper T.hC T.hP i
        rw [hYdef]; linarith
      have hfj100 := hR.f_ge j
      have hpowY : P.referenceLog j u ^ (T.K + 1) ≤ Y ^ 5 := by
        have h1 : P.referenceLog j u ^ (T.K + 1) ≤ Y ^ (T.K + 1) :=
          Real.rpow_le_rpow (by linarith) hfj (by linarith [T.hK2])
        have h2 : Y ^ (T.K + 1) ≤ Y ^ (5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [T.hK4])
        have h3 : Y ^ (5 : ℝ) = Y ^ 5 := by
          rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [h3] at h2
        linarith
      have hQ := (hR.big i).2.2
      have hYeq : Y = 4 * T.C * plg T.Pw (P.referenceLog i u) * P.referenceLog i u := by
        rw [hYdef]; ring
      have hY8 := retained_arith (Y := Y) (A := 4 * T.C * plg T.Pw (P.referenceLog i u)) hfi
        hYeq (by linarith) hQ
      have hlev : 1 / (1 + P.referenceLog i u) ^ 8 * (50 / 49) ≤ T.level j 3 u := by
        simp only [level]
        have hp := T.fpow_pos hu j
        rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith

private theorem side_lt_v2 (σ : Bool) (j : Fin m) {u : ℝ} (hu : T.S0 < u) :
    T.side σ j u < T.upr σ j u := by
  have := (T.side_spec σ j hu).2.1
  have := T.v2_add_sw σ j hu
  have := T.sw_pos j hu
  linarith

private theorem InRoom.th_ge {σ : Bool} {j : Fin m} {u t : ℝ} (hu : T.S0 < u)
    (ht : T.InRoom σ j u t) : -(51 / 100) ≤ th (D σ j) σ j u t := by
  rcases lt_or_ge t 0 with ht0 | ht0
  · exact (abs_le.1 (ht.abs_th_of_neg T (le_refl j) hu ht0)).1
  · have := (later_phase (T.reg hu) T.hw σ (le_refl j) (ht.habs T hu) ht0).1; linarith

private theorem InRoom.abs_th_le {σ : Bool} {j : Fin m} {u t : ℝ} (hu : T.S0 < u)
    (ht : T.InRoom σ j u t) : |th (D σ j) σ j u t| ≤ Real.pi / 2 := by
  have h1 := ht.th_ge T hu
  have h2 := ht.th_lt T hu
  have h3 := T.arccos_level_le_pi_div_two hu j 3
  rw [abs_le]; constructor <;> linarith [Real.pi_gt_three]

/-- The side barrier is positive strictly below the side. -/
private theorem inward_pos (σ : Bool) (j : Fin m) {u t : ℝ} (hu : T.S0 < u) (ht : T.InRoom σ j u t)
    (hts : t < T.side σ j u) :
    0 < ((D σ j).barrier j T.w T.K (atHeight σ u t)).re := by
  have hR := T.reg hu
  have hta := ht.habs T hu
  obtain ⟨hs1, hs2, hs0⟩ := T.side_spec σ j hu
  rcases le_or_gt t (T.lroot σ j 1 u) with h1 | h1
  · -- below the level `ε/(2Λ)`
    have hcos : T.ε j / (2 * P.rate j u) ≤ Real.cos (th (D σ j) σ j u t) := by
      have hlev1 : T.ε j / (2 * P.rate j u) = T.level j 1 u := rfl
      rcases lt_or_ge t 0 with ht0 | ht0
      · have := cos_ge_of_abs_le (ht.abs_th_of_neg T (le_refl j) hu ht0) (by norm_num)
        have := T.level_le hu j 1
        linarith
      · have hθ0 := (later_phase hR T.hw σ (le_refl j) hta ht0).1
        have hθ1 : th (D σ j) σ j u t ≤ Real.arccos (T.level j 1 u) := by
          rw [← (T.lroot_spec σ j 1 hu).2.2]
          exact (T.th_le_iff hu σ (le_refl j) hta (T.abs_lroot_le σ j 1 hu)).2 h1
        have hap := Real.arccos_le_pi (T.level j 1 u)
        have := Real.cos_le_cos_of_nonneg_of_le_pi hθ0 hap hθ1
        rw [Real.cos_arccos (by linarith [T.level_pos hu j 1]) (by linarith [T.level_le hu j 1])]
          at this
        rw [hlev1]; exact this
    exact barrier_re_pos hR T.hC T.hP T.hw T.hwt (T.hε j).1 (T.hε j).2 T.hεmin σ j T.hK2 hta hcos
  · -- in the window, by strict decrease
    have hanti := barrier_strictAntiOn hR T.hC T.hP T.hw T.hwt (T.hε j).2 T.hεh (T.ε_pos j).le
      σ j T.hK2 T.hK4 (fun t ht => T.window_props σ j hu ht)
    have := hanti ⟨h1.le, by linarith⟩ ⟨hs1.le, hs2.le⟩ hts
    simp only at this
    rw [hs0] at this; exact this

/-- At and below the side the own real part carries the buffer. -/
private theorem below_side_buffer (σ : Bool) (j : Fin m) {u t : ℝ} (hu : T.S0 < u)
    (ht : T.InRoom σ j u t) (hts : t ≤ T.side σ j u) :
    T.w * (∑ i ∈ Finset.univ.filter (j < ·), ((D σ j).scale i (atHeight σ u t)).re) +
        Real.exp (P.referenceLog j u) / (5 * P.referenceLog j u ^ (T.K + 1)) ≤
      ((D σ j).scale j (atHeight σ u t)).re := by
  have hB : 0 ≤ ((D σ j).barrier j T.w T.K (atHeight σ u t)).re := by
    rcases hts.lt_or_eq with h | h
    · exact (T.inward_pos σ j hu ht h).le
    · rw [h, (T.side_spec σ j hu).2.2]
  exact buffer_of_barrier_nonneg (T.reg hu) T.hw σ j T.hK2 T.hK4 (ht.habs T hu)
    (ht.abs_th_le T hu) hB

/-- The fringe starts after `0.98/Λ`. -/
private theorem fringe_start (σ : Bool) (j : Fin m) {u : ℝ} (hu : T.S0 < u) :
    (98 / 100) / P.rate j u ≤ T.good σ j u - T.cw j u := by
  have hg := (T.good_bounds σ j hu).1
  have hc := T.cw_small σ j hu
  have hΛ := (T.reg hu).rate_pos' j
  have hg2 := (T.good_bounds σ j hu).2
  have : T.good σ j u / 100 ≤ (2 / 100) / P.rate j u := by
    rw [div_div, le_div_iff₀ (by positivity)]
    have := mul_lt_mul_of_pos_right hg2 hΛ
    rw [div_mul_cancel₀ _ hΛ.ne'] at this
    nlinarith
  have h98 : (98 / 100) / P.rate j u = 1 / P.rate j u - (2 / 100) / P.rate j u := by ring
  linarith

/-- The later ratio on the owning fringe. -/
private theorem fringe_ratio (σ : Bool) {j i l : Fin m} (hji : j < i) (hil : i < l) {u t : ℝ}
    (hu : T.S0 < u) (ht1 : T.good σ j u - T.cw j u < t) (ht2 : t ≤ T.side σ j u) :
    ((D σ j).scale l (atHeight σ u t)).re ≤
      gapRatio T.C T.Pw (P.referenceLog i u - P.referenceLog l u) *
        ((D σ j).scale i (atHeight σ u t)).re := by
  have hR := T.reg hu
  have hfs := T.fringe_start σ j hu
  have hΛj := hR.rate_pos' j
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) (hfs.trans ht1.le)
  have hside := T.side_lt_v2 σ j hu
  have hup := (T.lroot_spec σ j 3 hu).2.1
  have hta : |t| ≤ 2 / P.rate j u := by
    rw [abs_of_pos ht0]; unfold upr at hside; linarith
  have hr := in_range hR T.hw hta
  have he := T.err_le hu
  have he0 := H.error.nonnegative u
  -- the own phase stays below `π/2`
  have hθj : th (D σ j) σ j u t ≤ Real.pi / 2 := by
    have hlt : t < T.upr σ j u := lt_of_le_of_lt ht2 hside
    have := (T.th_lt_iff hu σ (le_refl j) hta (T.abs_lroot_le σ j 3 hu)).2 hlt
    rw [(T.lroot_spec σ j 3 hu).2.2] at this
    linarith [T.arccos_level_le_pi_div_two hu j 3]
  -- lower bound for the cosine of `i`
  have hci := later_cos_lower (c := 98 / 100) he ht0.le (hfs.trans ht1.le) (hR.rate_pos' i).le
    (hR.rate_le hji.le) hθj (th_close H σ hji.le hR.start_lt hr)
    (th_gap_close H σ (le_refl j) hji hR.start_lt hr)
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hci' : (61 / 100) * ((P.rate j u - P.rate i u) / P.rate j u) ≤
      Real.cos (th (D σ j) σ i u t) := by
    refine le_trans ?_ hci
    have hD : 0 ≤ (P.rate j u - P.rate i u) / P.rate j u :=
      div_nonneg (by linarith [hR.rate_le hji.le]) hΛj.le
    have : (61 / 100 : ℝ) ≤ 2 / Real.pi * (98 / 100 * (99 / 100)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]; nlinarith
    nlinarith
  -- upper bound for the cosine of `l`
  have hcl := later_cos_upper he0 (by linarith) hΛj (hR.rate_le hil.le) hta
    (th_gap_close H σ hji.le hil hR.start_lt hr)
  obtain ⟨hθl0, hθl1⟩ := later_phase hR T.hw σ (hji.trans hil).le hta ht0.le
  have hcl0 : 0 ≤ Real.cos (th (D σ j) σ l u t) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  -- real parts
  have hZL : ((D σ j).scale l (atHeight σ u t)).re ≤ Real.exp (P.referenceLog i u) *
      Real.exp (-(P.referenceLog i u - P.referenceLog l u)) * (51 / 50) *
        Real.cos (th (D σ j) σ l u t) := by
    rw [scale_re_eq]
    apply mul_le_mul_of_nonneg_right _ hcl0
    have hρ := (rl_bounds hR T.hw σ (hji.trans hil).le hta).2
    calc Real.exp (rl (D σ j) σ l u t) ≤ Real.exp (P.referenceLog l u + H.error.value u) :=
          Real.exp_le_exp.2 hρ
      _ = Real.exp (P.referenceLog i u) * Real.exp (-(P.referenceLog i u - P.referenceLog l u)) *
          Real.exp (H.error.value u) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_err_le hR)
          (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hci0 : 0 ≤ Real.cos (th (D σ j) σ i u t) := by
    have hD : 0 ≤ (P.rate j u - P.rate i u) / P.rate j u :=
      div_nonneg (by linarith [hR.rate_le hji.le]) hΛj.le
    linarith
  have hZI : Real.exp (P.referenceLog i u) * (49 / 50) * Real.cos (th (D σ j) σ i u t) ≤
      ((D σ j).scale i (atHeight σ u t)).re := by
    rw [scale_re_eq]
    apply mul_le_mul_of_nonneg_right _ hci0
    have hρ := (rl_bounds hR T.hw σ hji.le hta).1
    calc Real.exp (P.referenceLog i u) * (49 / 50)
        ≤ Real.exp (P.referenceLog i u) * Real.exp (-H.error.value u) :=
          mul_le_mul_of_nonneg_left (exp_neg_err_ge hR) (Real.exp_pos _).le
      _ = Real.exp (P.referenceLog i u - H.error.value u) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := Real.exp_le_exp.2 hρ
  have hgap : 5 ≤ P.rate j u - P.rate i u := by
    have := hR.gap_rate_lower hji; have := hR.gap_ge hji; linarith
  have hΔ := hR.gap_rate_upper T.hC T.hP hil
  have hΔ0 : 0 ≤ P.rate i u - P.rate l u := by linarith [hR.rate_lt hil]
  have := ratio_arith (Real.exp_pos _) (Real.exp_pos _).le hΛj hgap hci' hcl hΔ hΔ0 hZL hZI
  unfold gapRatio
  calc ((D σ j).scale l (atHeight σ u t)).re ≤ _ := this
    _ = _ := by ring

/-- Points of the collar. -/
private theorem collar_props (σ : Bool) (j : Fin m) {u t : ℝ} (hu : T.S0 < u)
    (ht : |t - T.good σ j u| < T.cw j u) :
    0 < t ∧ t < T.lroot σ j 1 u ∧ |t| ≤ 2 / P.rate j u ∧
      th (D σ j) σ j u t ≤ Real.pi / 2 ∧
      Real.cos (th (D σ j) σ j u t) ≤ (126 / 100) * T.ε j / P.rate j u := by
  have hR := T.reg hu
  have hfs := T.fringe_start σ j hu
  have hv1 := T.v1_sub_good σ j hu
  have hsw := T.sw_pos j hu
  have hΛ := hR.rate_pos' j
  have ht' := abs_lt.1 ht
  have ht0 : 0 < t := by
    have : 0 < (98 / 100) / P.rate j u := by positivity
    linarith
  have ht1 : t < T.lroot σ j 1 u := by linarith
  have h1lt := (T.lroot_spec σ j 1 hu).2.1
  have hta : |t| ≤ 2 / P.rate j u := by rw [abs_of_pos ht0]; linarith
  have hg := T.good_bounds σ j hu
  have hga : |T.good σ j u| ≤ 2 / P.rate j u := T.abs_lroot_le σ j 0 hu
  have he := T.err_le hu
  -- `|θ(t) - θ(good)| ≤ 1.01 Λ |t - good|`
  have hdiff : |th (D σ j) σ j u t - th (D σ j) σ j u (T.good σ j u)| ≤
      (101 / 100) * P.rate j u * T.cw j u := by
    rcases le_total t (T.good σ j u) with h | h
    · have := th_diff_bounds hR T.hw σ (le_refl j) h hta hga
      rw [abs_sub_comm, abs_of_nonneg (by nlinarith [this.1, H.error.nonnegative u])]
      have hcw : T.good σ j u - t ≤ T.cw j u := by linarith
      have h1 : (1 + H.error.value u) * P.rate j u * (T.good σ j u - t) ≤
          (101 / 100) * P.rate j u * (T.good σ j u - t) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hΛ.le) (by linarith)
      have h2 : (101 / 100) * P.rate j u * (T.good σ j u - t) ≤ (101 / 100) * P.rate j u * T.cw j u :=
        mul_le_mul_of_nonneg_left hcw (by positivity)
      linarith [this.2]
    · have := th_diff_bounds hR T.hw σ (le_refl j) h hga hta
      rw [abs_of_nonneg (by nlinarith [this.1, H.error.nonnegative u])]
      have hcw : t - T.good σ j u ≤ T.cw j u := by linarith
      have h1 : (1 + H.error.value u) * P.rate j u * (t - T.good σ j u) ≤
          (101 / 100) * P.rate j u * (t - T.good σ j u) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hΛ.le) (by linarith)
      have h2 : (101 / 100) * P.rate j u * (t - T.good σ j u) ≤ (101 / 100) * P.rate j u * T.cw j u :=
        mul_le_mul_of_nonneg_left hcw (by positivity)
      linarith [this.2]
  have hθg : th (D σ j) σ j u (T.good σ j u) = Real.arccos (T.level j 0 u) :=
    (T.lroot_spec σ j 0 hu).2.2
  have hcosg : Real.cos (th (D σ j) σ j u (T.good σ j u)) = T.ε j / P.rate j u := by
    rw [hθg, Real.cos_arccos (by linarith [T.level_pos hu j 0]) (by linarith [T.level_le hu j 0])]
    rfl
  refine ⟨ht0, ht1, hta, ?_, ?_⟩
  · have := (T.th_lt_iff hu σ (le_refl j) hta (T.abs_lroot_le σ j 3 hu)).2
      (ht1.trans (T.lroot_lt σ j (show (1 : Fin 4) < 3 by decide) hu))
    rw [(T.lroot_spec σ j 3 hu).2.2] at this
    linarith [T.arccos_level_le_pi_div_two hu j 3]
  · have hc := cos_le_cos_add (th (D σ j) σ j u (T.good σ j u)) (th (D σ j) σ j u t)
    rw [hcosg, abs_sub_comm] at hc
    have hcw : (101 / 100) * P.rate j u * T.cw j u = (101 / 400) * T.ε j / P.rate j u := by
      unfold cw; field_simp; ring
    rw [hcw] at hdiff
    have : T.ε j / P.rate j u + (101 / 400) * T.ε j / P.rate j u ≤
        (126 / 100) * T.ε j / P.rate j u := by
      rw [← add_div, div_le_div_iff_of_pos_right hΛ]; nlinarith [T.ε_pos j]
    linarith

/-- The cost of the own scale on the collar. -/
private theorem good_cost (σ : Bool) (j : Fin m) {u t : ℝ} (hu : T.S0 < u)
    (ht : |t - T.good σ j u| < T.cw j u) :
    ((D σ j).scale j (atHeight σ u t)).re ≤ T.Cg * T.ε j * P.joinCost j u := by
  obtain ⟨ht0, -, hta, hθ, hcos⟩ := T.collar_props σ j hu ht
  have hR := T.reg hu
  have hΛ := hR.rate_pos' j
  rw [scale_re_eq, FreePath.joinCost, FreePath.scale]
  have hρ := (rl_bounds hR T.hw σ (le_refl j) hta).2
  have hexp : Real.exp (rl (D σ j) σ j u t) ≤ Real.exp (P.referenceLog j u) * (51 / 50) := by
    calc Real.exp (rl (D σ j) σ j u t) ≤ Real.exp (P.referenceLog j u + H.error.value u) :=
          Real.exp_le_exp.2 hρ
      _ = Real.exp (P.referenceLog j u) * Real.exp (H.error.value u) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_err_le hR) (Real.exp_pos _).le
  have hCg := T.Cg_ge.1
  have hε := T.ε_pos j
  rcases le_or_gt 0 (Real.cos (th (D σ j) σ j u t)) with hc0 | hc0
  · calc Real.exp (rl (D σ j) σ j u t) * Real.cos (th (D σ j) σ j u t)
        ≤ Real.exp (P.referenceLog j u) * (51 / 50) * ((126 / 100) * T.ε j / P.rate j u) :=
          mul_le_mul hexp hcos hc0 (by positivity)
      _ ≤ T.Cg * T.ε j * (Real.exp (P.referenceLog j u) / P.rate j u) := by
          rw [show Real.exp (P.referenceLog j u) * (51 / 50) * ((126 / 100) * T.ε j / P.rate j u) =
            ((51 / 50) * (126 / 100)) * T.ε j * (Real.exp (P.referenceLog j u) / P.rate j u) by
              field_simp]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ hε.le
          linarith
  · have : Real.exp (rl (D σ j) σ j u t) * Real.cos (th (D σ j) σ j u t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hc0.le
    exact this.trans (by positivity)

/-- The later scales on the collar cost little against the join cost. -/
private theorem join_cost (σ : Bool) {j i : Fin m} (hji : j < i) {u t : ℝ} (hu : T.S0 < u)
    (ht : |t - T.good σ j u| < T.cw j u) :
    |((D σ j).scale i (atHeight σ u t)).re| ≤
      gapRatio T.C T.Pw (P.referenceLog j u - P.referenceLog i u) * P.joinCost j u := by
  obtain ⟨ht0, -, hta, hθ, hcos⟩ := T.collar_props σ j hu ht
  have hR := T.reg hu
  have hΛ := hR.rate_pos' j
  have hθ0 := (later_phase hR T.hw σ (le_refl j) hta ht0.le).1
  have hcj0 : 0 ≤ Real.cos (th (D σ j) σ j u t) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hθ
  have hup := later_re_upper hR T.hw σ hji hta hcj0
  have hnn := later_re_nonneg hR T.hw σ hji.le hta ht0.le hθ
  have hexp : Real.exp (P.referenceLog i u + H.error.value u) ≤
      Real.exp (P.referenceLog j u) * Real.exp (-(P.referenceLog j u - P.referenceLog i u)) *
        (51 / 50) := by
    calc Real.exp (P.referenceLog i u + H.error.value u)
        = Real.exp (P.referenceLog j u) * Real.exp (-(P.referenceLog j u - P.referenceLog i u)) *
          Real.exp (H.error.value u) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_err_le hR)
          (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hD : 0 ≤ Real.cos (th (D σ j) σ j u t) + 4 * (P.rate j u - P.rate i u) / P.rate j u := by
    have := hR.rate_le hji.le
    have : 0 ≤ 4 * (P.rate j u - P.rate i u) / P.rate j u := div_nonneg (by linarith) hΛ.le
    linarith
  have hZ := hup.trans (mul_le_mul_of_nonneg_right hexp hD)
  have hΛu := hR.gap_rate_upper T.hC T.hP hji
  have hΛ0 : 0 ≤ P.rate j u - P.rate i u := by linarith [hR.rate_le hji.le]
  have := join_arith (Real.exp_pos _) (Real.exp_pos _).le hΛ (T.hε j).2 hcos hΛu hΛ0 hnn hZ
  rw [FreePath.joinCost, FreePath.scale]
  unfold gapRatio
  calc _ ≤ _ := this
    _ = _ := by ring

/-- The good contour: its defining equation and phase. -/
private theorem good_eq (σ : Bool) (j : Fin m) {u : ℝ} (hu : T.S0 < u) :
    Real.cos (((D σ j).logarithm j (atHeight σ u (T.good σ j u))).im) =
        T.ε j / P.rate j u ∧
      0 < lateralSign σ * ((D σ j).logarithm j (atHeight σ u (T.good σ j u))).im ∧
      lateralSign σ * ((D σ j).logarithm j (atHeight σ u (T.good σ j u))).im < Real.pi / 2 := by
  have hθ := (T.lroot_spec σ j 0 hu).2.2
  have hth : lateralSign σ * ((D σ j).logarithm j (atHeight σ u (T.good σ j u))).im =
      Real.arccos (T.level j 0 u) := hθ
  have hpos := T.level_pos hu j 0
  have hle := T.level_le hu j 0
  refine ⟨?_, ?_, ?_⟩
  · have him : ((D σ j).logarithm j (atHeight σ u (T.good σ j u))).im =
        lateralSign σ * Real.arccos (T.level j 0 u) := by
      rw [← hth, ← mul_assoc, lateralSign_sq, one_mul]
    rw [him]
    have : Real.cos (lateralSign σ * Real.arccos (T.level j 0 u)) =
        Real.cos (Real.arccos (T.level j 0 u)) := by
      cases σ <;> simp [lateralSign, Real.cos_neg]
    rw [this, Real.cos_arccos (by linarith) (by linarith)]
    rfl
  · rw [hth]; exact Real.arccos_pos.2 (by linarith)
  · rw [hth]; exact Real.arccos_lt_pi_div_two.2 hpos

/-- The own real part on the good contour. -/
private theorem good_lower (σ : Bool) (j : Fin m) {u : ℝ} (hu : T.S0 < u) :
    T.ε j * P.joinCost j u / T.Cg ≤
      ((D σ j).scale j (atHeight σ u (T.good σ j u))).re := by
  have hR := T.reg hu
  have hΛ := hR.rate_pos' j
  have hta := T.abs_lroot_le σ j 0 hu
  rw [scale_re_eq]
  have hc : Real.cos (th (D σ j) σ j u (T.good σ j u)) = T.ε j / P.rate j u := by
    have := (T.lroot_spec σ j 0 hu).2.2
    unfold good; rw [this, Real.cos_arccos (by linarith [T.level_pos hu j 0])
      (by linarith [T.level_le hu j 0])]; rfl
  rw [hc, FreePath.joinCost, FreePath.scale]
  have hρ := (rl_bounds hR T.hw σ (le_refl j) hta).1
  have hexp : Real.exp (P.referenceLog j u) * (49 / 50) ≤ Real.exp (rl (D σ j) σ j u (T.good σ j u)) := by
    calc Real.exp (P.referenceLog j u) * (49 / 50)
        ≤ Real.exp (P.referenceLog j u) * Real.exp (-H.error.value u) :=
          mul_le_mul_of_nonneg_left (exp_neg_err_ge hR) (Real.exp_pos _).le
      _ = Real.exp (P.referenceLog j u - H.error.value u) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := Real.exp_le_exp.2 hρ
  have hCg := T.Cg_ge.1
  have hε := T.ε_pos j
  calc T.ε j * (Real.exp (P.referenceLog j u) / P.rate j u) / T.Cg
      ≤ Real.exp (P.referenceLog j u) * (49 / 50) * (T.ε j / P.rate j u) := by
        rw [div_le_iff₀ (by linarith)]
        have : 0 ≤ Real.exp (P.referenceLog j u) * (T.ε j / P.rate j u) := by positivity
        calc T.ε j * (Real.exp (P.referenceLog j u) / P.rate j u)
            = Real.exp (P.referenceLog j u) * (T.ε j / P.rate j u) * 1 := by ring
          _ ≤ Real.exp (P.referenceLog j u) * (T.ε j / P.rate j u) * ((49 / 50) * T.Cg) :=
              mul_le_mul_of_nonneg_left (by nlinarith) this
          _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hexp (by positivity)

/-- The later real parts on the good contour. -/
private theorem good_later (σ : Bool) {j i : Fin m} (hji : j < i) {u : ℝ} (hu : T.S0 < u) :
    let comparison := P.scale i u * (T.ε j + P.rate j u - P.rate i u) / P.rate j u
    comparison / T.Cg ≤ ((D σ j).scale i (atHeight σ u (T.good σ j u))).re ∧
      ((D σ j).scale i (atHeight σ u (T.good σ j u))).re ≤ T.Cg * comparison := by
  intro comparison
  have hR := T.reg hu
  have hΛ := hR.rate_pos' j
  have hta := T.abs_lroot_le σ j 0 hu
  have hr := in_range hR T.hw hta
  have hg0 := (T.lroot_spec σ j 0 hu).1
  have hgl := good_later_cos (T.err_le hu) (T.level_pos hu j 0).le
    (by linarith [T.level_le hu j 0]) (T.lroot_spec σ j 0 hu).2.2 hg0.le
    (T.lroot_spec σ j 0 hu).2.1.le hΛ (hR.rate_pos' i).le (hR.rate_le hji.le)
    (th_close H σ (le_refl j) hR.start_lt hr) (th_close H σ hji.le hR.start_lt hr)
    (th_gap_close H σ (le_refl j) hji hR.start_lt hr)
  have hlev : T.level j 0 u + (P.rate j u - P.rate i u) / P.rate j u =
      (T.ε j + P.rate j u - P.rate i u) / P.rate j u := by
    simp only [level]; field_simp; ring
  rw [hlev] at hgl
  set a := (T.ε j + P.rate j u - P.rate i u) / P.rate j u with ha
  have ha0 : 0 ≤ a := by
    rw [ha]; apply div_nonneg _ hΛ.le; have := T.ε_pos j; have := hR.rate_le hji.le; linarith
  have hcomp : comparison = Real.exp (P.referenceLog i u) * a := by
    simp only [comparison, FreePath.scale, ha]; ring
  rw [hcomp, scale_re_eq]
  obtain ⟨hρ1, hρ2⟩ := rl_bounds hR T.hw σ hji.le hta
  have hE := Real.exp_pos (P.referenceLog i u)
  have hlo : Real.exp (P.referenceLog i u) * (49 / 50) ≤ Real.exp (rl (D σ j) σ i u (T.good σ j u)) := by
    calc Real.exp (P.referenceLog i u) * (49 / 50)
        ≤ Real.exp (P.referenceLog i u) * Real.exp (-H.error.value u) :=
          mul_le_mul_of_nonneg_left (exp_neg_err_ge hR) hE.le
      _ = Real.exp (P.referenceLog i u - H.error.value u) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := Real.exp_le_exp.2 hρ1
  have hhi : Real.exp (rl (D σ j) σ i u (T.good σ j u)) ≤ Real.exp (P.referenceLog i u) * (51 / 50) := by
    calc Real.exp (rl (D σ j) σ i u (T.good σ j u)) ≤ Real.exp (P.referenceLog i u + H.error.value u) :=
          Real.exp_le_exp.2 hρ2
      _ = Real.exp (P.referenceLog i u) * Real.exp (H.error.value u) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_err_le hR) hE.le
  have hCg := T.Cg_ge.1
  have hc1 := hgl.1
  have hc2 := hgl.2
  have hcos0 : 0 ≤ Real.cos (th (D σ j) σ i u (T.good σ j u)) := le_trans (by positivity) hc1
  constructor
  · calc Real.exp (P.referenceLog i u) * a / T.Cg ≤
          Real.exp (P.referenceLog i u) * (49 / 50) * (1 / 2 * a) := by
          rw [div_le_iff₀ (by linarith)]
          have : 0 ≤ Real.exp (P.referenceLog i u) * a := by positivity
          nlinarith
      _ ≤ _ := mul_le_mul hlo hc1 (by positivity) (Real.exp_pos _).le
  · calc Real.exp (rl (D σ j) σ i u (T.good σ j u)) * Real.cos (th (D σ j) σ i u (T.good σ j u))
        ≤ Real.exp (P.referenceLog i u) * (51 / 50) * (4 * a) :=
          mul_le_mul hhi hc2 hcos0 (by positivity)
      _ ≤ T.Cg * (Real.exp (P.referenceLog i u) * a) := by
          have : 0 ≤ Real.exp (P.referenceLog i u) * a := by positivity
          nlinarith

end Setup

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start}

/-- Compatibility of consecutive band determinations: the determination of band `j`
does not lower the phase of node `j+1` by more than a quarter of the rate gap. -/
private def BandCompatible (H : PathEstimates P D N width start) (S0 : ℝ) : Prop :=
  ∀ (σ : Bool) (j : Fin m) (h : j.val + 1 < m) (u : ℝ), S0 < u → ∀ t, 0 ≤ t →
    t ≤ 2 / P.rate j u →
    th (D σ ⟨j.val + 1, h⟩) σ ⟨j.val + 1, h⟩ u t ≤
      th (D σ j) σ ⟨j.val + 1, h⟩ u t + t * (P.rate j u - P.rate ⟨j.val + 1, h⟩ u) / 4

namespace Setup

variable (T : Setup H)

/-- The upper boundary of band `j` lies below the collar of band `j+1`. -/
private theorem upr_le_next (hc : BandCompatible H T.S0) (σ : Bool) (j : Fin m) (h : j.val + 1 < m)
    {u : ℝ} (hu : T.S0 < u) :
    T.upr σ j u ≤ T.good σ ⟨j.val + 1, h⟩ u - T.cw ⟨j.val + 1, h⟩ u := by
  set j' : Fin m := ⟨j.val + 1, h⟩ with hj'
  have hjj' : j < j' := by simp [hj', Fin.lt_def]
  have hR := T.reg hu
  set s := T.good σ j' u - T.cw j' u with hs
  have hup := (T.lroot_spec σ j 3 hu).2.1
  rcases le_or_gt (2 / P.rate j u) s with h2 | h2
  · unfold upr; linarith
  have hfs := T.fringe_start σ j' hu
  have hΛ' := hR.rate_pos' j'
  have hΛ := hR.rate_pos' j
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hfs
  have hsa : |s| ≤ 2 / P.rate j u := by rw [abs_of_pos hs0]; exact h2.le
  have hga' := (T.good_bounds σ j' hu)
  have hcw' := T.cw_pos j' hu
  have hsa' : |s| ≤ 2 / P.rate j' u := by
    rw [abs_of_pos hs0]; linarith [hga'.2]
  have he := T.err_le hu
  have he0 := H.error.nonnegative u
  -- phase of `j'` in its own band at `s`
  have hθ' : Real.pi / 2 - (19 / 10) * T.ε j' / P.rate j' u ≤ th (D σ j') σ j' u s := by
    have hgd := T.abs_lroot_le σ j' 0 hu
    have hd := th_diff_bounds hR T.hw σ (le_refl j') (show s ≤ T.good σ j' u by linarith) hsa' hgd
    have hθg := (T.lroot_spec σ j' 0 hu).2.2
    have hl := (pi_div_two_sub_arccos (T.level_pos hu j' 0).le
      (by linarith [T.level_le hu j' 0])).2
    unfold good at hd
    rw [hθg] at hd
    have hgs : T.lroot σ j' 0 u - s = T.cw j' u := by rw [hs]; unfold good; ring
    rw [hgs] at hd
    have hcwv : (1 + H.error.value u) * P.rate j' u * T.cw j' u ≤ (101 / 400) * T.ε j' / P.rate j' u := by
      unfold cw
      have : (1 + H.error.value u) * P.rate j' u * (T.ε j' / (4 * P.rate j' u ^ 2)) =
          (1 + H.error.value u) * T.ε j' / (4 * P.rate j' u) := by field_simp
      rw [this, div_le_div_iff₀ (by positivity) hΛ']
      have hεΛ : 0 < T.ε j' * P.rate j' u := mul_pos (T.ε_pos j') hΛ'
      have := mul_le_mul_of_nonneg_right (show H.error.value u ≤ 1 / 100 from he) hεΛ.le
      nlinarith
    have hlev : T.level j' 0 u = T.ε j' / P.rate j' u := rfl
    rw [hlev] at hl hd
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have : Real.pi / 2 * (T.ε j' / P.rate j' u) ≤ (158 / 100) * T.ε j' / P.rate j' u := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hΛ']; nlinarith [T.ε_pos j']
    have h19 : (158 / 100) * T.ε j' / P.rate j' u + (101 / 400) * T.ε j' / P.rate j' u ≤
        (19 / 10) * T.ε j' / P.rate j' u := by
      rw [← add_div, div_le_div_iff_of_pos_right hΛ']; nlinarith [T.ε_pos j']
    linarith [hd.2]
  -- phase of `j` in band `j` at `s`
  have hgap := th_gap_close H σ (le_refl j) hjj' hR.start_lt (in_range hR T.hw hsa)
  rw [abs_of_pos hs0] at hgap
  have hgl : s * (P.rate j u - P.rate j' u) * (99 / 100) ≤
      th (D σ j) σ j u s - th (D σ j) σ j' u s := by
    have hd : 0 ≤ P.rate j u - P.rate j' u := by linarith [hR.rate_lt hjj']
    have := mul_le_mul_of_nonneg_right he (mul_nonneg hs0.le hd)
    nlinarith [(abs_le.1 hgap).1]
  have hcomp := hc σ j h u hu s hs0.le h2.le
  -- the rate gap is large
  have hΔ : 5 ≤ P.rate j u - P.rate j' u := by
    have := hR.gap_rate_lower hjj'; have := hR.gap_ge hjj'; linarith
  have hsl : (98 / 100) / P.rate j' u ≤ s := hfs
  have hkey : (98 / 100) / P.rate j' u * (P.rate j u - P.rate j' u) * (74 / 100) ≤
      s * (P.rate j u - P.rate j' u) * (74 / 100) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsl (by linarith)) (by norm_num)
  have hε' := (T.hε j').2
  have hbig : (19 / 10) * T.ε j' / P.rate j' u <
      (98 / 100) / P.rate j' u * (P.rate j u - P.rate j' u) * (74 / 100) := by
    have e1 : (98 / 100) / P.rate j' u * (P.rate j u - P.rate j' u) * (74 / 100) =
        ((98 / 100) * (P.rate j u - P.rate j' u) * (74 / 100)) / P.rate j' u := by ring
    rw [e1, div_lt_div_iff_of_pos_right hΛ']
    nlinarith
  have hθj : Real.pi / 2 < th (D σ j) σ j u s := by
    have : th (D σ j) σ j u s ≥ th (D σ j') σ j' u s + s * (P.rate j u - P.rate j' u) * (74 / 100) := by
      nlinarith
    linarith
  -- compare with the upper boundary
  have hθu : th (D σ j) σ j u (T.upr σ j u) < Real.pi / 2 := by
    unfold upr; rw [(T.lroot_spec σ j 3 hu).2.2]; exact T.arccos_level_le_pi_div_two hu j 3
  have := (T.th_lt_iff hu σ (le_refl j) (T.abs_lroot_le σ j 3 hu) hsa).1 (by unfold upr at hθu; linarith)
  unfold upr; linarith

/-- The side of band `j` and its width lie below the collar of band `j+1`. -/
private theorem nested (hc : BandCompatible H T.S0) (σ : Bool) (j : Fin m) (h : j.val + 1 < m)
    {u : ℝ} (hu : T.S0 < u) :
    T.side σ j u + T.sw j u < T.good σ ⟨j.val + 1, h⟩ u - T.cw ⟨j.val + 1, h⟩ u := by
  have h1 := (T.side_spec σ j hu).2.1
  have h2 := T.v2_add_sw σ j hu
  have h3 := T.upr_le_next hc σ j h hu
  linarith

end Setup

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start}

namespace Setup

-- Proof sketch. For u > T.S0 the good height g(u) = T.lroot σ j 0 u is the unique v in (0, 2/Λ_j(u))
-- with th (D σ j) σ j u v = arccos (T.level j 0 u) (`lroot_spec`, strict monotonicity of the phase in v
-- from the angular speed estimates of `H`, as used in `exists_levelRoot`). The map
-- (u, v) ↦ th (D σ j) σ j u v - arccos (T.level j 0 u) is C^∞ near (u, g u) (the determination
-- logarithm is smooth on its open domain, `BandDetermination.logarithm_smooth`; the level is smooth in u
-- through `P.rate`), with ∂_v ≠ 0 there; apply the implicit function theorem
-- (`ImplicitFunctionData` / `HasStrictFDerivAt.implicitFunction`) to get a C^∞ local solution, which equals
-- g near u by uniqueness. Hence g is C^∞ on Ioi T.S0.
private theorem good_contDiffOn (T : Setup H) (σ : Bool) (j : Fin m) :
    ContDiffOn ℝ (⊤ : ℕ∞) (T.good σ j) (Set.Ioi T.S0) := by
  rw [isOpen_Ioi.contDiffOn_iff]
  intro u hu
  let g₀ := T.good σ j u
  let x : ℝ × ℝ := (u, g₀)
  have hroot := T.lroot_spec σ j 0 hu
  have hrate : ContDiff ℝ (⊤ : ℕ∞) (P.rate j) := by
    change ContDiff ℝ (⊤ : ℕ∞) (deriv (P.referenceLog j))
    simpa [Function.iterate_one] using
      (ContDiff.iterate_deriv 1
        (P.referenceLog_smooth j))
  have hlevel : ContDiffAt ℝ (⊤ : ℕ∞) (T.level j 0) u := by
    change ContDiffAt ℝ (⊤ : ℕ∞) (fun v => T.ε j / P.rate j v) u
    exact contDiffAt_const.div hrate.contDiffAt ((T.reg hu).rate_pos' j).ne'
  have hdom : atHeight σ u g₀ ∈ (D σ j).domain := by
    exact mem_det H σ j (T.start_lt hu)
      (in_range (T.reg hu) T.hw (T.abs_lroot_le σ j 0 hu))
  have hlog : ContDiffAt ℝ (⊤ : ℕ∞) ((D σ j).logarithm j) (atHeight σ u g₀) :=
    (((D σ j).logarithm_smooth j).contDiffAt
      ((D σ j).domain_open.mem_nhds hdom)).of_le (by simp)
  have hheight : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => atHeight σ p.1 p.2) x := by
    have hfst : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (p.1 : ℂ)) x := by
      convert contDiffAt_fst.continuousLinearMap_comp Complex.ofRealCLM using 1
      funext p
      rfl
    have hsnd : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (p.2 : ℂ)) x := by
      convert contDiffAt_snd.continuousLinearMap_comp Complex.ofRealCLM using 1
      funext p
      rfl
    have hmul : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ℝ => Complex.I * ((lateralSign σ : ℂ) * (p.2 : ℂ))) x := by
      exact contDiffAt_const.mul (contDiffAt_const.mul hsnd)
    convert hfst.add hmul using 1
    funext p
    simp [atHeight]
  have hlogcomp : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => (D σ j).logarithm j (atHeight σ p.1 p.2)) x := by
    exact hlog.comp x hheight
  have him : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => ((D σ j).logarithm j (atHeight σ p.1 p.2)).im) x := by
    convert hlogcomp.continuousLinearMap_comp Complex.imCLM using 1
    funext p
    exact Complex.imCLM_apply _
  have hphase : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => th (D σ j) σ j p.1 p.2) x := by
    change ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => lateralSign σ *
        ((D σ j).logarithm j (atHeight σ p.1 p.2)).im) x
    exact contDiffAt_const.mul him
  let q : ℝ × ℝ → ℝ := fun p => Real.cos (th (D σ j) σ j p.1 p.2)
  have hq : ContDiffAt ℝ (⊤ : ℕ∞) q x := by
    dsimp [q]
    exact Real.contDiff_cos.contDiffAt.comp x hphase
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, q p)
  have hΦ : ContDiffAt ℝ (⊤ : ℕ∞) Φ x := by
    dsimp [Φ]
    exact contDiffAt_fst.prodMk hq
  have hcosroot : q x = T.level j 0 u := by
    dsimp [q, x, g₀, good]
    rw [hroot.2.2]
    exact Real.cos_arccos (by linarith [T.level_pos hu j 0])
      (by linarith [T.level_le hu j 0])
  have hsmall : |g₀| < width / P.rate j u := by
    calc
      |g₀| ≤ 2 / P.rate j u := by
        simpa [g₀, good] using T.abs_lroot_le σ j 0 hu
      _ < width / P.rate j u := by
        apply div_lt_div_of_pos_right _ ((T.reg hu).rate_pos' j)
        linarith [T.hw]
  obtain ⟨slope, hphaseDeriv, hspeed⟩ :=
    th_speed H σ (le_refl j) (T.start_lt hu) hsmall
  have hslope : 0 < slope := by
    have h := abs_le.mp hspeed
    have herr := T.err_le hu
    have hratepos := (T.reg hu).rate_pos' j
    nlinarith
  have hlevelpos := T.level_pos hu j 0
  have htheta_pos : 0 < Real.arccos (T.level j 0 u) :=
    Real.arccos_pos.2 (by linarith [T.level_le hu j 0])
  have htheta_pi : Real.arccos (T.level j 0 u) < Real.pi := by
    have hh := Real.arccos_lt_pi_div_two.2 hlevelpos
    linarith [Real.pi_pos]
  have hsin : 0 < Real.sin (Real.arccos (T.level j 0 u)) :=
    Real.sin_pos_of_pos_of_lt_pi htheta_pos htheta_pi
  have hcurve : HasDerivAt (fun v : ℝ => (u, v)) (0, 1) g₀ := by
    simpa using (hasDerivAt_const g₀ u).prodMk (hasDerivAt_id g₀)
  let Dq : (ℝ × ℝ) →L[ℝ] ℝ := fderiv ℝ q x
  let c : ℝ := Dq (1, 0)
  let d : ℝ := Dq (0, 1)
  have hqcurve : HasDerivAt (fun v : ℝ => q (u, v)) d g₀ := by
    simpa only [Function.comp_def, Dq, d, x] using
      ((hq.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt g₀ hcurve)
  have hcoscurve : HasDerivAt (fun v : ℝ => q (u, v))
      (-(Real.sin (th (D σ j) σ j u g₀)) * slope) g₀ := by
    convert (Real.hasDerivAt_cos (th (D σ j) σ j u g₀)).comp g₀ hphaseDeriv using 1 <;> rfl
  have hd : d = -(Real.sin (Real.arccos (T.level j 0 u))) * slope := by
    calc
      d = -(Real.sin (th (D σ j) σ j u g₀)) * slope := hqcurve.unique hcoscurve
      _ = _ := by
        change -(Real.sin (th (D σ j) σ j u (T.lroot σ j 0 u))) * slope = _
        rw [hroot.2.2]
  have hd_ne : d ≠ 0 := by
    rw [hd]
    exact mul_ne_zero (neg_ne_zero.mpr hsin.ne') hslope.ne'
  have hDq_linear : ∀ p : ℝ × ℝ, Dq p = c * p.1 + d * p.2 := by
    intro p
    have hp : p = p.1 • (1, 0) + p.2 • (0, 1) := by
      ext <;> simp
    rw [hp, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
    dsimp [c, d]
    ring
  let E : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := {
    toLinearEquiv := {
      toFun := fun p => (p.1, c * p.1 + d * p.2)
      invFun := fun p => (p.1, d⁻¹ * (p.2 - c * p.1))
      left_inv := by
        intro p
        ext
        · rfl
        · simp [hd_ne]
      right_inv := by
        intro p
        ext
        · rfl
        · simp [hd_ne]
      map_add' := by
        intro p r
        ext <;> simp <;> ring
      map_smul' := by
        intro a p
        ext <;> simp [smul_eq_mul] <;> ring }
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  have hderiv : (ContinuousLinearMap.fst ℝ ℝ ℝ).prod Dq = (E : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
    apply ContinuousLinearMap.ext
    intro p
    apply Prod.ext
    · rfl
    · change Dq p = c * p.1 + d * p.2
      exact hDq_linear p
  have hstrict : HasStrictFDerivAt Φ (E : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) x := by
    have hstrict' : HasStrictFDerivAt Φ
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod Dq) x := by
      simpa only [Φ] using
        (hasStrictFDerivAt_fst.prodMk (hq.hasStrictFDerivAt (by simp)))
    rw [hderiv] at hstrict'
    exact hstrict'
  let e := hstrict.toOpenPartialHomeomorph _
  have he : (e : (ℝ × ℝ) → ℝ × ℝ) = Φ := rfl
  have hsource : x ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hbase : e x = (u, T.level j 0 u) := by
    rw [he]
    exact Prod.ext rfl hcosroot
  have htarget : (u, T.level j 0 u) ∈ e.target := hbase ▸ e.map_source hsource
  have hinv : e.symm (u, T.level j 0 u) = x := by
    rw [← hbase]
    exact e.left_inv hsource
  have hEderiv : HasFDerivAt (e : (ℝ × ℝ) → ℝ × ℝ)
      (E : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (e.symm (u, T.level j 0 u)) := by
    rw [hinv, he]
    exact hstrict.hasFDerivAt
  have hEsmooth : ContDiffAt ℝ (⊤ : ℕ∞) (e : (ℝ × ℝ) → ℝ × ℝ)
      (e.symm (u, T.level j 0 u)) := by
    rw [hinv, he]
    exact hΦ
  have hInvSmooth : ContDiffAt ℝ (⊤ : ℕ∞) e.symm (u, T.level j 0 u) :=
    e.contDiffAt_symm htarget hEderiv hEsmooth
  have hparam : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun v : ℝ => (v, T.level j 0 v)) u :=
    contDiffAt_id.prodMk hlevel
  have hlocal : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun v : ℝ => (e.symm (v, T.level j 0 v)).2) u := by
    convert (hInvSmooth.comp u hparam).continuousLinearMap_comp
      (ContinuousLinearMap.snd ℝ ℝ ℝ) using 1
    funext v
    rfl
  have hgood_cont : ContinuousAt (T.good σ j) u :=
    (T.lroot_cont σ j 0).continuousAt (isOpen_Ioi.mem_nhds hu)
  have hroot_cont : ContinuousAt (fun v : ℝ => (v, T.good σ j v)) u :=
    continuousAt_id.prodMk hgood_cont
  have hsource_event : ∀ᶠ v in 𝓝 u, (v, T.good σ j v) ∈ e.source :=
    hroot_cont.preimage_mem_nhds (e.open_source.mem_nhds hsource)
  have hdomain_event : ∀ᶠ v in 𝓝 u, T.S0 < v := isOpen_Ioi.mem_nhds hu
  have hlocal_eq : T.good σ j =ᶠ[𝓝 u]
      (fun v : ℝ => (e.symm (v, T.level j 0 v)).2) := by
    filter_upwards [hdomain_event, hsource_event] with v hv hsrc
    have hrootv := T.lroot_spec σ j 0 hv
    have hcosv : Real.cos (th (D σ j) σ j v (T.good σ j v)) = T.level j 0 v := by
      change Real.cos (th (D σ j) σ j v (T.lroot σ j 0 v)) = _
      rw [hrootv.2.2]
      exact Real.cos_arccos (by linarith [T.level_pos hv j 0])
        (by linarith [T.level_le hv j 0])
    have himage : e (v, T.good σ j v) = (v, T.level j 0 v) := by
      rw [he]
      exact Prod.ext rfl hcosv
    have hinv_v : e.symm (v, T.level j 0 v) = (v, T.good σ j v) := by
      rw [← himage]
      exact e.left_inv hsrc
    exact (congrArg Prod.snd hinv_v).symm
  exact hlocal.congr_of_eventuallyEq hlocal_eq

end Setup

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

/-- A curve on `(S0, ∞)`, frozen before `S`. -/
private def frz (g : ℝ → ℝ) (S : ℝ) (u : ℝ) : ℝ := g (max u S)

private theorem frz_of_le {g : ℝ → ℝ} {S u : ℝ} (h : S ≤ u) : frz g S u = g u := by
  simp [frz, max_eq_left h]

private theorem frz_continuous {g : ℝ → ℝ} {S0 S : ℝ} (hg : ContinuousOn g (Ioi S0)) (hS : S0 < S) :
    Continuous (frz g S) :=
  hg.comp_continuous (continuous_id.max continuous_const)
    (fun u => lt_of_lt_of_le hS (le_max_right _ _))

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start}

namespace Setup

variable (T : Setup H)

/-- The lower boundary of a room. -/
private def lowerF (σ : Bool) (j : Fin m) (u : ℝ) : ℝ :=
  if h : j.val = 0 then -(T.good σ j u / 4)
  else T.good σ ⟨j.val - 1, by omega⟩ u - T.cw ⟨j.val - 1, by omega⟩ u

private theorem cw_cont (j : Fin m) : ContinuousOn (T.cw j) (Ioi T.S0) := by
  unfold cw
  apply continuousOn_const.div
  · exact continuousOn_const.mul ((rate_continuous P j).continuousOn.pow 2)
  · intro u hu; have := (T.reg hu).rate_pos' j; positivity

private theorem good_cont (σ : Bool) (j : Fin m) : ContinuousOn (T.good σ j) (Ioi T.S0) :=
  T.lroot_cont σ j 0

private theorem upr_cont (σ : Bool) (j : Fin m) : ContinuousOn (T.upr σ j) (Ioi T.S0) :=
  T.lroot_cont σ j 3

private theorem lowerF_cont (σ : Bool) (j : Fin m) : ContinuousOn (T.lowerF σ j) (Ioi T.S0) := by
  unfold lowerF
  by_cases h : j.val = 0
  · simp only [h, dite_true]
    exact ((T.good_cont σ j).div_const 4).neg
  · simp only [h, dite_false]
    exact (T.good_cont σ _).sub (T.cw_cont _)

private theorem good_pos (σ : Bool) (j : Fin m) {u : ℝ} (hu : T.S0 < u) : 0 < T.good σ j u :=
  (T.lroot_spec σ j 0 hu).1

/-- The lower boundary lies at most a quarter of the good height below the ray. -/
private theorem lowerF_ge (σ : Bool) (j : Fin m) {u : ℝ} (hu : T.S0 < u) :
    -(T.good σ j u / 4) ≤ T.lowerF σ j u := by
  unfold lowerF
  by_cases h : j.val = 0
  · simp [h]
  · simp only [h, dite_false]
    have hj' : (⟨j.val - 1, by omega⟩ : Fin m) = ⟨j.val - 1, by omega⟩ := rfl
    have h1 := T.cw_small σ ⟨j.val - 1, by omega⟩ hu
    have h2 := T.good_pos σ ⟨j.val - 1, by omega⟩ hu
    have h3 := T.good_pos σ j hu
    linarith

/-- The lower boundary lies below the collar. -/
private theorem lowerF_lt (hc : BandCompatible H T.S0) (σ : Bool) (j : Fin m) {u : ℝ}
    (hu : T.S0 < u) : T.lowerF σ j u < T.good σ j u - T.cw j u := by
  unfold lowerF
  by_cases h : j.val = 0
  · simp only [h, dite_true]
    have h1 := T.cw_small σ j hu
    have h2 := T.good_pos σ j hu
    linarith
  · simp only [h, dite_false]
    set i : Fin m := ⟨j.val - 1, by omega⟩ with hi
    have hij : i.val + 1 < m := by simp [hi]; omega
    have hnext : (⟨i.val + 1, hij⟩ : Fin m) = j := by ext; simp [hi]; omega
    have hn := T.nested hc σ i hij hu
    rw [hnext] at hn
    have hv := T.v1_sub_good σ i hu
    have hs := (T.side_spec σ i hu).1
    have hc1 := T.cw_pos i hu
    have hsw := T.sw_pos i hu
    linarith

/-- The working room of a signed band. -/
private def room (hc : BandCompatible H T.S0) {S : ℝ} (hS : T.S0 < S) (σ : Bool) (j : Fin m) :
    BandRoom σ where
  start := S
  lower := frz (T.lowerF σ j) S
  good := frz (T.good σ j) S
  side := frz (T.side σ j) S
  upper := frz (T.upr σ j) S
  collarWidth := T.cw j
  sideWidth := T.sw j
  continuous_lower := frz_continuous (T.lowerF_cont σ j) hS
  continuous_good := frz_continuous (T.good_cont σ j) hS
  continuous_side := frz_continuous (T.side_cont σ j) hS
  continuous_upper := frz_continuous (T.upr_cont σ j) hS
  smooth_good := ((T.good_contDiffOn σ j).mono (Set.Ioi_subset_Ioi hS.le)).congr
    (fun u hu => frz_of_le (le_of_lt hu))
  collar_positive := fun u hu => T.cw_pos j (hS.trans hu)
  side_positive := fun u hu => T.sw_pos j (hS.trans hu)
  collar_small := fun u hu => by
    have hu0 := hS.trans hu
    rw [frz_of_le hu.le]
    refine ⟨T.good_pos σ j hu0, ?_⟩
    have := T.cw_small σ j hu0; have := T.good_pos σ j hu0; linarith
  ordered := fun u hu => by
    have hu0 := hS.trans hu
    simp only [frz_of_le hu.le]
    refine ⟨T.lowerF_lt hc σ j hu0, ?_, ?_⟩
    · have h1 := T.v1_sub_good σ j hu0
      have h2 := (T.side_spec σ j hu0).1
      linarith
    · have h1 := (T.side_spec σ j hu0).2.1
      have h2 := T.v2_add_sw σ j hu0
      linarith

variable {T}

private theorem room_start (hc : BandCompatible H T.S0) {S : ℝ} (hS : T.S0 < S) (σ : Bool) (j : Fin m) :
    (T.room hc hS σ j).start = S := rfl

/-- Membership in a room, in coordinates. -/
private theorem mem_room (hc : BandCompatible H T.S0) {S : ℝ} (hS : T.S0 < S) {σ : Bool} {j : Fin m}
    {z : ℂ} (hz : z ∈ (T.room hc hS σ j).domain) :
    S < z.re ∧ T.S0 < z.re ∧ T.lowerF σ j z.re < signedHeight σ z ∧
      signedHeight σ z < T.upr σ j z.re ∧ T.InRoom σ j z.re (signedHeight σ z) := by
  obtain ⟨h1, h2, h3⟩ := hz
  have hS1 : S < z.re := h1
  have hu0 := hS.trans hS1
  simp only [room, frz_of_le hS1.le] at h2 h3
  exact ⟨hS1, hu0, h2, h3, ⟨le_trans (T.lowerF_ge σ j hu0) h2.le, h3⟩⟩

private theorem room_eq (hc : BandCompatible H T.S0) {S : ℝ} (hS : T.S0 < S) {σ : Bool} {j : Fin m}
    {u : ℝ} (hu : S ≤ u) :
    (T.room hc hS σ j).lower u = T.lowerF σ j u ∧ (T.room hc hS σ j).good u = T.good σ j u ∧
      (T.room hc hS σ j).side u = T.side σ j u ∧ (T.room hc hS σ j).upper u = T.upr σ j u := by
  simp only [room, frz_of_le hu, and_self]

end Setup

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint
open Set Filter

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start}

namespace Setup

-- Proof sketch. For S < u, `frz_of_le` turns both sides into T.lowerF σ j u and T.good (!σ) j u. With
-- j.val = 0, `lowerF` is -(T.good σ j u / 4) (unfold lowerF). `good_bounds` (RoomEst.lean:132) gives
-- T.good σ j u < 2 / Λ_j(u) and 1 / Λ_j(u) ≤ T.good (!σ) j u, so T.good σ j u / 4 < 1 / (2 Λ_j u) ≤
-- T.good (!σ) j u (rates positive, `rate_pos'`).
private theorem frz_first_lower (T : Setup H) (j : Fin m) (hj : j.val = 0) (σ : Bool) {S : ℝ}
    (hS : T.S0 < S) {u : ℝ} (hu : S < u) :
    -(frz (T.lowerF σ j) S u) ≤ frz (T.good (!σ) j) S u := by
  rw [frz_of_le hu.le, frz_of_le hu.le]
  have hu0 : T.S0 < u := hS.trans hu
  have hσ := (T.good_bounds σ j hu0).2
  have hother := (T.good_bounds (!σ) j hu0).1
  have hscaled : 2 / P.rate j u ≤ 2 * T.good (!σ) j u := by
    calc
      2 / P.rate j u = 2 * (1 / P.rate j u) := by ring
      _ ≤ 2 * T.good (!σ) j u := mul_le_mul_of_nonneg_left hother (by norm_num)
  have hmain : T.good σ j u < 2 * T.good (!σ) j u := hσ.trans_le hscaled
  rw [lowerF, dif_pos hj]
  simp only [neg_neg]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).2
  have hgood : 0 < T.good (!σ) j u := by
    have hrate := (T.reg hu0).rate_pos' j
    exact lt_of_lt_of_le (by positivity) hother
  nlinarith

end Setup

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start}

private theorem poly_mono {A B x : ℝ} {p q : ℕ} (hA : 0 ≤ A) (hAB : A ≤ B) (hpq : p ≤ q) (hx : 1 ≤ x) :
    A * x * (1 + Real.log x) ^ p ≤ B * x * (1 + Real.log x) ^ q := by
  have h1 : (1 + Real.log x) ^ p ≤ (1 + Real.log x) ^ q := plg_mono_pow hpq hx
  have h0 : 0 ≤ (1 + Real.log x) ^ p := by have := Real.log_nonneg hx; positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_right hAB (by linarith)) h1 h0
    (mul_nonneg (le_trans hA hAB) (by linarith))

/-- Hypotheses on the error modulus of the geometry. -/
private structure ErrorControl (T : Setup H) (E : VanishingModulus) : Prop where
  angular : ∀ u, T.S0 < u → H.error.value u ≤ E.value u
  exceptional : ∀ u, T.S0 < u → (H.exceptional_error 8).value u ≤ E.value u
  ratio : ∀ u, T.S0 < u → ∀ i l : Fin m, i < l →
    gapRatio T.C T.Pw (P.referenceLog i u - P.referenceLog l u) ≤ E.value u

namespace Setup

variable {T : Setup H}

/-- Points of a room, in coordinates. -/
private theorem room_point (hc : BandCompatible H T.S0) {S : ℝ} (hS : T.S0 < S) {σ : Bool}
    {j : Fin m} {z : ℂ} (hz : z ∈ (T.room hc hS σ j).domain) :
    z = atHeight σ z.re (signedHeight σ z) ∧ T.S0 < z.re ∧
      |signedHeight σ z| ≤ 2 / P.rate j z.re ∧
      z ∈ angularRange P j width start := by
  obtain ⟨-, hu0, -, -, hIn⟩ := mem_room hc hS hz
  have hta := hIn.habs T hu0
  have hz' := (atHeight_signedHeight σ z).symm
  refine ⟨hz', hu0, hta, ?_⟩
  rw [hz', mem_angularRange_atHeight]
  exact ⟨T.start_lt hu0, in_range (T.reg hu0) T.hw hta⟩

private theorem enteringExceptional_nonneg (P : FreePath F) (j : Fin m) : 0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs with h
  · unfold FreePath.exceptional
    split
    · norm_num
    · rename_i x hx
      have := P.uncapped_positive _ x hx
      exact Real.log_nonneg (by linarith)
  · exact le_refl 0

private theorem Cg_ge4 (T : Setup H) : 4 ≤ T.Cg := by linarith [T.Cg_ge.1]

private theorem HC_le_Cg (T : Setup H) : H.constant ≤ T.Cg := T.hC.trans T.Cg_ge.2.1

private theorem HC_pos : 0 < H.constant := H.constant_positive

/-- The assembled angular geometry. -/
private def geometry (T : Setup H) (hc : BandCompatible H T.S0) {S : ℝ} (hS : T.S0 < S)
    (hSP : P.start ≤ S)
    (hdom : ∀ r j, 0 < F.coefficient r j → (∀ l, l < j → F.coefficient r l = 0) →
      2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ T.w)
    (E : VanishingModulus) (hE : ErrorControl T E) : AngularGeometry P where
  room := T.room hc hS
  commonStart := S
  common_start := fun _ _ => rfl
  path_start := hSP
  determination := D
  domain_inside := fun σ j z hz => by
    obtain ⟨hz', hu0, hta, -⟩ := room_point hc hS hz
    rw [hz']; exact mem_det H σ j (T.start_lt hu0) (in_range (T.reg hu0) T.hw hta)
  path_domain := fun σ j z hz => H.path_domain j (room_point hc hS hz).2.2.2
  sideWeight := T.w
  sideWeight_positive := by linarith [T.hwt]
  sideWeight_large := T.hwt
  dependency_dominance := hdom
  sidePower := T.K
  sidePower_lower := T.hK2
  sidePower_upper := T.hK4
  epsilon := T.ε
  epsilon_positive := T.ε_pos
  constant := T.Cg
  constant_positive := by linarith [T.Cg_ge.1]
  bufferPower := 8
  error := E
  jetOrder := N
  polylogPower := T.Pw
  reference_diverges := H.diverges
  rate_diverges := H.rate_diverges
  gap_diverges := H.gap_diverges
  reference_positive := fun σ j i u hu => (H.positive i u (T.start_lt (hS.trans hu))).1
  real_rate_bounds := fun σ j i u hu => by
    have hu0 := hS.trans hu
    have hb := H.first_bounds i u (T.start_lt hu0)
    have hf := (H.positive i u (T.start_lt hu0)).1
    refine ⟨?_, hb.2.trans (poly_mono HC_pos.le T.HC_le_Cg T.hP hf.le)⟩
    have := T.Cg_ge4
    calc P.referenceLog i u / T.Cg ≤ P.referenceLog i u / 2 :=
          div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
      _ ≤ _ := hb.1
  real_rate_order := fun σ j i l u hu hil => H.rate_order i l u hil (T.start_lt (hS.trans hu))
  real_gap_bounds := fun σ j i l u hu hil => by
    have hu0 := hS.trans hu
    have hb := H.gaps i l u hil (T.start_lt hu0)
    have hG := (T.reg hu0).gap_ge hil
    refine ⟨?_, hb.2.trans (poly_mono HC_pos.le T.HC_le_Cg T.hP (by linarith))⟩
    have := T.Cg_ge4
    calc (P.referenceLog i u - P.referenceLog l u) / T.Cg ≤
          (P.referenceLog i u - P.referenceLog l u) / 2 :=
          div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
      _ ≤ _ := hb.1
  relative_gap_speed := fun σ j i h u hu => by
    have hu0 := hS.trans hu
    have hb := H.adjacent_speed i h u (T.start_lt hu0)
    have hΛ := (T.reg hu0).rate_pos' ⟨i.val + 1, h⟩
    exact hb.trans (mul_le_mul_of_nonneg_right T.HC_le_Cg hΛ.le)
  reference_jet_bounds := fun σ j i r u hr hrN hu => by
    have hu0 := hS.trans hu
    have hf := (H.positive i u (T.start_lt hu0)).1
    exact (H.jets i r u hr hrN (T.start_lt hu0)).trans
      (poly_mono HC_pos.le T.HC_le_Cg T.hP hf.le)
  gap_jet_bounds := fun σ j i l r u hil hr hrN hu => by
    have hu0 := hS.trans hu
    have hG := (T.reg hu0).gap_ge hil
    exact (H.gap_jets i l r u hil hr hrN (T.start_lt hu0)).trans
      (poly_mono HC_pos.le T.HC_le_Cg T.hP (by linarith))
  second_rate_small := fun σ j i u hu => by
    have hu0 := hS.trans hu
    exact (H.second_small i u (T.start_lt hu0)).trans
      (mul_le_mul_of_nonneg_right (hE.angular u hu0) (sq_nonneg _))
  angular_width := fun σ j z hz => by
    obtain ⟨hz', hu0, hta, -⟩ := room_point hc hS hz
    have hΛ := (T.reg hu0).rate_pos' j
    have him : |z.im| = |signedHeight σ z| := by
      rw [signedHeight, abs_mul, abs_lateralSign, one_mul]
    rw [him]
    refine hta.trans (div_le_div_of_nonneg_right ?_ hΛ.le)
    linarith [T.Cg_ge.1]
  angular_real := fun σ j i z hji hz => by
    obtain ⟨-, hu0, -, hr⟩ := room_point hc hS hz
    exact (H.angular_real σ j i z hji hr).trans (hE.angular _ hu0)
  angular_imaginary := fun σ j i z hji hz => by
    obtain ⟨-, hu0, -, hr⟩ := room_point hc hS hz
    have hΛ := (T.reg hu0).rate_pos' i
    exact (H.angular_imaginary σ j i z hji hr).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hE.angular _ hu0) (abs_nonneg _)) hΛ.le)
  angular_gap := fun σ j i l z hji hil hz => by
    obtain ⟨-, hu0, -, hr⟩ := room_point hc hS hz
    have hΛ : 0 ≤ P.rate i z.re - P.rate l z.re := by linarith [(T.reg hu0).rate_lt hil]
    exact (H.angular_gap σ j i l z hji hil hr).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hE.angular _ hu0) (abs_nonneg _)) hΛ)
  angular_speed := fun σ j i z hji hz => by
    obtain ⟨-, hu0, -, hr⟩ := room_point hc hS hz
    have hΛ := (T.reg hu0).rate_pos' i
    exact (H.angular_speed σ j i z hji hr).trans
      (mul_le_mul_of_nonneg_right (hE.angular _ hu0) hΛ.le)
  vertical_real_speed := fun σ j i z hji hz => by
    obtain ⟨-, hu0, -, hr⟩ := room_point hc hS hz
    have hΛ := (T.reg hu0).rate_pos' i
    exact (H.vertical_real_speed σ j i z hji hr).trans
      (mul_le_mul_of_nonneg_right (hE.angular _ hu0) hΛ.le)
  horizontal_phase := fun σ j => (H.horizontal_phase σ j).imp fun _ =>
    Exists.imp fun _ h z hz hU => h z (room_point hc hS hz).2.2.2 hU
  free_path_jets := fun σ j l r z hjl hr hz => by
    obtain ⟨-, hu0, -, hrange⟩ := room_point hc hS hz
    have hf := (H.positive (F.freeNode l) z.re (T.start_lt hu0)).1
    refine (H.free_jets j l r z hjl hr hrange).trans (Real.exp_le_exp.2 ?_)
    exact mul_le_mul_of_nonneg_right T.HC_le_Cg (by linarith)
  collar_width_lower := fun σ j u hu => by
    have hu0 := hS.trans hu
    have hΛ := (T.reg hu0).rate_pos' j
    have := T.Cg_ge4
    show T.ε j / (T.Cg * P.rate j u ^ 2) ≤ T.ε j / (4 * P.rate j u ^ 2)
    exact div_le_div_of_nonneg_left (T.ε_pos j).le (by positivity)
      (mul_le_mul_of_nonneg_right this (by positivity))
  collar_width_upper := fun σ j u hu => by
    have hu0 := hS.trans hu
    have hΛ := (T.reg hu0).rate_pos' j
    have := T.Cg_ge4
    show T.ε j / (4 * P.rate j u ^ 2) ≤ T.Cg * T.ε j / P.rate j u ^ 2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hε := T.ε_pos j
    have : 0 ≤ T.ε j * P.rate j u ^ 2 := by positivity
    nlinarith
  collar_width_quarter := fun σ j u hu => le_rfl
  side_width_lower := fun σ j u hu => le_refl _
  rates_positive := fun σ j u hu => (T.reg (hS.trans hu)).rate_pos' j
  good_equation := fun σ j u hu => by
    have hu' : S < u := hu
    have hu0 := hS.trans hu'
    show Real.cos (((D σ j).logarithm j (atHeight σ u (frz (T.good σ j) S u))).im) =
      T.ε j / P.rate j u
    rw [frz_of_le hu'.le]; exact (T.good_eq σ j hu0).1
  good_phase := fun σ j u hu => by
    have hu' : S < u := hu
    have hu0 := hS.trans hu'
    show 0 < lateralSign σ * ((D σ j).logarithm j (atHeight σ u (frz (T.good σ j) S u))).im ∧
      lateralSign σ * ((D σ j).logarithm j (atHeight σ u (frz (T.good σ j) S u))).im < Real.pi / 2
    rw [frz_of_le hu'.le]; exact (T.good_eq σ j hu0).2
  sideDefining := fun σ j z => (D σ j).barrier j T.w T.K z
  side_equation := fun σ j u hu => by
    have hu' : S < u := hu
    have hu0 := hS.trans hu'
    show ((D σ j).barrier j T.w T.K (atHeight σ u (frz (T.side σ j) S u))).re = 0
    rw [frz_of_le hu'.le]; exact (T.side_spec σ j hu0).2.2
  side_approximation := fun σ j z hz => by
    simp only [sub_self, norm_zero]; exact E.nonnegative _
  good_cost := fun σ j z hz => by
    obtain ⟨hzd, hzc⟩ := hz
    obtain ⟨hz', hu0, hta, -⟩ := room_point hc hS hzd
    have hS1 : S ≤ z.re := (mem_room hc hS hzd).1.le
    have hcol : |signedHeight σ z - T.good σ j z.re| < T.cw j z.re := by
      have := hzc; simp only [room, frz_of_le hS1] at this; exact this
    have key := T.good_cost σ j hu0 hcol
    rwa [atHeight_signedHeight] at key
  retained_buffer := fun σ j i z hji hz => by
    obtain ⟨hz', hu0, -, -⟩ := room_point hc hS hz
    have hIn := (mem_room hc hS hz).2.2.2.2
    have key := T.retained σ hji hu0 hIn
    rw [atHeight_signedHeight] at key
    rw [FreePath.scale]; exact key
  side_buffer := fun σ j z hz => by
    obtain ⟨hzd, hz1, hz2⟩ := hz
    obtain ⟨-, hu0, -, -⟩ := room_point hc hS hzd
    have hS1 : S ≤ z.re := (mem_room hc hS hzd).1.le
    have hIn := (mem_room hc hS hzd).2.2.2.2
    have hside : signedHeight σ z ≤ T.side σ j z.re := by
      have := hz2; simp only [room, frz_of_le hS1] at this; exact this
    have hb := T.below_side_buffer σ j hu0 hIn hside
    rw [atHeight_signedHeight] at hb
    refine le_trans ?_ hb
    apply add_le_add le_rfl
    have hf := (T.reg hu0).f_ge j
    have hp := T.fpow_pos hu0 j
    rw [FreePath.scale]
    show Real.exp (P.referenceLog j z.re) / (T.Cg * P.referenceLog j z.re ^ (T.K + 1)) ≤ _
    apply div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith [T.Cg_ge.1]) hp.le
  later_ratio := fun σ j i l z hji hil hz => by
    obtain ⟨hzd, hz1, hz2⟩ := hz
    obtain ⟨hz', hu0, -, -⟩ := room_point hc hS hzd
    have hS1 : S ≤ z.re := (mem_room hc hS hzd).1.le
    have hIn := (mem_room hc hS hzd).2.2.2.2
    have h1 : T.good σ j z.re - T.cw j z.re < signedHeight σ z := by
      have := hz1; simp only [room, frz_of_le hS1] at this; exact this
    have h2 : signedHeight σ z ≤ T.side σ j z.re := by
      have := hz2; simp only [room, frz_of_le hS1] at this; exact this
    have hr := T.fringe_ratio σ hji hil hu0 h1 h2
    have hnn : 0 ≤ ((D σ j).scale i (atHeight σ z.re (signedHeight σ z))).re := by
      have := T.retained σ hji.le hu0 hIn
      exact le_trans (by positivity) this
    have key := hr.trans (mul_le_mul_of_nonneg_right (hE.ratio _ hu0 i l hil) hnn)
    rwa [atHeight_signedHeight] at key
  later_join_cost := fun σ j i z hji hz => by
    obtain ⟨hzd, hzc⟩ := hz
    obtain ⟨hz', hu0, -, -⟩ := room_point hc hS hzd
    have hS1 : S ≤ z.re := (mem_room hc hS hzd).1.le
    have hcol : |signedHeight σ z - T.good σ j z.re| < T.cw j z.re := by
      have := hzc; simp only [room, frz_of_le hS1] at this; exact this
    have hr := T.join_cost σ hji hu0 hcol
    have hJ : 0 ≤ P.joinCost j z.re := by
      unfold FreePath.joinCost FreePath.scale
      exact div_nonneg (Real.exp_pos _).le ((T.reg hu0).rate_pos' j).le
    have key := hr.trans (mul_le_mul_of_nonneg_right (hE.ratio _ hu0 j i hji) hJ)
    rwa [atHeight_signedHeight] at key
  exceptional_speed_bound := fun σ j h z hz => by
    obtain ⟨hz', hu0, -, -⟩ := room_point hc hS hz
    have hIn := (mem_room hc hS hz).2.2.2.2
    have hx := H.exceptional j h 8 z.re (T.start_lt hu0)
    have hret := T.retained σ (le_refl j) hu0 hIn
    have hEE := enteringExceptional_nonneg P j
    have hq : 0 ≤ P.scale j z.re / (1 + P.referenceLog j z.re) ^ 8 := by
      unfold FreePath.scale; have := (T.reg hu0).f_ge j; positivity
    refine hx.trans (add_le_add (mul_le_mul_of_nonneg_right T.HC_le_Cg hEE) ?_)
    rw [atHeight_signedHeight] at hret
    unfold FreePath.scale at hq ⊢
    rw [mul_div_assoc]
    exact mul_le_mul (hE.exceptional _ hu0) hret hq (E.nonnegative _)
  exceptional_large_speed := fun σ j h u hu hlt => by
    have hu0 := hS.trans hu
    have hlt' : H.constant < P.enteringExceptional j := lt_of_le_of_lt T.HC_le_Cg hlt
    refine le_trans ?_ (H.exceptional_speed j h u (T.start_lt hu0) hlt')
    exact div_le_div_of_nonneg_left (by positivity) HC_pos T.HC_le_Cg
  entering_boundary := fun σ j h u hu => by
    have hu' : S < u := hu
    show frz (T.lowerF σ j) S u = frz (T.good σ ⟨j.val - 1, by omega⟩) S u -
      T.cw ⟨j.val - 1, by omega⟩ u
    rw [frz_of_le hu'.le, frz_of_le hu'.le]
    unfold lowerF
    rw [dif_neg (by omega)]
  contours_nested := fun σ j h u hu => by
    have hu' : S < u := hu
    show frz (T.side σ j) S u + T.sw j u <
      frz (T.good σ ⟨j.val + 1, h⟩) S u - T.cw ⟨j.val + 1, h⟩ u
    rw [frz_of_le hu'.le, frz_of_le hu'.le]
    exact T.nested hc σ j h (hS.trans hu')
  inward_positive := fun σ j z hz hlt => by
    obtain ⟨hz', hu0, -, -⟩ := room_point hc hS hz
    have hS1 : S ≤ z.re := (mem_room hc hS hz).1.le
    have hIn := (mem_room hc hS hz).2.2.2.2
    have hside : signedHeight σ z < T.side σ j z.re := by
      have := hlt; simp only [room, frz_of_le hS1] at this; exact this
    show 0 < ((D σ j).barrier j T.w T.K z).re
    have key := T.inward_pos σ j hu0 hIn hside
    rwa [atHeight_signedHeight] at key
  inward_buffer := fun σ j z hz hle => by
    obtain ⟨hz', hu0, -, -⟩ := room_point hc hS hz
    have hS1 : S ≤ z.re := (mem_room hc hS hz).1.le
    have hIn := (mem_room hc hS hz).2.2.2.2
    have hside : signedHeight σ z ≤ T.side σ j z.re := by
      have := hle; simp only [room, frz_of_le hS1] at this; exact this
    have hb := T.below_side_buffer σ j hu0 hIn hside
    rw [atHeight_signedHeight] at hb
    refine le_trans ?_ hb
    apply add_le_add le_rfl
    have hf := (T.reg hu0).f_ge j
    have hp := T.fpow_pos hu0 j
    rw [FreePath.scale]
    show Real.exp (P.referenceLog j z.re) / (T.Cg * P.referenceLog j z.re ^ (T.K + 1)) ≤ _
    apply div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith [T.Cg_ge.1]) hp.le
  entering_overlap := fun σ j h z hz => by
    obtain ⟨hzd, hzc⟩ := hz
    set i : Fin m := ⟨j.val - 1, by omega⟩ with hi
    obtain ⟨hS1, hu0, hlo, hup, -⟩ := mem_room hc hS hzd
    have hcol : |signedHeight σ z - T.good σ i z.re| < T.cw i z.re := by
      have := hzc; simp only [room, frz_of_le hS1.le] at this; exact this
    have hij : i.val + 1 < m := by simp [hi]; omega
    have hnext : (⟨i.val + 1, hij⟩ : Fin m) = j := by ext; simp [hi]; omega
    have hn := T.nested hc σ i hij hu0
    rw [hnext] at hn
    refine ⟨hS1, ?_, ?_⟩
    · simp only [room, frz_of_le hS1.le]
      unfold lowerF
      rw [dif_neg (by omega)]
      linarith [(abs_lt.1 hcol).1]
    · simp only [room, frz_of_le hS1.le]
      have h1 := T.v1_sub_good σ i hu0
      have h2 := (T.side_spec σ i hu0).1
      have h3 := T.v1_sub_good σ j hu0
      have h4 := T.lroot_lt σ j (show (1 : Fin 4) < 3 by decide) hu0
      have h5 := T.cw_pos j hu0
      have h6 := T.sw_pos i hu0
      have h7 := T.sw_pos j hu0
      unfold upr
      linarith [(abs_lt.1 hcol).2]
  fringe_overlap := fun σ j h z hz => by
    obtain ⟨hzd, hz1, hz2⟩ := hz
    set j' : Fin m := ⟨j.val + 1, h⟩ with hj'
    obtain ⟨hS1, hu0, hlo, hup, -⟩ := mem_room hc hS hzd
    have h1 : T.good σ j z.re - T.cw j z.re < signedHeight σ z := by
      have := hz1; simp only [room, frz_of_le hS1.le] at this; exact this
    have h2 : signedHeight σ z ≤ T.side σ j z.re := by
      have := hz2; simp only [room, frz_of_le hS1.le] at this; exact this
    have hn := T.nested hc σ j h hu0
    refine ⟨hS1, ?_, ?_⟩
    · simp only [room, frz_of_le hS1.le]
      unfold lowerF
      rw [dif_neg (by simp [hj'])]
      exact h1
    · simp only [room, frz_of_le hS1.le]
      have h3 := T.v1_sub_good σ j' hu0
      have h4 := T.lroot_lt σ j' (show (1 : Fin 4) < 3 by decide) hu0
      have h5 := T.sw_pos j hu0
      have h6 := T.sw_pos j' hu0
      have h7 := T.cw_pos j' hu0
      unfold upr
      linarith
  first_lower := fun j hj σ u hu => T.frz_first_lower j hj σ hS hu
  root_ray := fun j hj σ u hu => by
    have hu' : S < u := hu
    have hu0 := hS.trans hu'
    have hg := T.good_pos σ j hu0
    have hup := (T.lroot_spec σ j 3 hu0).1
    refine ⟨hu', ?_, ?_⟩
    · simp only [room, frz_of_le hu'.le, signedHeight, Complex.ofReal_im, mul_zero,
        Complex.ofReal_re]
      unfold lowerF
      rw [dif_pos hj]
      linarith
    · simp only [room, frz_of_le hu'.le, signedHeight, Complex.ofReal_im, mul_zero,
        Complex.ofReal_re]
      unfold upr; exact hup

end Setup

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start}

/-- Polynomials are eventually dominated by the exponential. -/
private theorem eventually_lin_poly_le_exp (C : ℝ) :
    ∀ᶠ x in atTop, C * x * (1 + x) ^ 8 ≤ Real.exp x := by
  filter_upwards [Hilbert16.FlagPaths.eventually_poly_le_exp |C| 9,
    eventually_ge_atTop (0 : ℝ)] with x hx hx0
  have h1 : C * x * (1 + x) ^ 8 ≤ |C| * (1 + x) ^ 9 := by
    have h2 : C * x ≤ |C| * (1 + x) := by
      have := le_abs_self C
      have : |C| * x ≤ |C| * (1 + x) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
      nlinarith [abs_nonneg C]
    calc C * x * (1 + x) ^ 8 ≤ |C| * (1 + x) * (1 + x) ^ 8 :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = |C| * (1 + x) ^ 9 := by ring
  linarith

namespace Setup

variable {T : Setup H}

/-- The contour construction for one finite request. -/
private def contour (T : Setup H) (hc : BandCompatible H T.S0) {S : ℝ} (hS : T.S0 < S)
    (hSP : P.start ≤ S)
    (hdom : ∀ r j, 0 < F.coefficient r j → (∀ l, l < j → F.coefficient r l = 0) →
      2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ T.w)
    (E : VanishingModulus) (hE : ErrorControl T E) (A : ℝ) (hA : A ≤ T.w)
    (epsilonCeiling : Fin m → ℝ) (hεc : ∀ j, T.ε j ≤ epsilonCeiling j)
    (hεeq : ∀ j, epsilonCeiling j ≤ 1 / 2 → T.ε j = epsilonCeiling j) :
    ContourConstruction H A T.K epsilonCeiling where
  geometry := T.geometry hc hS hSP hdom E hE
  determination := fun _ _ => rfl
  starts := fun σ j => le_trans T.hS0 hS.le
  broad_range := fun σ j z hz => (room_point hc hS hz).2.2.2
  epsilon_bound := hεc
  epsilon_eq := hεeq
  side_weight := hA
  side_power := rfl
  order := le_refl N
  good_lower := fun σ j u hu => by
    have hu' : S < u := hu
    show T.ε j * P.joinCost j u / T.Cg ≤
      ((D σ j).scale j (atHeight σ u (frz (T.good σ j) S u))).re
    rw [frz_of_le hu'.le]
    exact T.good_lower σ j (hS.trans hu')
  good_later := fun σ j i u hji hu => by
    have hu' : S < u := hu
    show P.scale i u * (T.ε j + P.rate j u - P.rate i u) / P.rate j u / T.Cg ≤
        ((D σ j).scale i (atHeight σ u (frz (T.good σ j) S u))).re ∧
      ((D σ j).scale i (atHeight σ u (frz (T.good σ j) S u))).re ≤
        T.Cg * (P.scale i u * (T.ε j + P.rate j u - P.rate i u) / P.rate j u)
    rw [frz_of_le hu'.le]
    exact T.good_later σ hji (hS.trans hu')
  derivative_absorption := fun loss decay hdecay σ j i hji => by
    have hf := H.diverges j
    have h1 := hf.eventually (eventually_lin_poly_le_exp (loss / decay))
    filter_upwards [h1, eventually_gt_atTop S] with u hu hSu z hz hzu
    have hu0 := hS.trans hSu
    have hR := T.reg hu0
    have hIn := (mem_room hc hS (show z ∈ (T.room hc hS σ j).domain from hz)).2.2.2.2
    rw [hzu] at hIn
    have hret := T.retained σ (le_refl j) hu0 hIn
    have hz' : z = atHeight σ u (signedHeight σ z) := by
      rw [← hzu]; exact (atHeight_signedHeight σ z).symm
    have hfj := hR.f_ge j
    have hfi := hR.f_ge i
    have hfij := hR.ref_le hji
    rw [hz']
    show loss * P.referenceLog i u ≤ decay * ((D σ j).scale j (atHeight σ u (signedHeight σ z))).re
    have hpos : 0 < (1 + P.referenceLog j u) ^ 8 := by positivity
    -- `loss f_i ≤ decay e^{f_j}/(1+f_j)^8`
    have key : loss * P.referenceLog i u ≤
        decay * (Real.exp (P.referenceLog j u) / (1 + P.referenceLog j u) ^ 8) := by
      rw [mul_div_assoc', le_div_iff₀ hpos]
      have h2 : loss / decay * P.referenceLog j u * (1 + P.referenceLog j u) ^ 8 * decay ≤
          Real.exp (P.referenceLog j u) * decay := mul_le_mul_of_nonneg_right hu hdecay.le
      have h3 : loss / decay * P.referenceLog j u * (1 + P.referenceLog j u) ^ 8 * decay =
          loss * P.referenceLog j u * (1 + P.referenceLog j u) ^ 8 := by
        field_simp
      rw [h3] at h2
      rcases le_or_gt loss 0 with hl | hl
      · have : loss * P.referenceLog i u * (1 + P.referenceLog j u) ^ 8 ≤ 0 := by
          have := mul_nonpos_of_nonpos_of_nonneg hl (show 0 ≤ P.referenceLog i u by linarith)
          exact mul_nonpos_of_nonpos_of_nonneg this hpos.le
        have : 0 ≤ decay * Real.exp (P.referenceLog j u) := by positivity
        linarith
      · have : loss * P.referenceLog i u * (1 + P.referenceLog j u) ^ 8 ≤
            loss * P.referenceLog j u * (1 + P.referenceLog j u) ^ 8 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfij hl.le) hpos.le
        linarith
    exact key.trans (mul_le_mul_of_nonneg_left hret hdecay.le)

end Setup

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-- A side weight dominating every leading triangular coefficient. -/
private def dominanceWeight (F : FlagSignature m k) : ℝ :=
  2 + ∑ r, ∑ j, (∑ l, |F.coefficient r l|) / |F.coefficient r j|

private theorem dominanceWeight_ge (F : FlagSignature m k) : 2 ≤ dominanceWeight F := by
  unfold dominanceWeight
  have : 0 ≤ ∑ r, ∑ j, (∑ l, |F.coefficient r l|) / |F.coefficient r j| := by positivity
  linarith

private theorem dominanceWeight_dom (F : FlagSignature m k) (r j : Fin m)
    (hpos : 0 < F.coefficient r j) :
    2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ dominanceWeight F := by
  unfold dominanceWeight
  have h1 : (∑ l, |F.coefficient r l|) / F.coefficient r j ≤
      ∑ j', (∑ l, |F.coefficient r l|) / |F.coefficient r j'| := by
    rw [show (∑ l, |F.coefficient r l|) / F.coefficient r j =
      (∑ l, |F.coefficient r l|) / |F.coefficient r j| by rw [abs_of_pos hpos]]
    exact Finset.single_le_sum (f := fun j' => (∑ l, |F.coefficient r l|) / |F.coefficient r j'|)
      (fun _ _ => by positivity) (Finset.mem_univ j)
  have h2 : ∑ j', (∑ l, |F.coefficient r l|) / |F.coefficient r j'| ≤
      ∑ r', ∑ j', (∑ l, |F.coefficient r' l|) / |F.coefficient r' j'| :=
    Finset.single_le_sum (f := fun r' => ∑ j', (∑ l, |F.coefficient r' l|) / |F.coefficient r' j'|)
      (fun _ _ => by positivity) (Finset.mem_univ r)
  linarith

/-- A positive lower bound for finitely many positive numbers, at most `1/2`. -/
private def posMin (ε : Fin m → ℝ) : ℝ := 1 / (2 + ∑ j, 1 / ε j)

private theorem posMin_spec {ε : Fin m → ℝ} (hε : ∀ j, 0 < ε j) :
    0 < posMin ε ∧ posMin ε ≤ 1 / 2 ∧ ∀ j, posMin ε ≤ ε j := by
  have hs : 0 ≤ ∑ j, 1 / ε j := Finset.sum_nonneg fun j _ => (one_div_pos.2 (hε j)).le
  refine ⟨by unfold posMin; positivity, ?_, fun j => ?_⟩
  · unfold posMin
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  · unfold posMin
    have h1 : 1 / ε j ≤ ∑ j', 1 / ε j' :=
      Finset.single_le_sum (f := fun j' => 1 / ε j') (fun j' _ => (one_div_pos.2 (hε j')).le)
        (Finset.mem_univ j)
    rw [div_le_iff₀ (by positivity)]
    have := hε j
    have : ε j * (1 / ε j) = 1 := by field_simp
    nlinarith

variable {P : FreePath F} {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}

/-- The sum of all gap ratios at one real part. -/
private def gapSum (C : ℝ) (Pw : ℕ) (P : FreePath F) (u : ℝ) : ℝ :=
  ∑ p : Fin m × Fin m, if p.1 < p.2 then
    |gapRatio C Pw (P.referenceLog p.1 u - P.referenceLog p.2 u)| else 0

private theorem gapSum_nonneg (C : ℝ) (Pw : ℕ) (P : FreePath F) (u : ℝ) : 0 ≤ gapSum C Pw P u :=
  Finset.sum_nonneg fun p _ => by split_ifs <;> positivity

private theorem gapRatio_le_gapSum (C : ℝ) (Pw : ℕ) (P : FreePath F) (u : ℝ) {i l : Fin m}
    (hil : i < l) : gapRatio C Pw (P.referenceLog i u - P.referenceLog l u) ≤ gapSum C Pw P u := by
  unfold gapSum
  have h := Finset.single_le_sum (f := fun p : Fin m × Fin m => if p.1 < p.2 then
      |gapRatio C Pw (P.referenceLog p.1 u - P.referenceLog p.2 u)| else 0)
    (fun p _ => by split_ifs <;> positivity) (Finset.mem_univ (i, l))
  simp only [hil, if_true] at h
  exact (le_abs_self _).trans h

/-- The error modulus of a single request. -/
private def requestError (H : PathEstimates P D N width start) (C : ℝ) (Pw : ℕ) (hC : 0 ≤ C) :
    VanishingModulus where
  value u := H.error.value u + (H.exceptional_error 8).value u + gapSum C Pw P u
  nonnegative u := by
    have := H.error.nonnegative u; have := (H.exceptional_error 8).nonnegative u
    have := gapSum_nonneg C Pw P u; linarith
  tends_zero := by
    have h1 := H.error.tends_zero
    have h2 := (H.exceptional_error 8).tends_zero
    have h3 : Tendsto (gapSum C Pw P) atTop (𝓝 0) := by
      have hterm : ∀ p : Fin m × Fin m, Tendsto (fun u => if p.1 < p.2 then
          |gapRatio C Pw (P.referenceLog p.1 u - P.referenceLog p.2 u)| else 0) atTop (𝓝 0) := by
        intro p
        by_cases hp : p.1 < p.2
        · simp only [hp, if_true]
          have h := (tendsto_gapRatio hC Pw).comp (H.gap_diverges p.1 p.2 hp)
          have := (continuous_abs.tendsto (0 : ℝ)).comp h
          simpa [Function.comp_def] using this
        · simp only [hp, if_false]; exact tendsto_const_nhds
      have hs := tendsto_finsetSum (Finset.univ : Finset (Fin m × Fin m)) (fun p _ => hterm p)
      simp only [Finset.sum_const_zero] at hs
      exact hs
    simpa using (h1.add h2).add h3

/-- Far along the path the quantitative regime holds. -/
private theorem eventually_regime (H : PathEstimates P D N width start) {C w εmin : ℝ} (hC : 0 ≤ C)
    (hw : 0 < w) (hε : 0 < εmin) (Pw : ℕ) :
    ∀ᶠ u in atTop, Regime H C Pw w εmin u := by
  have h1 : ∀ᶠ u in atTop, ∀ i : Fin m, Qf m C w εmin Pw (P.referenceLog i u) :=
    Filter.eventually_all.2 fun i => (H.diverges i).eventually (eventually_Qf m hC hε Pw)
  have h2 : ∀ᶠ u in atTop, ∀ i l : Fin m, i < l →
      Qg m C w εmin Pw (P.referenceLog i u - P.referenceLog l u) := by
    apply Filter.eventually_all.2; intro i
    apply Filter.eventually_all.2; intro l
    by_cases hil : i < l
    · filter_upwards [(H.gap_diverges i l hil).eventually (eventually_Qg m hC hw hε Pw)]
        with u hu _ using hu
    · exact Filter.Eventually.of_forall fun u h => absurd h hil
  have h3 : ∀ᶠ u in atTop, H.error.value u ≤ 1 / 100 :=
    H.error.tends_zero.eventually (ge_mem_nhds (by norm_num))
  filter_upwards [h1, h2, h3, eventually_gt_atTop start] with u hu1 hu2 hu3 hu4
  exact ⟨hu4, hu3, hu1, hu2⟩

/-- Nested good contours and buffered sides, for band determinations that are compatible
far out. -/
private theorem buffered_contours_of_compatible {P : FreePath F} {D : Bool → Fin m → BandDetermination P}
    {N : ℕ} {width start : ℝ} (H : PathEstimates P D N width start)
    (hwidth : 4 ≤ width) (A K : ℝ) (hA : 0 < A) (hK : 2 ≤ K ∧ K ≤ 4)
    (epsilonCeiling : Fin m → ℝ) (hepsilon : ∀ j, 0 < epsilonCeiling j)
    (hcompat : ∃ S1 : ℝ, BandCompatible H S1) :
    Nonempty (ContourConstruction H A K epsilonCeiling) := by
  obtain ⟨S1, hS1⟩ := hcompat
  set ε : Fin m → ℝ := fun j => min (epsilonCeiling j) (1 / 2) with hεdef
  have hεpos : ∀ j, 0 < ε j := fun j => by
    simp only [hεdef]; have := hepsilon j; positivity
  obtain ⟨hmin0, hminh, hminle⟩ := posMin_spec hεpos
  set w := max A (dominanceWeight F) with hwdef
  have hw2 : 2 ≤ w := le_trans (dominanceWeight_ge F) (le_max_right _ _)
  have hC0 : 0 ≤ H.constant := H.constant_positive.le
  obtain ⟨S2, hS2⟩ := eventually_atTop.1
    (eventually_regime H (w := w) hC0 (by linarith) hmin0 H.polylogPower)
  set S0 := max (max S1 S2) start with hS0
  let T : Setup H :=
    { C := H.constant, Pw := H.polylogPower, w := w, K := K, ε := ε, εmin := posMin ε,
      S0 := S0, hC := le_refl _, hP := le_refl _, hw := hwidth, hwt := hw2, hK2 := hK.1,
      hK4 := hK.2, hεmin := hmin0, hεh := hminh,
      hε := fun j => ⟨hminle j, min_le_right _ _⟩,
      hS0 := le_max_right _ _,
      regime := fun u hu => hS2 u (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
        hu.le) }
  have hc : BandCompatible H T.S0 := fun σ j h u hu => hS1 σ j h u
    (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hu)
  set S := max S0 P.start + 1 with hS
  have hSS : T.S0 < S := by
    show S0 < S; have := le_max_left S0 P.start; linarith
  have hSP : P.start ≤ S := by have := le_max_right S0 P.start; linarith
  have hE : ErrorControl T (requestError H H.constant H.polylogPower hC0) :=
    { angular := fun u _ => by
        show H.error.value u ≤ H.error.value u + (H.exceptional_error 8).value u +
          gapSum H.constant H.polylogPower P u
        have := (H.exceptional_error 8).nonnegative u
        have := gapSum_nonneg H.constant H.polylogPower P u; linarith
      exceptional := fun u _ => by
        show (H.exceptional_error 8).value u ≤ H.error.value u +
          (H.exceptional_error 8).value u + gapSum H.constant H.polylogPower P u
        have := H.error.nonnegative u
        have := gapSum_nonneg H.constant H.polylogPower P u; linarith
      ratio := fun u _ i l hil => by
        show gapRatio H.constant H.polylogPower (P.referenceLog i u - P.referenceLog l u) ≤
          H.error.value u + (H.exceptional_error 8).value u + gapSum H.constant H.polylogPower P u
        have := H.error.nonnegative u; have := (H.exceptional_error 8).nonnegative u
        have := gapRatio_le_gapSum H.constant H.polylogPower P u hil; linarith }
  have hdom : ∀ r j, 0 < F.coefficient r j → (∀ l, l < j → F.coefficient r l = 0) →
      2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ T.w := fun r j hpos _ =>
    (dominanceWeight_dom F r j hpos).trans (le_max_right _ _)
  exact ⟨T.contour hc hSS hSP hdom _ hE A (le_max_left _ _) epsilonCeiling (fun j => min_le_left _ _)
    (fun j hj => min_eq_left hj)⟩

end

section
open Hilbert16.FlagContours

open Real

/-- Lipschitz bound for the complex exponential at small distances. -/
private theorem norm_exp_sub_exp_le {a b : ℂ} (h : ‖a - b‖ ≤ 1) :
    ‖Complex.exp a - Complex.exp b‖ ≤ 2 * Real.exp b.re * ‖a - b‖ := by
  have hfac : Complex.exp a - Complex.exp b = Complex.exp b * (Complex.exp (a - b) - 1) := by
    rw [mul_sub, ← Complex.exp_add, add_sub_cancel, mul_one]
  rw [hfac, norm_mul, Complex.norm_exp]
  have := Complex.norm_exp_sub_one_le h
  have he := Real.exp_pos b.re
  nlinarith

/-- The weight `x √x`. -/
private def wt (x : ℝ) : ℝ := x * Real.sqrt x

private theorem wt_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ wt x := mul_nonneg hx (Real.sqrt_nonneg x)

private theorem one_le_wt {x : ℝ} (hx : 1 ≤ x) : 1 ≤ wt x := by
  unfold wt
  have : 1 ≤ Real.sqrt x := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hx
  nlinarith

/-- Propagation through the triangular system, by downward induction. -/
private theorem triangular_propagation {m : ℕ} (c : Fin m → Fin m → ℝ)
    (tri : ∀ i j, j ≤ i → c i j = 0) (isFree : Fin m → Prop)
    (L L' b b' : Fin m → ℂ) (f : Fin m → ℝ) (j0 : Fin m) (β A : ℝ)
    (hfree : ∀ i, j0 ≤ i → isFree i → L i = L' i)
    (hdep : ∀ i, j0 ≤ i → ¬ isFree i →
      L i = ∑ l, (c i l : ℂ) * Complex.exp (L l) + b i ∧
      L' i = ∑ l, (c i l : ℂ) * Complex.exp (L' l) + b' i)
    (hb : ∀ i, j0 ≤ i → ¬ isFree i → ‖b i - b' i‖ ≤ β)
    (hre : ∀ i, j0 ≤ i → (L' i).re ≤ f i + 1)
    (hrow : ∀ i, j0 ≤ i → ¬ isFree i → ∀ l, c i l ≠ 0 →
      Real.exp (f l + 1) * (∑ l', |c i l'|) ≤ A * f i ∧ 4 * A * wt (f l) ≤ Real.sqrt (f i))
    (hf1 : ∀ i, 1 ≤ f i) (hβ : 0 ≤ β) (hA : 0 ≤ A)
    (hsmall : ∀ i, j0 ≤ i → 2 * β * wt (f i) ≤ 1) :
    ∀ i, j0 ≤ i → ‖L i - L' i‖ ≤ 2 * β * wt (f i) := by
  -- strong induction on the distance to the last node
  suffices key : ∀ n : ℕ, ∀ i : Fin m, m - i.val ≤ n → j0 ≤ i →
      ‖L i - L' i‖ ≤ 2 * β * wt (f i) by
    intro i hi; exact key (m - i.val) i le_rfl hi
  intro n
  induction n with
  | zero => intro i hi; have := i.isLt; omega
  | succ n ih =>
    intro i hin hi
    by_cases hfr : isFree i
    · rw [hfree i hi hfr, sub_self, norm_zero]
      have := wt_nonneg (le_trans zero_le_one (hf1 i)); positivity
    obtain ⟨h1, h2⟩ := hdep i hi hfr
    -- children are later nodes
    have hchild : ∀ l, c i l ≠ 0 → i < l := by
      intro l hl
      by_contra h
      exact hl (tri i l (not_lt.1 h))
    have hIH : ∀ l, c i l ≠ 0 → ‖L l - L' l‖ ≤ 2 * β * wt (f l) := fun l hl =>
      ih l (by have := Fin.lt_def.1 (hchild l hl); have := l.isLt; omega)
        (le_trans hi (hchild l hl).le)
    have hdiff : L i - L' i = ∑ l, (c i l : ℂ) * (Complex.exp (L l) - Complex.exp (L' l)) +
        (b i - b' i) := by
      rw [h1, h2]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    set S := ∑ l', |c i l'| with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hfi := hf1 i
    have hsq : 0 ≤ Real.sqrt (f i) := Real.sqrt_nonneg _
    -- each term
    have hterm : ∀ l, ‖(c i l : ℂ) * (Complex.exp (L l) - Complex.exp (L' l))‖ * S ≤
        |c i l| * (4 * β) * (wt (f i) / 4) := by
      intro l
      by_cases hcl : c i l = 0
      · simp [hcl]
      have hl := hIH l hcl
      have hl1 : ‖L l - L' l‖ ≤ 1 :=
        hl.trans (hsmall l (le_trans hi (hchild l hcl).le))
      have hexp := norm_exp_sub_exp_le hl1
      have hre' := hre l (le_trans hi (hchild l hcl).le)
      obtain ⟨hr1, hr2⟩ := hrow i hi hfr l hcl
      have hfl := hf1 l
      have hwl := wt_nonneg (le_trans zero_le_one hfl)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h3 : ‖Complex.exp (L l) - Complex.exp (L' l)‖ ≤
          2 * Real.exp (f l + 1) * (2 * β * wt (f l)) := by
        refine hexp.trans ?_
        apply mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hre') (by norm_num)) hl
          (norm_nonneg _) (by positivity)
      have h4 : |c i l| * ‖Complex.exp (L l) - Complex.exp (L' l)‖ * S ≤
          |c i l| * (2 * Real.exp (f l + 1) * (2 * β * wt (f l))) * S :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)) hS0
      refine h4.trans ?_
      have h5 : Real.exp (f l + 1) * S * wt (f l) ≤ A * f i * wt (f l) :=
        mul_le_mul_of_nonneg_right hr1 hwl
      have h6 : A * f i * wt (f l) ≤ f i * (Real.sqrt (f i) / 4) := by
        have : A * wt (f l) ≤ Real.sqrt (f i) / 4 := by linarith
        nlinarith
      have h7 : wt (f i) / 4 = f i * (Real.sqrt (f i) / 4) := by unfold wt; ring
      have hca := abs_nonneg (c i l)
      calc |c i l| * (2 * Real.exp (f l + 1) * (2 * β * wt (f l))) * S
          = |c i l| * (4 * β) * (Real.exp (f l + 1) * S * wt (f l)) := by ring
        _ ≤ |c i l| * (4 * β) * (A * f i * wt (f l)) :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
        _ ≤ |c i l| * (4 * β) * (f i * (Real.sqrt (f i) / 4)) :=
            mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = |c i l| * (4 * β) * (wt (f i) / 4) := by rw [h7]
    -- the sum
    have hsum : ‖∑ l, (c i l : ℂ) * (Complex.exp (L l) - Complex.exp (L' l))‖ ≤
        β * wt (f i) := by
      have hn := norm_sum_le Finset.univ (fun l => (c i l : ℂ) * (Complex.exp (L l) -
        Complex.exp (L' l)))
      rcases hS0.lt_or_eq with hSpos | hSz
      · have hsS : (∑ l, ‖(c i l : ℂ) * (Complex.exp (L l) - Complex.exp (L' l))‖) * S ≤
            S * (4 * β) * (wt (f i) / 4) := by
          rw [Finset.sum_mul]
          calc ∑ l, ‖(c i l : ℂ) * (Complex.exp (L l) - Complex.exp (L' l))‖ * S
              ≤ ∑ l, |c i l| * (4 * β) * (wt (f i) / 4) := Finset.sum_le_sum fun l _ => hterm l
            _ = S * (4 * β) * (wt (f i) / 4) := by rw [hS, Finset.sum_mul, Finset.sum_mul]
        have : (∑ l, ‖(c i l : ℂ) * (Complex.exp (L l) - Complex.exp (L' l))‖) ≤
            (4 * β) * (wt (f i) / 4) := by
          rw [← mul_le_mul_iff_of_pos_right hSpos]; linarith
        linarith
      · -- all coefficients vanish
        have hc0 : ∀ l, c i l = 0 := by
          intro l
          have h := Finset.single_le_sum (f := fun l' => |c i l'|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ l)
          have h' : |c i l| ≤ S := by rw [hS]; exact h
          have : |c i l| = 0 := le_antisymm (by linarith) (abs_nonneg _)
          exact abs_eq_zero.1 this
        simp only [hc0, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, norm_zero]
        exact mul_nonneg hβ (wt_nonneg (by linarith))
    have hbi := hb i hi hfr
    have hw1 := one_le_wt hfi
    rw [hdiff]
    calc ‖∑ l, (c i l : ℂ) * (Complex.exp (L l) - Complex.exp (L' l)) + (b i - b' i)‖
        ≤ ‖∑ l, (c i l : ℂ) * (Complex.exp (L l) - Complex.exp (L' l))‖ + ‖b i - b' i‖ :=
          norm_add_le _ _
      _ ≤ β * wt (f i) + β := add_le_add hsum hbi
      _ ≤ 2 * β * wt (f i) := by nlinarith

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start} {C : ℝ} {Pw : ℕ} {w εmin : ℝ}

/-- The row bounds of the triangular system at one real part. -/
private def RowBounds (F : FlagSignature m k) (P : FreePath F) (A : ℝ) (u : ℝ) : Prop :=
  ∀ i, i ∉ Set.range F.freeNode → ∀ l, F.coefficient i l ≠ 0 →
    Real.exp (P.referenceLog l u + 1) * (∑ l', |F.coefficient i l'|) ≤ A * P.referenceLog i u ∧
      4 * A * wt (P.referenceLog l u) ≤ Real.sqrt (P.referenceLog i u)

private theorem pow_div_le {f : ℝ} (hf : 1 ≤ f) {n : ℕ} (hn : 1 ≤ n) : 1 / f ^ n ≤ 1 / f := by
  apply one_div_le_one_div_of_le (by linarith)
  calc f = f ^ 1 := (pow_one f).symm
    _ ≤ f ^ n := pow_le_pow_right₀ hf hn

/-- Compatibility from close backgrounds. -/
private theorem compat_of_backgrounds (hw : 4 ≤ width) {S0 : ℝ} {J : ℕ} (hJ : 2 ≤ J) {β0 A : ℝ}
    (hβ0 : 0 ≤ β0) (hA : 0 ≤ A)
    (hreg : ∀ u, S0 < u → Regime H C Pw w εmin u)
    (hrow : ∀ u, S0 < u → RowBounds F P A u)
    (hnum : ∀ u, S0 < u → ∀ i : Fin m,
      8 * β0 * 4 ^ (J + 1) * Real.sqrt (P.referenceLog i u) ≤ P.referenceLog i u)
    (hbg : ∀ (σ : Bool) (j : Fin m) (h : j.val + 1 < m) (u : ℝ), S0 < u → ∀ t, 0 ≤ t →
      t ≤ 2 / P.rate j u → ∀ i, j.val + 1 ≤ i.val → i ∉ Set.range F.freeNode →
      ‖(D σ ⟨j.val + 1, h⟩).background (atHeight σ u t) i -
        (D σ j).background (atHeight σ u t) i‖ ≤ β0 * t ^ (J + 1)) :
    BandCompatible H S0 := by
  intro σ j h u hu t ht0 ht2
  set j' : Fin m := ⟨j.val + 1, h⟩ with hj'
  have hjj' : j < j' := by simp [hj', Fin.lt_def]
  have hR := hreg u hu
  have hΛj := hR.rate_pos' j
  have hta : |t| ≤ 2 / P.rate j u := by rw [abs_of_nonneg ht0]; exact ht2
  have hr := in_range hR hw hta
  have hzj : atHeight σ u t ∈ (D σ j).domain := mem_det H σ j hR.start_lt hr
  -- the point is also in the range of band `j'`
  have hΛ' : P.rate j' u < P.rate j u := hR.rate_lt hjj'
  have hΛ'0 := hR.rate_pos' j'
  have hta' : |t| ≤ 2 / P.rate j' u :=
    hta.trans (div_le_div_of_nonneg_left (by norm_num) hΛ'0 hΛ'.le)
  have hr' := in_range hR hw hta'
  have hzj' : atHeight σ u t ∈ (D σ j').domain := mem_det H σ j' hR.start_lt hr'
  set z := atHeight σ u t with hz
  have he := hR.err
  -- the bound at the node `j'`
  have hf : ∀ i, 1 ≤ P.referenceLog i u := fun i => by have := hR.f_ge i; linarith
  have ht4 : t ≤ 4 / P.referenceLog j u := by
    have h1 := hR.rate_lower j
    have hf0 : 0 < P.referenceLog j u := by linarith [hf j]
    calc t ≤ 2 / P.rate j u := ht2
      _ ≤ 2 / (P.referenceLog j u / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h1
      _ = 4 / P.referenceLog j u := by field_simp; norm_num
  -- the smallness of `β0 t^(J+1) wt(f_i)` for later nodes
  have hsmall_gen : ∀ i, j ≤ i → 2 * (β0 * t ^ (J + 1)) * wt (P.referenceLog i u) ≤
      1 / 4 * t := by
    intro i hji
    have hfi := hf i
    have hfj := hf j
    have hfij : P.referenceLog i u ≤ P.referenceLog j u := hR.ref_le hji
    have hn := hnum u hu j
    have hsq : Real.sqrt (P.referenceLog i u) ≤ Real.sqrt (P.referenceLog j u) :=
      Real.sqrt_le_sqrt hfij
    have hwt : wt (P.referenceLog i u) ≤ P.referenceLog j u * Real.sqrt (P.referenceLog j u) :=
      mul_le_mul hfij hsq (Real.sqrt_nonneg _) (by linarith)
    have htJ : t ^ (J + 1) ≤ t * (4 / P.referenceLog j u) ^ J := by
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 ht4 J) ht0
    set fj := P.referenceLog j u
    have hfj0 : 0 < fj := by linarith
    -- `(4/fj)^J · fj √fj ≤ 4^J √fj / fj`
    have hJ' : (4 / fj) ^ J * (fj * Real.sqrt fj) ≤ 4 ^ (J + 1) * Real.sqrt fj / fj := by
      rw [div_pow]
      have h1 : fj * fj ≤ fj ^ J := by
        calc fj * fj = fj ^ 2 := by ring
          _ ≤ fj ^ J := pow_le_pow_right₀ hfj hJ
      have hsj := Real.sqrt_nonneg fj
      have hpJ : 0 < fj ^ J := by positivity
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hpJ hfj0]
      have : (4 : ℝ) ^ J * (fj * Real.sqrt fj) * fj ≤ 4 ^ J * Real.sqrt fj * fj ^ J := by
        have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (4 : ℝ) ^ J * Real.sqrt fj by positivity)
        nlinarith
      have h4 : (4 : ℝ) ^ J * Real.sqrt fj * fj ^ J ≤ 4 ^ (J + 1) * Real.sqrt fj * fj ^ J := by
        apply mul_le_mul_of_nonneg_right _ hpJ.le
        apply mul_le_mul_of_nonneg_right _ hsj
        rw [pow_succ]; nlinarith [pow_pos (show (0 : ℝ) < 4 by norm_num) J]
      linarith
    have hn' : 2 * β0 * (4 ^ (J + 1) * Real.sqrt fj / fj) ≤ 1 / 4 := by
      rw [show 2 * β0 * (4 ^ (J + 1) * Real.sqrt fj / fj) =
        (8 * β0 * 4 ^ (J + 1) * Real.sqrt fj) / fj / 4 by ring]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      rw [div_le_one hfj0]; exact hn
    calc 2 * (β0 * t ^ (J + 1)) * wt (P.referenceLog i u)
        ≤ 2 * (β0 * (t * (4 / fj) ^ J)) * (fj * Real.sqrt fj) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htJ hβ0)
            (by norm_num)) hwt (wt_nonneg (by linarith)) (by positivity)
      _ = t * (2 * β0 * ((4 / fj) ^ J * (fj * Real.sqrt fj))) := by ring
      _ ≤ t * (2 * β0 * (4 ^ (J + 1) * Real.sqrt fj / fj)) := by
          apply mul_le_mul_of_nonneg_left _ ht0
          exact mul_le_mul_of_nonneg_left hJ' (by positivity)
      _ ≤ t * (1 / 4) := mul_le_mul_of_nonneg_left hn' ht0
      _ = 1 / 4 * t := by ring
  have ht1 : t ≤ 1 := by
    have := hR.f_ge j
    have : 4 / P.referenceLog j u ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  -- propagation through the triangular system
  have hprop := triangular_propagation F.coefficient F.triangular
    (fun i => i ∈ Set.range F.freeNode)
    (fun i => (D σ j').logarithm i z) (fun i => (D σ j).logarithm i z)
    (fun i => (D σ j').background z i) (fun i => (D σ j).background z i)
    (fun i => P.referenceLog i u) j' (β0 * t ^ (J + 1)) A
    (by
      intro i _ hfr
      obtain ⟨l, rfl⟩ := hfr
      show (D σ j').logarithm (F.freeNode l) z = (D σ j).logarithm (F.freeNode l) z
      rw [(D σ j').free_identity z hzj' l, (D σ j).free_identity z hzj l])
    (by
      intro i _ hfr
      exact ⟨(D σ j').dependency_identity z hzj' i hfr, (D σ j).dependency_identity z hzj i hfr⟩)
    (by
      intro i hi hfr
      exact hbg σ j h u hu t ht0 ht2 i (by simpa [hj', Fin.le_def] using hi) hfr)
    (by
      intro i hi
      have hji : j ≤ i := le_trans hjj'.le hi
      have h1 := rl_close H σ hji hR.start_lt hr
      have h2 := (abs_le.1 h1).2
      show ((D σ j).logarithm i (atHeight σ u t)).re ≤ P.referenceLog i u + 1
      have : rl (D σ j) σ i u t = ((D σ j).logarithm i (atHeight σ u t)).re := rfl
      linarith)
    (by
      intro i _ hfr l hl
      exact hrow u hu i hfr l hl)
    hf (mul_nonneg hβ0 (pow_nonneg ht0 _)) hA
    (by
      intro i hi
      have := hsmall_gen i (le_trans hjj'.le hi)
      linarith)
  have hd := hprop j' le_rfl
  have hfin := hsmall_gen j' hjj'.le
  -- conclude for the signed phase
  have hgap : 5 ≤ P.rate j u - P.rate j' u := by
    have := hR.gap_rate_lower hjj'; have := hR.gap_ge hjj'; linarith
  have hth : th (D σ j') σ j' u t - th (D σ j) σ j' u t ≤
      ‖(D σ j').logarithm j' z - (D σ j).logarithm j' z‖ := by
    have : th (D σ j') σ j' u t - th (D σ j) σ j' u t =
        lateralSign σ * ((D σ j').logarithm j' z - (D σ j).logarithm j' z).im := by
      simp only [th, lg, Complex.sub_im]; ring
    rw [this]
    calc lateralSign σ * ((D σ j').logarithm j' z - (D σ j).logarithm j' z).im
        ≤ |lateralSign σ * ((D σ j').logarithm j' z - (D σ j).logarithm j' z).im| := le_abs_self _
      _ = |((D σ j').logarithm j' z - (D σ j).logarithm j' z).im| := by
          rw [abs_mul, abs_lateralSign, one_mul]
      _ ≤ _ := Complex.abs_im_le_norm _
  have : t * 1 ≤ t * (P.rate j u - P.rate j' u) := mul_le_mul_of_nonneg_left (by linarith) ht0
  linarith

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint Hilbert16.FlagPaths
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J N : ℕ} {V : ControlledPathVariations X J}

private theorem eventually_exp_ge (F0 : ℝ) : ∀ᶠ u in atTop, F0 ≤ Real.exp u := by
  filter_upwards [eventually_ge_atTop F0] with u hu
  have := Real.add_one_le_exp u; linarith

/-- The regime holds uniformly on a tail of anchors. -/
private theorem uniform_regime (hA : Saturated A) (hJ : 1 ≤ J) (U : UniformPathEstimates V N)
    {w εmin : ℝ} (hw : 0 < w) (hε : 0 < εmin) :
    Tail (startOf V) (fun q u => ∀ h : U.first ≤ q,
      Regime (U.estimate q h) U.constant U.polylogPower w εmin u) := by
  have hall : ∀ i, Good V 1 i := good_all hA le_rfl hJ
  have hC0 : 0 ≤ U.constant := U.constant_positive.le
  obtain ⟨F0, hF0⟩ := eventually_atTop.1 (eventually_Qf m hC0 hε U.polylogPower (w := w))
  obtain ⟨G0, hG0⟩ := eventually_atTop.1 (eventually_Qg m hC0 hw hε U.polylogPower)
  obtain ⟨u0, hu0⟩ := eventually_atTop.1 (U.error.tends_zero.eventually
    (ge_mem_nhds (show (0 : ℝ) < 1 / 100 by norm_num)))
  obtain ⟨u1, hu1⟩ := eventually_atTop.1 (eventually_exp_ge F0)
  have h1 : Tail (startOf V) (fun q u => ∀ i, Real.exp u ≤ pathLog V q i u) :=
    Tail.all fun i => (hall i).exp_le
  have h2 : Tail (startOf V) (fun q u => ∀ p : Fin m × Fin m, p.1 < p.2 →
      G0 ≤ gapFun V q p.1 p.2 u) := by
    apply Tail.all
    intro p
    by_cases hp : p.1 < p.2
    · exact ((hall p.1).gap_large p.2 hp G0).mono fun q u _ h _ => h
    · exact Tail.of_forall fun q u _ h => absurd h hp
  have h3 := Tail.start_ge (tendsto_startOf V) (max u0 u1)
  refine ((h1.and h2).and h3).mono fun q u hu ⟨⟨hexp, hgap⟩, hst⟩ hq => ?_
  refine ⟨hu, ?_, fun i => ?_, fun i l hil => ?_⟩
  · exact ((U.error_bound q hq u).trans (hu0 u (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hst))))
  · apply hF0
    exact (hu1 u (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hst))).trans (hexp i)
  · exact hG0 _ (hgap (i, l) hil)

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint Hilbert16.FlagPaths
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-- A common bound for the inverse leading coefficients. -/
private def invLeadMass (F : FlagSignature m k) : ℝ :=
  ∑ i, ∑ l, if F.coefficient i l = 0 then 0 else 4 / (3 * |F.coefficient i l|)

/-- The row constant. -/
private def rowConst (F : FlagSignature m k) : ℝ :=
  Real.exp 1 * (∑ i, ∑ l, |F.coefficient i l|) * invLeadMass F

private theorem invLeadMass_nonneg (F : FlagSignature m k) : 0 ≤ invLeadMass F :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => by split_ifs <;> positivity

private theorem rowConst_nonneg (F : FlagSignature m k) : 0 ≤ rowConst F := by
  unfold rowConst
  have := invLeadMass_nonneg F
  have : 0 ≤ ∑ i, ∑ l, |F.coefficient i l| :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  positivity

private theorem inv_lead_le (F : FlagSignature m k) {i l : Fin m} (hc : 0 < F.coefficient i l) :
    4 / (3 * F.coefficient i l) ≤ invLeadMass F := by
  unfold invLeadMass
  have h1 : (if F.coefficient i l = 0 then 0 else 4 / (3 * |F.coefficient i l|)) =
      4 / (3 * F.coefficient i l) := by
    rw [if_neg hc.ne', abs_of_pos hc]
  have h2 := Finset.single_le_sum (f := fun l' => if F.coefficient i l' = 0 then (0 : ℝ) else
      4 / (3 * |F.coefficient i l'|)) (fun l' _ => by split_ifs <;> positivity)
    (Finset.mem_univ l)
  have h3 := Finset.single_le_sum (f := fun i' => ∑ l', if F.coefficient i' l' = 0 then (0 : ℝ)
      else 4 / (3 * |F.coefficient i' l'|))
    (fun i' _ => Finset.sum_nonneg fun l' _ => by split_ifs <;> positivity) (Finset.mem_univ i)
  rw [h1] at h2
  linarith

private theorem row_mass_le (F : FlagSignature m k) (i : Fin m) :
    ∑ l, |F.coefficient i l| ≤ ∑ i', ∑ l, |F.coefficient i' l| :=
  Finset.single_le_sum (f := fun i' => ∑ l, |F.coefficient i' l|)
    (fun i' _ => Finset.sum_nonneg fun l _ => abs_nonneg _) (Finset.mem_univ i)

/-- `c · wt y ≤ √x` for `1 ≤ y ≤ log (a x)` and large `x`. -/
private theorem eventually_wt_log_le (a c : ℝ) (ha : 0 < a) :
    ∀ᶠ x in atTop, ∀ y, 1 ≤ y → y ≤ Real.log (a * x) → c * wt y ≤ Real.sqrt x := by
  set c1 := 1 + |Real.log a| with hc1
  have hc10 : 1 ≤ c1 := by have := abs_nonneg (Real.log a); linarith
  have hp := Real.tendsto_log_atTop.eventually
    ((tendsto_id.atTop_div_const (show (0 : ℝ) < 2 by norm_num)).eventually
      (Hilbert16.FlagPaths.eventually_poly_le_exp (4 * |c| * c1 ^ 2) 2))
  filter_upwards [hp, eventually_ge_atTop (1 : ℝ)] with x hx hx1 y hy1 hyl
  simp only [Function.comp_def, id] at hx
  have hx0 : 0 < x := by linarith
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hsx : Real.sqrt x = Real.exp (Real.log x / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx0]; ring_nf
  have hy2 : y ≤ c1 * (1 + Real.log x) := by
    refine hyl.trans ?_
    rw [Real.log_mul ha.ne' hx0.ne']
    have := le_abs_self (Real.log a)
    nlinarith
  have hwt : wt y ≤ y ^ 2 := by
    unfold wt
    have : Real.sqrt y ≤ y := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    nlinarith
  have hy0 : 0 ≤ y := by linarith
  have hsq : y ^ 2 ≤ c1 ^ 2 * (1 + Real.log x) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hy0 hy2 2
  have h4 : (1 + Real.log x) ^ 2 ≤ 4 * (1 + Real.log x / 2) ^ 2 := by nlinarith
  have hc : c * wt y ≤ |c| * wt y :=
    mul_le_mul_of_nonneg_right (le_abs_self c) (wt_nonneg hy0)
  have hwt0 := wt_nonneg hy0
  calc c * wt y ≤ |c| * wt y := hc
    _ ≤ |c| * (c1 ^ 2 * (1 + Real.log x) ^ 2) :=
        mul_le_mul_of_nonneg_left (hwt.trans hsq) (abs_nonneg c)
    _ ≤ |c| * (c1 ^ 2 * (4 * (1 + Real.log x / 2) ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
        exact mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 4 * |c| * c1 ^ 2 * (1 + Real.log x / 2) ^ 2 := by ring
    _ ≤ Real.exp (Real.log x / 2) := hx
    _ = Real.sqrt x := hsx.symm

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint Hilbert16.FlagPaths
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J N : ℕ} {V : ControlledPathVariations X J}

/-- Row bounds hold uniformly on a tail of anchors. -/
private theorem uniform_rows (hA : Saturated A) (hJ : 1 ≤ J) :
    Tail (startOf V) (fun q u => RowBounds F (V.path q) (rowConst F) u) := by
  have hall : ∀ i, Good V 1 i := good_all hA le_rfl hJ
  set a := invLeadMass F + 1 with ha
  have ha0 : 0 < a := by have := invLeadMass_nonneg F; linarith
  obtain ⟨X1, hX1⟩ := eventually_atTop.1 (eventually_wt_log_le a (4 * rowConst F) ha0)
  -- uniform facts
  have hlead : Tail (startOf V) (fun q u => ∀ i (hi : i ∉ Set.range F.freeNode),
      3 / 4 * F.coefficient i (leadingOf i hi) * Real.exp (pathLog V q (leadingOf i hi) u) ≤
        pathLog V q i u) := by
    apply Tail.all; intro i
    by_cases hi : i ∉ Set.range F.freeNode
    · exact ((hall i).leading hi).mono fun q u _ h hi' => h.1
    · exact Tail.of_forall fun q u _ hi' => absurd hi' hi
  have hgap : Tail (startOf V) (fun q u => ∀ p : Fin m × Fin m, p.1 < p.2 →
      0 ≤ gapFun V q p.1 p.2 u) := by
    apply Tail.all; intro p
    by_cases hp : p.1 < p.2
    · exact ((hall p.1).gap_large p.2 hp 0).mono fun q u _ h _ => h
    · exact Tail.of_forall fun q u _ h => absurd h hp
  have hexp : Tail (startOf V) (fun q u => ∀ i, Real.exp u ≤ pathLog V q i u) :=
    Tail.all fun i => (hall i).exp_le
  have hst := Tail.start_ge (tendsto_startOf V) (max X1 1)
  refine (((hlead.and hgap).and hexp).and hst).mono fun q u hu ⟨⟨⟨hl, hg⟩, he⟩, hs⟩ => ?_
  intro i hi l hcl
  set ld := leadingOf i hi with hld
  have hLC : LeadingChild F i ld := leadingChild_leadingOf hi
  have hcpos : 0 < F.coefficient i ld := hLC.2.2.1
  have hlel : ld ≤ l := by
    by_contra h
    exact hcl (hLC.2.2.2 l (lt_of_not_ge h))
  have hfl_le : (V.path q).referenceLog l u ≤ (V.path q).referenceLog ld u := by
    rcases hlel.lt_or_eq with h | h
    · have := hg (ld, l) h; simp only [gapFun, pathLog] at this; linarith
    · rw [h]
  have hfx : ∀ i', max X1 1 ≤ (V.path q).referenceLog i' u := by
    intro i'
    have h1 := he i'
    have h2 : max X1 1 ≤ Real.exp u := by
      have := Real.add_one_le_exp u; linarith
    exact h2.trans h1
  have hfi1 : 1 ≤ (V.path q).referenceLog i u := (le_max_right _ _).trans (hfx i)
  have hfl1 : 1 ≤ (V.path q).referenceLog l u := (le_max_right _ _).trans (hfx l)
  have hli := hl i hi
  simp only [pathLog] at hli
  rw [← hld] at hli
  -- `e^{f_ld} ≤ (4/(3c)) f_i`
  have hexpld : Real.exp ((V.path q).referenceLog ld u) ≤
      4 / (3 * F.coefficient i ld) * (V.path q).referenceLog i u := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have hinv := inv_lead_le F hcpos
  have hmass := row_mass_le F i
  have hmass0 : 0 ≤ ∑ l', |F.coefficient i l'| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  constructor
  · -- `e^{f_l + 1} Σ|c| ≤ rowConst f_i`
    have h1 : Real.exp ((V.path q).referenceLog l u + 1) ≤
        Real.exp 1 * (4 / (3 * F.coefficient i ld) * (V.path q).referenceLog i u) := by
      rw [Real.exp_add, mul_comm]
      exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 hfl_le).trans hexpld) (by positivity)
    unfold rowConst
    calc Real.exp ((V.path q).referenceLog l u + 1) * (∑ l', |F.coefficient i l'|)
        ≤ Real.exp 1 * (4 / (3 * F.coefficient i ld) * (V.path q).referenceLog i u) *
          (∑ i', ∑ l', |F.coefficient i' l'|) :=
          mul_le_mul h1 hmass hmass0 (by positivity)
      _ ≤ Real.exp 1 * (invLeadMass F * (V.path q).referenceLog i u) *
          (∑ i', ∑ l', |F.coefficient i' l'|) := by
          apply mul_le_mul_of_nonneg_right _ (le_trans hmass0 hmass)
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
          exact mul_le_mul_of_nonneg_right hinv (by linarith)
      _ = _ := by ring
  · -- `4 rowConst wt(f_l) ≤ √f_i`
    apply hX1 _ ((le_max_left _ _).trans (hfx i)) _ hfl1
    calc (V.path q).referenceLog l u ≤ (V.path q).referenceLog ld u := hfl_le
      _ ≤ Real.log (4 / (3 * F.coefficient i ld) * (V.path q).referenceLog i u) := by
          rw [← Real.exp_le_exp, Real.exp_log (by positivity)]; exact hexpld
      _ ≤ Real.log (a * (V.path q).referenceLog i u) := by
          apply Real.log_le_log (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          rw [ha]; linarith

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint Hilbert16.FlagPaths
open Set Filter
open scoped Topology NNReal

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J N : ℕ} {V : ControlledPathVariations X J}

private theorem atHeight_eq_line (σ : Bool) (u t : ℝ) :
    atHeight σ u t = (u : ℂ) + Complex.I * ((lateralSign σ * t : ℝ) : ℂ) := by
  simp [atHeight]

/-- Two band determinations of a controlled variation have close backgrounds. -/
private theorem background_close (V : ControlledPathVariations X J) (q : ℕ) (hq : V.first ≤ q)
    (σ : Bool) {j j' : Fin m} {u t : ℝ}
    (hz : atHeight σ u t ∈ angularRange (V.path q) j V.width ((V.path q).anchor - B))
    (hz' : atHeight σ u t ∈ angularRange (V.path q) j' V.width ((V.path q).anchor - B))
    (i : Fin m) :
    ‖(V.determination q σ j').background (atHeight σ u t) i -
      (V.determination q σ j).background (atHeight σ u t) i‖ ≤
        2 * V.constant * |t| ^ (J + 1) := by
  have e1 := V.current_background q hq σ j i hz
  have e2 := V.current_background q hq σ j' i hz'
  simp only at e1 e2
  rw [← e1, ← e2]
  have hd1 := V.background_domain q hq σ j i hz
  have hd2 := V.background_domain q hq σ j' i hz'
  rw [atHeight_eq_line] at hd1 hd2 ⊢
  have c1 := (V.background q σ j i).comparison 0 (Nat.zero_le _) u (lateralSign σ * t) hd1
  have c2 := (V.background q σ j' i).comparison 0 (Nat.zero_le _) u (lateralSign σ * t) hd2
  simp only [realJet, Function.iterate_zero, id, Nat.sub_zero] at c1 c2
  have href : (V.background q σ j i).reference = (V.background q σ j' i).reference := by
    funext v; rw [V.real_background q σ j i v, V.real_background q σ j' i v]
  rw [href] at c1
  have hb1 := V.background_bound q σ j i
  have hb2 := V.background_bound q σ j' i
  have habs : |lateralSign σ * t| = |t| := by rw [abs_mul, abs_lateralSign, one_mul]
  rw [habs] at c1 c2
  have hp : 0 ≤ |t| ^ (J + 1) := by positivity
  calc ‖(V.background q σ j' i).value ((u : ℂ) + Complex.I * ((lateralSign σ * t : ℝ) : ℂ)) -
        (V.background q σ j i).value ((u : ℂ) + Complex.I * ((lateralSign σ * t : ℝ) : ℂ))‖
      ≤ ‖(V.background q σ j' i).value ((u : ℂ) + Complex.I * ((lateralSign σ * t : ℝ) : ℂ)) -
          realTaylor J (V.background q σ j' i).reference u (lateralSign σ * t)‖ +
        ‖(V.background q σ j i).value ((u : ℂ) + Complex.I * ((lateralSign σ * t : ℝ) : ℂ)) -
          realTaylor J (V.background q σ j' i).reference u (lateralSign σ * t)‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub
          ((V.background q σ j' i).value ((u : ℂ) + Complex.I * ((lateralSign σ * t : ℝ) : ℂ)))
          (realTaylor J (V.background q σ j' i).reference u (lateralSign σ * t))
          ((V.background q σ j i).value ((u : ℂ) + Complex.I * ((lateralSign σ * t : ℝ) : ℂ)))
        rwa [norm_sub_rev (realTaylor J _ u _)] at this
    _ ≤ (V.background q σ j' i).constant * |t| ^ (J + 1) +
        (V.background q σ j i).constant * |t| ^ (J + 1) := add_le_add c2 c1
    _ ≤ V.constant * |t| ^ (J + 1) + V.constant * |t| ^ (J + 1) :=
        add_le_add (mul_le_mul_of_nonneg_right hb2 hp) (mul_le_mul_of_nonneg_right hb1 hp)
    _ = 2 * V.constant * |t| ^ (J + 1) := by ring

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint Hilbert16.FlagPaths
open Set Filter
open scoped Topology NNReal

variable {m k : ℕ} {F : FlagSignature m k}

private theorem tendsto_gapSum {P : FreePath F} {D : Bool → Fin m → BandDetermination P} {N : ℕ}
    {width start : ℝ} (H : PathEstimates P D N width start) {C : ℝ} (hC : 0 ≤ C) (Pw : ℕ) :
    Tendsto (gapSum C Pw P) atTop (𝓝 0) := by
  have hterm : ∀ p : Fin m × Fin m, Tendsto (fun u => if p.1 < p.2 then
      |gapRatio C Pw (P.referenceLog p.1 u - P.referenceLog p.2 u)| else 0) atTop (𝓝 0) := by
    intro p
    by_cases hp : p.1 < p.2
    · simp only [hp, if_true]
      have h := (tendsto_gapRatio hC Pw).comp (H.gap_diverges p.1 p.2 hp)
      have := (continuous_abs.tendsto (0 : ℝ)).comp h
      simpa [Function.comp_def] using this
    · simp only [hp, if_false]; exact tendsto_const_nhds
  have hs := tendsto_finsetSum (Finset.univ : Finset (Fin m × Fin m)) (fun p _ => hterm p)
  simp only [Finset.sum_const_zero] at hs
  exact hs

/-- If all gaps are at least `M`, the gap sum is controlled by the gap ratios beyond `M`. -/
private theorem gapSum_le_of_gaps {C : ℝ} {Pw : ℕ} {P : FreePath F} {u M η : ℝ} (hη : 0 ≤ η)
    (hM : ∀ G, M ≤ G → |gapRatio C Pw G| ≤ η)
    (hgap : ∀ i l : Fin m, i < l → M ≤ P.referenceLog i u - P.referenceLog l u) :
    gapSum C Pw P u ≤ (Fintype.card (Fin m × Fin m) : ℝ) * η := by
  unfold gapSum
  calc (∑ p : Fin m × Fin m, if p.1 < p.2 then
        |gapRatio C Pw (P.referenceLog p.1 u - P.referenceLog p.2 u)| else 0)
      ≤ ∑ _p : Fin m × Fin m, η := by
        apply Finset.sum_le_sum
        intro p _
        split_ifs with hp
        · exact hM _ (hgap p.1 p.2 hp)
        · exact hη
    _ = (Fintype.card (Fin m × Fin m) : ℝ) * η := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable {A : FlagSequence F} {B : ℝ} {X : ExplicitFlagPaths A B} {J N : ℕ}
  {V : ControlledPathVariations X J}

/-- An index after which every path starts beyond `u`. -/
private def startIdx (V : ControlledPathVariations X J) (u : ℝ) : ℕ :=
  Classical.choose (eventually_atTop.1 ((tendsto_startOf V).eventually (eventually_ge_atTop u)))

private theorem startIdx_spec (V : ControlledPathVariations X J) (u : ℝ) :
    ∀ q, startIdx V u ≤ q → u ≤ startOf V q :=
  Classical.choose_spec (eventually_atTop.1 ((tendsto_startOf V).eventually
    (eventually_ge_atTop u)))

/-- The paths of the tail that have started before `u`. -/
private def pathsBefore (V : ControlledPathVariations X J) (first : ℕ) (u : ℝ) : Finset ℕ :=
  (Finset.range (startIdx V u)).filter (fun q => first ≤ q ∧ startOf V q < u)

private theorem mem_pathsBefore {first q : ℕ} {u : ℝ} (hq : first ≤ q) (hu : startOf V q < u) :
    q ∈ pathsBefore V first u := by
  unfold pathsBefore
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨?_, hq, hu⟩
  by_contra h
  have := startIdx_spec V u q (not_lt.1 h)
  linarith

/-- The largest gap sum among the started paths. -/
private def gapSupNN (V : ControlledPathVariations X J) (C : ℝ) (Pw : ℕ) (first : ℕ) (u : ℝ) : ℝ≥0 :=
  (pathsBefore V first u).sup
    (fun q => (⟨gapSum C Pw (V.path q) u, gapSum_nonneg C Pw (V.path q) u⟩ : ℝ≥0))

/-- The largest gap sum among the started paths, as a real number. -/
private def gapSup (V : ControlledPathVariations X J) (C : ℝ) (Pw : ℕ) (first : ℕ) (u : ℝ) : ℝ :=
  (gapSupNN V C Pw first u : ℝ)

private theorem gapSup_nonneg (C : ℝ) (Pw : ℕ) (first : ℕ) (u : ℝ) : 0 ≤ gapSup V C Pw first u :=
  NNReal.coe_nonneg _

private theorem le_gapSup {C : ℝ} {Pw : ℕ} {first q : ℕ} {u : ℝ} (hq : first ≤ q)
    (hu : startOf V q < u) : gapSum C Pw (V.path q) u ≤ gapSup V C Pw first u := by
  unfold gapSup gapSupNN
  have := Finset.le_sup (f := fun q => (⟨gapSum C Pw (V.path q) u,
    gapSum_nonneg C Pw (V.path q) u⟩ : ℝ≥0)) (mem_pathsBefore hq hu)
  exact_mod_cast this

/-- The largest gap sum tends to zero. -/
private theorem tendsto_gapSup (U : UniformPathEstimates V N) {C : ℝ} (hC : 0 ≤ C) (Pw : ℕ)
    {first : ℕ} (hfirst : U.first ≤ first)
    (hgaps : ∀ M, Tail (startOf V) (fun q u => ∀ i l : Fin m, i < l →
      M ≤ (V.path q).referenceLog i u - (V.path q).referenceLog l u)) :
    Tendsto (gapSup V C Pw first) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun u => lt_of_lt_of_le ha (gapSup_nonneg C Pw first u),
    fun a ha => ?_⟩
  set c := (Fintype.card (Fin m × Fin m) : ℝ) with hc
  set η := a / (2 * (c + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hcη : (c + 1) * η < a := by
    rw [hη]
    have hc0 : 0 ≤ c := by positivity
    have : (c + 1) * (a / (2 * (c + 1))) = a / 2 := by field_simp
    rw [this]; linarith
  -- a threshold for the gap ratios
  have hlim := (continuous_abs.tendsto (0 : ℝ)).comp (tendsto_gapRatio hC Pw)
  simp only [Function.comp_def, abs_zero] at hlim
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hlim.eventually (ge_mem_nhds hη0))
  obtain ⟨q2, hq2⟩ := hgaps M
  -- the finitely many early paths
  have hearly : ∀ᶠ u in atTop, ∀ q ∈ Finset.Ico first q2, gapSum C Pw (V.path q) u ≤ η := by
    rw [Filter.eventually_all_finset]
    intro q hq
    have hq1 : U.first ≤ q := hfirst.trans (Finset.mem_Ico.1 hq).1
    exact (tendsto_gapSum (U.estimate q hq1) hC Pw).eventually (ge_mem_nhds hη0)
  filter_upwards [hearly] with u hu
  have hsup : gapSup V C Pw first u ≤ (c + 1) * η := by
    have hc0 : (0 : ℝ) ≤ (c + 1) * η := by positivity
    have key : gapSupNN V C Pw first u ≤ ⟨(c + 1) * η, hc0⟩ := by
      apply Finset.sup_le
      intro q hq
      apply Subtype.mk_le_mk.2
      show gapSum C Pw (V.path q) u ≤ (c + 1) * η
      unfold pathsBefore at hq
      rw [Finset.mem_filter] at hq
      obtain ⟨-, hfq, hsq⟩ := hq
      by_cases h2 : q2 ≤ q
      · have := gapSum_le_of_gaps hη0.le (fun G hG => hM G hG) (hq2 q h2 u hsq)
        rw [← hc] at this; nlinarith
      · have := hu q (Finset.mem_Ico.2 ⟨hfq, not_le.1 h2⟩)
        have hc0' : 0 ≤ c := by positivity
        nlinarith
    exact NNReal.coe_le_coe.2 key
  linarith

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint Hilbert16.FlagPaths
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J N : ℕ} {V : ControlledPathVariations X J}

/-- Node values are eventually large enough for the background comparison. -/
private theorem uniform_num (hA : Saturated A) (hJ : 1 ≤ J) (c : ℝ) :
    Tail (startOf V) (fun q u => ∀ i : Fin m,
      c * Real.sqrt ((V.path q).referenceLog i u) ≤ (V.path q).referenceLog i u) := by
  have hall : ∀ i, Good V 1 i := good_all hA le_rfl hJ
  have hexp : Tail (startOf V) (fun q u => ∀ i, Real.exp u ≤ pathLog V q i u) :=
    Tail.all fun i => (hall i).exp_le
  refine (hexp.and (Tail.start_ge (tendsto_startOf V) (c ^ 2 + 1))).mono
    fun q u _ ⟨he, hs⟩ i => ?_
  have hf : c ^ 2 + 1 ≤ (V.path q).referenceLog i u := by
    have := Real.add_one_le_exp u; have := he i; simp only [pathLog] at this; linarith
  have hf0 : 0 ≤ (V.path q).referenceLog i u := by nlinarith
  have hs := Real.sqrt_nonneg ((V.path q).referenceLog i u)
  have hss := Real.sq_sqrt hf0
  have hcs : c ≤ Real.sqrt ((V.path q).referenceLog i u) := by
    rcases le_or_gt c 0 with h | h
    · linarith
    · rw [show c = Real.sqrt (c ^ 2) from (Real.sqrt_sq h.le).symm]
      exact Real.sqrt_le_sqrt (by linarith)
  calc c * Real.sqrt ((V.path q).referenceLog i u)
      ≤ Real.sqrt ((V.path q).referenceLog i u) * Real.sqrt ((V.path q).referenceLog i u) :=
        mul_le_mul_of_nonneg_right hcs hs
    _ = (V.path q).referenceLog i u := Real.mul_self_sqrt hf0

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint Hilbert16.FlagPaths
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J N : ℕ} {V : ControlledPathVariations X J}

/-- The common error modulus of a tail. -/
private def tailError (U : UniformPathEstimates V N) (first : ℕ) (hfirst : U.first ≤ first)
    (hgaps : ∀ M, Tail (startOf V) (fun q u => ∀ i l : Fin m, i < l →
      M ≤ (V.path q).referenceLog i u - (V.path q).referenceLog l u)) : VanishingModulus where
  value u := U.error.value u + (U.exceptional_error 8).value u +
    gapSup V U.constant U.polylogPower first u
  nonnegative u := by
    have := U.error.nonnegative u; have := (U.exceptional_error 8).nonnegative u
    have := gapSup_nonneg (V := V) U.constant U.polylogPower first u; linarith
  tends_zero := by
    have h1 := U.error.tends_zero
    have h2 := (U.exceptional_error 8).tends_zero
    have h3 := tendsto_gapSup U U.constant_positive.le U.polylogPower hfirst hgaps
    simpa using (h1.add h2).add h3

/-- Uniform contours for a saturated sequence and Taylor order at least two. -/
private theorem uniform_contours_of_saturated (U : UniformPathEstimates V N) (hB : 0 < B)
    (weight power : ℝ) (hweight : 0 < weight) (hpower : 2 ≤ power ∧ power ≤ 4)
    (epsilonCeiling : Fin m → ℝ) (hepsilon : ∀ j, 0 < epsilonCeiling j)
    (hA : Saturated A) (hJ : 2 ≤ J) :
    Nonempty (UniformContourConstruction U weight power epsilonCeiling) := by
  have hJ1 : 1 ≤ J := by omega
  set ε : Fin m → ℝ := fun j => min (epsilonCeiling j) (1 / 2) with hεdef
  have hεpos : ∀ j, 0 < ε j := fun j => by
    simp only [hεdef]; have := hepsilon j; positivity
  obtain ⟨hmin0, hminh, hminle⟩ := posMin_spec hεpos
  have hεle : ∀ j, ε j ≤ 1 / 2 := fun j => min_le_right _ _
  have hεc : ∀ j, ε j ≤ epsilonCeiling j := fun j => min_le_left _ _
  set w := max weight (dominanceWeight F) with hwdef
  have hw2 : 2 ≤ w := le_trans (dominanceWeight_ge F) (le_max_right _ _)
  set β0 := 2 * V.constant with hβ0
  have hβ00 : 0 ≤ β0 := by have := V.constant_positive; rw [hβ0]; positivity
  have tR := uniform_regime hA hJ1 U (w := w) (by linarith) hmin0
  have tRow := uniform_rows (V := V) hA hJ1
  have tNum := uniform_num (V := V) hA hJ1 (8 * β0 * 4 ^ (J + 1))
  obtain ⟨q1, hq1⟩ := (tR.and tRow).and tNum
  have hall : ∀ i, Good V 1 i := good_all hA le_rfl hJ1
  have hgaps : ∀ M, Tail (startOf V) (fun q u => ∀ i l : Fin m, i < l →
      M ≤ (V.path q).referenceLog i u - (V.path q).referenceLog l u) := by
    intro M
    have : Tail (startOf V) (fun q u => ∀ p : Fin m × Fin m, p.1 < p.2 →
        M ≤ gapFun V q p.1 p.2 u) := by
      apply Tail.all; intro p
      by_cases hp : p.1 < p.2
      · exact ((hall p.1).gap_large p.2 hp M).mono fun q u _ h _ => h
      · exact Tail.of_forall fun q u _ h => absurd h hp
    exact this.mono fun q u _ h i l hil => h (i, l) hil
  set first := max U.first q1 with hfirstdef
  have hfirst : U.first ≤ first := le_max_left _ _
  have hfq1 : ∀ q, first ≤ q → q1 ≤ q := fun q h => (le_max_right _ _).trans h
  set E := tailError U first hfirst hgaps with hE
  -- the standing setup of each path of the tail
  let T : ∀ q (h : first ≤ q), Setup (U.estimate q (hfirst.trans h)) := fun q h =>
    { C := U.constant, Pw := U.polylogPower, w := w, K := power, ε := ε, εmin := posMin ε,
      S0 := startOf V q, hC := U.bound q _, hP := U.polylog_bound q _, hw := V.width_large,
      hwt := hw2, hK2 := hpower.1, hK4 := hpower.2, hεmin := hmin0, hεh := hminh,
      hε := fun j => ⟨hminle j, hεle j⟩, hS0 := le_refl _,
      regime := fun u hu => (hq1 q (hfq1 q h) u hu).1.1 (hfirst.trans h) }
  have hcompat : ∀ q (h : first ≤ q), BandCompatible (U.estimate q (hfirst.trans h)) (T q h).S0 := by
    intro q h
    refine compat_of_backgrounds V.width_large hJ hβ00 (rowConst_nonneg F)
      (fun u hu => (T q h).regime u hu) (fun u hu => (hq1 q (hfq1 q h) u hu).1.2)
      (fun u hu => (hq1 q (hfq1 q h) u hu).2) ?_
    intro σ j hj u hu t ht0 ht2 i hji hfr
    have hR := (T q h).regime u hu
    have hΛ := hR.rate_pos' j
    set j' : Fin m := ⟨j.val + 1, hj⟩
    have hjj' : j < j' := by simp [j', Fin.lt_def]
    have hΛ' := hR.rate_lt hjj'
    have hΛ'0 := hR.rate_pos' j'
    have hta : |t| ≤ 2 / (V.path q).rate j u := by rw [abs_of_nonneg ht0]; exact ht2
    have hr : atHeight σ u t ∈ angularRange (V.path q) j V.width ((V.path q).anchor - B) :=
      (mem_angularRange_atHeight σ).2 ⟨hR.start_lt, in_range hR V.width_large hta⟩
    have hta' : |t| ≤ 2 / (V.path q).rate j' u :=
      hta.trans (div_le_div_of_nonneg_left (by norm_num) hΛ'0 hΛ'.le)
    have hr' : atHeight σ u t ∈ angularRange (V.path q) j' V.width ((V.path q).anchor - B) :=
      (mem_angularRange_atHeight σ).2 ⟨hR.start_lt, in_range hR V.width_large hta'⟩
    have := background_close V q (U.first_after.trans (hfirst.trans h)) σ hr hr' i
    rw [abs_of_nonneg ht0] at this
    exact this
  have hdom : ∀ r j, 0 < F.coefficient r j → (∀ l, l < j → F.coefficient r l = 0) →
      2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ w := fun r j hpos _ =>
    (dominanceWeight_dom F r j hpos).trans (le_max_right _ _)
  have hEc : ∀ q (h : first ≤ q), ErrorControl (T q h) E := by
    intro q h
    refine ⟨fun u hu => ?_, fun u hu => ?_, fun u hu i l hil => ?_⟩
    · show (U.estimate q _).error.value u ≤ U.error.value u + (U.exceptional_error 8).value u +
        gapSup V U.constant U.polylogPower first u
      have := U.error_bound q (hfirst.trans h) u
      have := (U.exceptional_error 8).nonnegative u
      have := gapSup_nonneg (V := V) U.constant U.polylogPower first u
      linarith
    · show ((U.estimate q _).exceptional_error 8).value u ≤ U.error.value u +
        (U.exceptional_error 8).value u + gapSup V U.constant U.polylogPower first u
      have := U.exceptional_error_bound q (hfirst.trans h) 8 u
      have := U.error.nonnegative u
      have := gapSup_nonneg (V := V) U.constant U.polylogPower first u
      linarith
    · show gapRatio U.constant U.polylogPower ((V.path q).referenceLog i u -
          (V.path q).referenceLog l u) ≤ U.error.value u + (U.exceptional_error 8).value u +
        gapSup V U.constant U.polylogPower first u
      have h1 := gapRatio_le_gapSum U.constant U.polylogPower (V.path q) u hil
      have h2 := le_gapSup (V := V) (C := U.constant) (Pw := U.polylogPower) h hu
      have := U.error.nonnegative u
      have := (U.exceptional_error 8).nonnegative u
      linarith
  have hS : ∀ q (h : first ≤ q), (T q h).S0 < (V.path q).anchor - B / 2 := by
    intro q h; show (V.path q).anchor - B < (V.path q).anchor - B / 2; linarith
  have hSP : ∀ q (h : first ≤ q), (V.path q).start ≤ (V.path q).anchor - B / 2 := by
    intro q h; have := V.backstep q; linarith
  exact ⟨{
    first := first
    first_after := hfirst
    construction := fun q h => (T q h).contour (hcompat q h) (hS q h) (hSP q h) hdom E (hEc q h)
      weight (le_max_left _ _) epsilonCeiling hεc (fun j hj => min_eq_left hj)
    constant := U.constant + V.width + 100
    constant_positive := by have := U.constant_positive; have := V.width_large; linarith
    bound := fun q h => le_refl _
    error := E
    error_bound := fun q h u => le_refl _
    polylogPower := U.polylogPower
    bufferPower := 8
    polylog_bound := fun q h => le_refl _
    buffer_bound := fun q h => le_refl _
    anchor_room := fun q h σ j hj => by
      have := ((T q h).geometry (hcompat q h) (hS q h) (hSP q h) hdom E (hEc q h)).root_ray j hj σ
        (V.path q).anchor (by show (V.path q).anchor - B / 2 < (V.path q).anchor; linarith)
      exact this }⟩

end

section

open Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.FlagContours
open Set Filter
open scoped Topology

/-- The uniform contour construction of a saturated sequence, with its rooms
starting at `anchor - B / 2` and the side weight `max weight (dominanceWeight F)`. -/
private theorem exists_uniformContours_seed {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F}
    {B : ℝ} {X : ExplicitFlagPaths A B} {J N : ℕ} {V : ControlledPathVariations X J}
    (U : UniformPathEstimates V N) (hB : 0 < B)
    (weight power : ℝ) (hweight : 0 < weight) (hpower : 2 ≤ power ∧ power ≤ 4)
    (epsilonCeiling : Fin m → ℝ) (hepsilon : ∀ j, 0 < epsilonCeiling j)
    (hA : Saturated A) (hJ : 2 ≤ J) :
    ∃ W : UniformContourConstruction U weight power epsilonCeiling,
      ∀ q h, (W.construction q h).geometry.commonStart = (V.path q).anchor - B / 2 ∧
        (W.construction q h).geometry.sideWeight = max weight (dominanceWeight F) := by
  have hJ1 : 1 ≤ J := by omega
  set ε : Fin m → ℝ := fun j => min (epsilonCeiling j) (1 / 2) with hεdef
  have hεpos : ∀ j, 0 < ε j := fun j => by
    simp only [hεdef]; have := hepsilon j; positivity
  obtain ⟨hmin0, hminh, hminle⟩ := posMin_spec hεpos
  have hεle : ∀ j, ε j ≤ 1 / 2 := fun j => min_le_right _ _
  have hεc : ∀ j, ε j ≤ epsilonCeiling j := fun j => min_le_left _ _
  set w := max weight (dominanceWeight F) with hwdef
  have hw2 : 2 ≤ w := le_trans (dominanceWeight_ge F) (le_max_right _ _)
  set β0 := 2 * V.constant with hβ0
  have hβ00 : 0 ≤ β0 := by have := V.constant_positive; rw [hβ0]; positivity
  have tR := uniform_regime hA hJ1 U (w := w) (by linarith) hmin0
  have tRow := uniform_rows (V := V) hA hJ1
  have tNum := uniform_num (V := V) hA hJ1 (8 * β0 * 4 ^ (J + 1))
  obtain ⟨q1, hq1⟩ := (tR.and tRow).and tNum
  have hall : ∀ i, Good V 1 i := good_all hA le_rfl hJ1
  have hgaps : ∀ M, Tail (startOf V) (fun q u => ∀ i l : Fin m, i < l →
      M ≤ (V.path q).referenceLog i u - (V.path q).referenceLog l u) := by
    intro M
    have : Tail (startOf V) (fun q u => ∀ p : Fin m × Fin m, p.1 < p.2 →
        M ≤ gapFun V q p.1 p.2 u) := by
      apply Tail.all; intro p
      by_cases hp : p.1 < p.2
      · exact ((hall p.1).gap_large p.2 hp M).mono fun q u _ h _ => h
      · exact Tail.of_forall fun q u _ h => absurd h hp
    exact this.mono fun q u _ h i l hil => h (i, l) hil
  set first := max U.first q1 with hfirstdef
  have hfirst : U.first ≤ first := le_max_left _ _
  have hfq1 : ∀ q, first ≤ q → q1 ≤ q := fun q h => (le_max_right _ _).trans h
  set E := tailError U first hfirst hgaps with hE
  -- the standing setup of each path of the tail
  let T : ∀ q (h : first ≤ q), Setup (U.estimate q (hfirst.trans h)) := fun q h =>
    { C := U.constant, Pw := U.polylogPower, w := w, K := power, ε := ε, εmin := posMin ε,
      S0 := startOf V q, hC := U.bound q _, hP := U.polylog_bound q _, hw := V.width_large,
      hwt := hw2, hK2 := hpower.1, hK4 := hpower.2, hεmin := hmin0, hεh := hminh,
      hε := fun j => ⟨hminle j, hεle j⟩, hS0 := le_refl _,
      regime := fun u hu => (hq1 q (hfq1 q h) u hu).1.1 (hfirst.trans h) }
  have hcompat : ∀ q (h : first ≤ q), BandCompatible (U.estimate q (hfirst.trans h)) (T q h).S0 := by
    intro q h
    refine compat_of_backgrounds V.width_large hJ hβ00 (rowConst_nonneg F)
      (fun u hu => (T q h).regime u hu) (fun u hu => (hq1 q (hfq1 q h) u hu).1.2)
      (fun u hu => (hq1 q (hfq1 q h) u hu).2) ?_
    intro σ j hj u hu t ht0 ht2 i hji hfr
    have hR := (T q h).regime u hu
    have hΛ := hR.rate_pos' j
    set j' : Fin m := ⟨j.val + 1, hj⟩
    have hjj' : j < j' := by simp [j', Fin.lt_def]
    have hΛ' := hR.rate_lt hjj'
    have hΛ'0 := hR.rate_pos' j'
    have hta : |t| ≤ 2 / (V.path q).rate j u := by rw [abs_of_nonneg ht0]; exact ht2
    have hr : atHeight σ u t ∈ angularRange (V.path q) j V.width ((V.path q).anchor - B) :=
      (mem_angularRange_atHeight σ).2 ⟨hR.start_lt, in_range hR V.width_large hta⟩
    have hta' : |t| ≤ 2 / (V.path q).rate j' u :=
      hta.trans (div_le_div_of_nonneg_left (by norm_num) hΛ'0 hΛ'.le)
    have hr' : atHeight σ u t ∈ angularRange (V.path q) j' V.width ((V.path q).anchor - B) :=
      (mem_angularRange_atHeight σ).2 ⟨hR.start_lt, in_range hR V.width_large hta'⟩
    have := background_close V q (U.first_after.trans (hfirst.trans h)) σ hr hr' i
    rw [abs_of_nonneg ht0] at this
    exact this
  have hdom : ∀ r j, 0 < F.coefficient r j → (∀ l, l < j → F.coefficient r l = 0) →
      2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ w := fun r j hpos _ =>
    (dominanceWeight_dom F r j hpos).trans (le_max_right _ _)
  have hEc : ∀ q (h : first ≤ q), ErrorControl (T q h) E := by
    intro q h
    refine ⟨fun u hu => ?_, fun u hu => ?_, fun u hu i l hil => ?_⟩
    · show (U.estimate q _).error.value u ≤ U.error.value u + (U.exceptional_error 8).value u +
        gapSup V U.constant U.polylogPower first u
      have := U.error_bound q (hfirst.trans h) u
      have := (U.exceptional_error 8).nonnegative u
      have := gapSup_nonneg (V := V) U.constant U.polylogPower first u
      linarith
    · show ((U.estimate q _).exceptional_error 8).value u ≤ U.error.value u +
        (U.exceptional_error 8).value u + gapSup V U.constant U.polylogPower first u
      have := U.exceptional_error_bound q (hfirst.trans h) 8 u
      have := U.error.nonnegative u
      have := gapSup_nonneg (V := V) U.constant U.polylogPower first u
      linarith
    · show gapRatio U.constant U.polylogPower ((V.path q).referenceLog i u -
          (V.path q).referenceLog l u) ≤ U.error.value u + (U.exceptional_error 8).value u +
        gapSup V U.constant U.polylogPower first u
      have h1 := gapRatio_le_gapSum U.constant U.polylogPower (V.path q) u hil
      have h2 := le_gapSup (V := V) (C := U.constant) (Pw := U.polylogPower) h hu
      have := U.error.nonnegative u
      have := (U.exceptional_error 8).nonnegative u
      linarith
  have hS : ∀ q (h : first ≤ q), (T q h).S0 < (V.path q).anchor - B / 2 := by
    intro q h; show (V.path q).anchor - B < (V.path q).anchor - B / 2; linarith
  have hSP : ∀ q (h : first ≤ q), (V.path q).start ≤ (V.path q).anchor - B / 2 := by
    intro q h; have := V.backstep q; linarith
  exact ⟨{
    first := first
    first_after := hfirst
    construction := fun q h => (T q h).contour (hcompat q h) (hS q h) (hSP q h) hdom E (hEc q h)
      weight (le_max_left _ _) epsilonCeiling hεc (fun j hj => min_eq_left hj)
    constant := U.constant + V.width + 100
    constant_positive := by have := U.constant_positive; have := V.width_large; linarith
    bound := fun q h => le_refl _
    error := E
    error_bound := fun q h u => le_refl _
    polylogPower := U.polylogPower
    bufferPower := 8
    polylog_bound := fun q h => le_refl _
    buffer_bound := fun q h => le_refl _
    anchor_room := fun q h σ j hj => by
      have := ((T q h).geometry (hcompat q h) (hS q h) (hSP q h) hdom E (hEc q h)).root_ray j hj σ
        (V.path q).anchor (by show (V.path q).anchor - B / 2 < (V.path q).anchor; linarith)
      exact this }, fun q h => ⟨rfl, rfl⟩⟩

end

end AimedContours

section

open Set Filter Hilbert16.Blueprint

/-- A band room with its lower boundary raised to `lo`, its side width reduced to
`w`, and its top cut at twice `w` above the side. -/
private theorem bandRoom_exists_cut {sign : Bool} (B : BandRoom sign) (w lo : ℝ → ℝ)
    (hw : Continuous w) (hlo : Continuous lo) (hwpos : ∀ u, B.start < u → 0 < w u)
    (hwle : ∀ u, B.start < u → w u ≤ B.sideWidth u)
    (hlolt : ∀ u, B.start < u → lo u < B.good u - B.collarWidth u) :
    ∃ B' : BandRoom sign, B'.start = B.start ∧ B'.lower = (fun u => max (B.lower u) (lo u)) ∧
      B'.good = B.good ∧ B'.side = B.side ∧
      B'.upper = (fun u => min (B.upper u) (B.side u + 2 * w u)) ∧
      B'.collarWidth = B.collarWidth ∧ B'.sideWidth = w := by
  let B' : BandRoom sign := {
    B with
    lower := fun u => max (B.lower u) (lo u)
    upper := fun u => min (B.upper u) (B.side u + 2 * w u)
    sideWidth := w
    continuous_lower := B.continuous_lower.max hlo
    continuous_upper := B.continuous_upper.min
      (B.continuous_side.add (continuous_const.mul hw))
    side_positive := hwpos
    ordered := by
      intro u hu
      have hB := B.ordered u hu
      have hwle' := hwle u hu
      have hlolt' := hlolt u hu
      constructor
      · exact max_lt hB.1 hlolt'
      constructor
      · have hside : B.side u - B.sideWidth u ≤ B.side u - w u := by
          linarith
        exact hB.2.1.trans_le hside
      · apply lt_min
        · have hside : B.side u + w u ≤ B.side u + B.sideWidth u := by
            linarith
          exact lt_of_le_of_lt hside hB.2.2
        · have hwpos' := hwpos u hu
          linarith
  }
  exact ⟨B', rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end

section

open Set Filter Hilbert16.Blueprint

private theorem angularGeometry_exists_withRooms_local {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) (R : (sign : Bool) → Fin m → BandRoom sign)
    (bp : ℕ) (hbp : G.bufferPower ≤ bp)
    (hstart : ∀ sign j, (R sign j).start = G.commonStart)
    (hgood : ∀ sign j, (R sign j).good = (G.room sign j).good)
    (hside : ∀ sign j, (R sign j).side = (G.room sign j).side)
    (hcollar : ∀ sign j, (R sign j).collarWidth = (G.room sign j).collarWidth)
    (hdom : ∀ sign j, (R sign j).domain ⊆ (G.room sign j).domain)
    (hsw : ∀ sign j u, G.commonStart < u →
      (R sign j).sideWidth u ≤ (G.room sign j).sideWidth u)
    (hswl : ∀ sign j u, G.commonStart < u →
      1 / (G.constant * P.rate j u * (1 + P.referenceLog j u) ^ bp) ≤ (R sign j).sideWidth u)
    (hentering : ∀ sign (j : Fin m) (h : 0 < j.val) u, G.commonStart < u →
      (R sign j).lower u =
        (R sign ⟨j.val - 1, by omega⟩).good u -
          (R sign ⟨j.val - 1, by omega⟩).collarWidth u)
    (hentering_overlap : ∀ (sign : Bool) (j : Fin m) (h : 0 < j.val),
      (R sign ⟨j.val - 1, by omega⟩).collar ⊆ (R sign j).domain)
    (hfringe_overlap : ∀ (sign : Bool) (j : Fin m) (h : j.val + 1 < m),
      (R sign j).fringe ⊆ (R sign ⟨j.val + 1, h⟩).domain)
    (hroot : ∀ j : Fin m, j.val = 0 → ∀ (sign : Bool) (u : ℝ),
      G.commonStart < u → (u : ℂ) ∈ (R sign j).domain)
    (hfirst : ∀ j : Fin m, j.val = 0 → ∀ (sign : Bool) (u : ℝ),
      G.commonStart < u → -(R sign j).lower u ≤ (R (!sign) j).good u) :
    ∃ G' : AngularGeometry P, G'.room = R ∧
      G'.commonStart = G.commonStart ∧ G'.determination = G.determination ∧
      G'.sideWeight = G.sideWeight ∧ G'.sidePower = G.sidePower ∧ G'.epsilon = G.epsilon ∧
      G'.constant = G.constant ∧ G'.error = G.error ∧ G'.jetOrder = G.jetOrder ∧
      G'.polylogPower = G.polylogPower ∧ G'.bufferPower = bp := by
  have hroomStart : ∀ sign j u, (R sign j).start < u → (G.room sign j).start < u := by
    intro sign j u hu
    rw [G.common_start sign j]
    rw [hstart sign j] at hu
    exact hu
  have hcollarSub : ∀ sign j, (R sign j).collar ⊆ (G.room sign j).collar := by
    intro sign j z hz
    rcases hz with ⟨hzdom, hclose⟩
    refine ⟨hdom sign j hzdom, ?_⟩
    simpa only [hgood sign j, hcollar sign j] using hclose
  have hfringeSub : ∀ sign j, (R sign j).fringe ⊆ (G.room sign j).fringe := by
    intro sign j z hz
    rcases hz with ⟨hzdom, ⟨hbelowGood, hbelowSide⟩⟩
    refine ⟨hdom sign j hzdom, ?_⟩
    exact ⟨by simpa only [hgood sign j, hcollar sign j] using hbelowGood,
      by simpa only [hside sign j] using hbelowSide⟩
  let G' : AngularGeometry P := {
    G with
    room := R
    common_start := hstart
    domain_inside := fun sign j z hz => G.domain_inside sign j (hdom sign j hz)
    path_domain := fun sign j z hz => G.path_domain sign j (hdom sign j hz)
    bufferPower := bp
    reference_positive := fun sign j i u hu =>
      G.reference_positive sign j i u (hroomStart sign j u hu)
    real_rate_bounds := fun sign j i u hu =>
      G.real_rate_bounds sign j i u (hroomStart sign j u hu)
    real_rate_order := fun sign j i l u hu hil =>
      G.real_rate_order sign j i l u (hroomStart sign j u hu) hil
    real_gap_bounds := fun sign j i l u hu hil =>
      G.real_gap_bounds sign j i l u (hroomStart sign j u hu) hil
    relative_gap_speed := fun sign j i h u hu =>
      G.relative_gap_speed sign j i h u (hroomStart sign j u hu)
    reference_jet_bounds := fun sign j i r u hr hrle hu =>
      G.reference_jet_bounds sign j i r u hr hrle (hroomStart sign j u hu)
    gap_jet_bounds := fun sign j i l r u hil hr hrle hu =>
      G.gap_jet_bounds sign j i l r u hil hr hrle (hroomStart sign j u hu)
    second_rate_small := fun sign j i u hu =>
      G.second_rate_small sign j i u (hroomStart sign j u hu)
    angular_width := fun sign j z hz => G.angular_width sign j z (hdom sign j hz)
    angular_real := fun sign j i z hji hz => G.angular_real sign j i z hji (hdom sign j hz)
    angular_imaginary := fun sign j i z hji hz =>
      G.angular_imaginary sign j i z hji (hdom sign j hz)
    angular_gap := fun sign j i l z hji hil hz =>
      G.angular_gap sign j i l z hji hil (hdom sign j hz)
    angular_speed := fun sign j i z hji hz => G.angular_speed sign j i z hji (hdom sign j hz)
    vertical_real_speed := fun sign j i z hji hz =>
      G.vertical_real_speed sign j i z hji (hdom sign j hz)
    horizontal_phase := fun sign j => (G.horizontal_phase sign j).imp fun _ =>
      Exists.imp fun _ h z hz hU => h z (hdom sign j hz) hU
    free_path_jets := fun sign j l r z hjl hr hz =>
      G.free_path_jets sign j l r z hjl hr (hdom sign j hz)
    collar_width_lower := fun sign j u hu =>
      by
        simpa only [hcollar sign j] using
          G.collar_width_lower sign j u (hroomStart sign j u hu)
    collar_width_upper := fun sign j u hu =>
      by
        simpa only [hcollar sign j] using
          G.collar_width_upper sign j u (hroomStart sign j u hu)
    collar_width_quarter := fun sign j u hu => by
      simpa only [hcollar sign j] using G.collar_width_quarter sign j u (hroomStart sign j u hu)
    side_width_lower := fun sign j u hu =>
      hswl sign j u (by rw [← hstart sign j]; exact hu)
    rates_positive := fun sign j u hu => G.rates_positive sign j u (hroomStart sign j u hu)
    good_equation := by
      intro sign j u hu
      simpa only [hgood sign j] using
        G.good_equation sign j u (hroomStart sign j u hu)
    good_phase := by
      intro sign j u hu
      simpa only [hgood sign j] using G.good_phase sign j u (hroomStart sign j u hu)
    side_equation := by
      intro sign j u hu
      simpa only [hside sign j] using G.side_equation sign j u (hroomStart sign j u hu)
    side_approximation := fun sign j z hz =>
      G.side_approximation sign j z (hdom sign j hz)
    good_cost := fun sign j z hz => G.good_cost sign j z (hcollarSub sign j hz)
    retained_buffer := by
      intro sign j i z hij hz
      have hu := hroomStart sign j z.re hz.1
      have hlog := G.reference_positive sign j i z.re hu
      have hbase : 1 ≤ 1 + P.referenceLog i z.re := by linarith
      have hpow : (1 + P.referenceLog i z.re) ^ G.bufferPower ≤
          (1 + P.referenceLog i z.re) ^ bp := pow_le_pow_right₀ hbase hbp
      have hquot : P.scale i z.re / (1 + P.referenceLog i z.re) ^ bp ≤
          P.scale i z.re / (1 + P.referenceLog i z.re) ^ G.bufferPower :=
        div_le_div_of_nonneg_left (Real.exp_nonneg _) (pow_pos (by linarith) _ ) hpow
      exact hquot.trans (G.retained_buffer sign j i z hij (hdom sign j hz))
    side_buffer := fun sign j z hz => G.side_buffer sign j z (hfringeSub sign j hz)
    later_ratio := fun sign j i l z hji hil hz =>
      G.later_ratio sign j i l z hji hil (hfringeSub sign j hz)
    later_join_cost := fun sign j i z hji hz =>
      G.later_join_cost sign j i z hji (hcollarSub sign j hz)
    exceptional_speed_bound := fun sign j h z hz =>
      G.exceptional_speed_bound sign j h z (hdom sign j hz)
    exceptional_large_speed := fun sign j h u hu hlarge =>
      G.exceptional_large_speed sign j h u (hroomStart sign j u hu) hlarge
    entering_boundary := hentering
    contours_nested := by
      intro sign j hj u hu
      have hOld := G.contours_nested sign j hj u hu
      calc
        (R sign j).side u + (R sign j).sideWidth u ≤
            (G.room sign j).side u + (G.room sign j).sideWidth u := by
          rw [hside sign j]
          exact add_le_add le_rfl (hsw sign j u hu)
        _ < (G.room sign ⟨j.val + 1, hj⟩).good u -
            (G.room sign ⟨j.val + 1, hj⟩).collarWidth u := hOld
        _ = (R sign ⟨j.val + 1, hj⟩).good u -
            (R sign ⟨j.val + 1, hj⟩).collarWidth u := by
          rw [hgood sign ⟨j.val + 1, hj⟩, hcollar sign ⟨j.val + 1, hj⟩]
    inward_positive := by
      intro sign j z hz hbelow
      have hbelowOld : signedHeight sign z < (G.room sign j).side z.re := by
        simpa only [hside sign j] using hbelow
      exact G.inward_positive sign j z (hdom sign j hz) hbelowOld
    inward_buffer := by
      intro sign j z hz hbelow
      have hbelowOld : signedHeight sign z ≤ (G.room sign j).side z.re := by
        simpa only [hside sign j] using hbelow
      simpa using G.inward_buffer sign j z (hdom sign j hz) hbelowOld
    entering_overlap := hentering_overlap
    fringe_overlap := hfringe_overlap
    first_lower := fun j hj sign u hu => hfirst j hj sign u hu
    root_ray := by
      intro j hj sign u hu
      exact hroot j hj sign u (by rw [← hstart sign j]; exact hu)
  }
  refine ⟨G', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact ⟨rfl, rfl⟩

/-- The chart cut of an angular geometry keeps the real points of its rooms. -/
private theorem angularGeometry_exists_chartCut_real {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) :
    ∃ G' : AngularGeometry P,
      G'.commonStart = G.commonStart ∧ G'.determination = G.determination ∧
      G'.sideWeight = G.sideWeight ∧ G'.sidePower = G.sidePower ∧ G'.epsilon = G.epsilon ∧
      G'.constant = G.constant ∧ G'.error = G.error ∧ G'.jetOrder = G.jetOrder ∧
      G'.polylogPower = G.polylogPower ∧ G'.bufferPower = max G.bufferPower 6 ∧
      (∀ sign j, (G'.room sign j).good = (G.room sign j).good ∧
        (G'.room sign j).domain ⊆ (G.room sign j).domain) ∧
      (∀ sign j u, G'.commonStart < u →
        (G'.room sign j).upper u ≤ (G'.room sign j).side u + 2 * (G'.room sign j).sideWidth u ∧
        (G'.room sign j).sideWidth u ≤
          2 / (G'.constant * P.rate j u * (1 + P.referenceLog j u) ^ G'.bufferPower)) ∧
      (∀ sign (j : Fin m), j.val = 0 → ∀ u, G'.commonStart < u →
        -(1 / P.rate j u) ≤ (G'.room sign j).lower u) ∧
      ∀ sign j z, z ∈ (G.room sign j).domain → z.im = 0 → z ∈ (G'.room sign j).domain := by
    let bp : ℕ := max G.bufferPower 6
    let lam : Fin m → ℝ → ℝ := fun j u => max (P.rate j u) (1 / G.constant)
    let w : Fin m → ℝ → ℝ := fun j u =>
      1 / (G.constant * lam j u * (max (1 + P.referenceLog j u) 1) ^ bp)
    let lo : Bool → Fin m → ℝ → ℝ := fun sign j u =>
      if j.val = 0 then -(1 / lam j u) else (G.room sign j).lower u
    have hbp : G.bufferPower ≤ bp := by
      dsimp [bp]
      exact le_max_left _ _
    have hlamcont (j : Fin m) : Continuous (lam j) := by
      dsimp [lam]
      exact (Hilbert16.FlagContours.rate_continuous P j).max continuous_const
    have hlampos (j : Fin m) (u : ℝ) : 0 < lam j u := by
      dsimp [lam]
      exact lt_of_lt_of_le (div_pos one_pos G.constant_positive) (le_max_right _ _)
    have hbasecont (j : Fin m) : Continuous (fun u => max (1 + P.referenceLog j u) 1) := by
      exact (continuous_const.add (P.referenceLog_smooth j).continuous).max continuous_const
    have hdencont (j : Fin m) :
        Continuous (fun u => G.constant * lam j u * (max (1 + P.referenceLog j u) 1) ^ bp) := by
      exact (continuous_const.mul (hlamcont j)).mul ((hbasecont j).pow bp)
    have hdenpos (j : Fin m) (u : ℝ) :
        0 < G.constant * lam j u * (max (1 + P.referenceLog j u) 1) ^ bp := by
      have hbase : 0 < max (1 + P.referenceLog j u) 1 :=
        lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      exact mul_pos (mul_pos G.constant_positive (hlampos j u)) (pow_pos hbase bp)
    have hwcont (j : Fin m) : Continuous (w j) := by
      dsimp [w]
      exact continuous_const.div (hdencont j) (fun u => (hdenpos j u).ne')
    have hloCont (sign : Bool) (j : Fin m) : Continuous (lo sign j) := by
      by_cases hj : j.val = 0
      · simp only [lo, hj, ↓reduceIte]
        exact (continuous_const.div (hlamcont j) (fun u => (hlampos j u).ne')).neg
      · simp only [lo, hj, ↓reduceIte]
        exact (G.room sign j).continuous_lower
    have hbaseEq (sign : Bool) (j : Fin m) (u : ℝ)
        (hu : G.commonStart < u) : max (1 + P.referenceLog j u) 1 = 1 + P.referenceLog j u := by
      apply max_eq_left
      have hroom : (G.room sign j).start < u := by rw [G.common_start]; exact hu
      have hlog := G.reference_positive sign j j u hroom
      linarith
    have hlamEq (sign : Bool) (j : Fin m) (u : ℝ)
        (hu : G.commonStart < u) : lam j u = P.rate j u := by
      have hroom : (G.room sign j).start < u := by rw [G.common_start]; exact hu
      have hlog := G.reference_positive sign j j u hroom
      have hrate := (G.real_rate_bounds sign j j u hroom).1
      have hdiv : 1 / G.constant < P.referenceLog j u / G.constant :=
        div_lt_div_of_pos_right hlog G.constant_positive
      dsimp [lam]
      exact max_eq_left (hdiv.le.trans hrate)
    have hwpos (j : Fin m) (u : ℝ) : 0 < w j u := by
      dsimp [w]
      exact div_pos one_pos (hdenpos j u)
    have hwle (sign : Bool) (j : Fin m) (u : ℝ) (hu : G.commonStart < u) :
        w j u ≤ (G.room sign j).sideWidth u := by
      have hroom : (G.room sign j).start < u := by rw [G.common_start]; exact hu
      have hlog := G.reference_positive sign j j u hroom
      have hrate := (G.real_rate_bounds sign j j u hroom).1
      have hratePos := G.rates_positive sign j u hroom
      have hpow : (1 + P.referenceLog j u) ^ G.bufferPower ≤
          (1 + P.referenceLog j u) ^ bp :=
        pow_le_pow_right₀ (by linarith) hbp
      have hden : G.constant * P.rate j u * (1 + P.referenceLog j u) ^ G.bufferPower ≤
          G.constant * P.rate j u * (1 + P.referenceLog j u) ^ bp :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg G.constant_positive.le hratePos.le)
      have hrecip :
          1 / (G.constant * P.rate j u * (1 + P.referenceLog j u) ^ bp) ≤
            1 / (G.constant * P.rate j u * (1 + P.referenceLog j u) ^ G.bufferPower) :=
        one_div_le_one_div_of_le
          (mul_pos (mul_pos G.constant_positive hratePos) (pow_pos (by linarith) _)) hden
      dsimp [w]
      rw [hlamEq sign j u hu, hbaseEq sign j u hu]
      exact hrecip.trans (G.side_width_lower sign j u hroom)
    have hlolt (sign : Bool) (j : Fin m) (u : ℝ) (hu : G.commonStart < u) :
        lo sign j u < (G.room sign j).good u - (G.room sign j).collarWidth u := by
      have hroom : (G.room sign j).start < u := by rw [G.common_start]; exact hu
      by_cases hj : j.val = 0
      · have hc := (G.room sign j).collar_small u hroom
        have hgood : 0 < (G.room sign j).good u - (G.room sign j).collarWidth u := by
          linarith
        have hnegative : -(1 / lam j u) < 0 := neg_lt_zero.mpr (one_div_pos.mpr (hlampos j u))
        simpa [lo, hj] using hnegative.trans hgood
      · have hord := (G.room sign j).ordered u hroom
        simpa [lo, hj] using hord.1
    let cut (sign : Bool) (j : Fin m) :=
      bandRoom_exists_cut (G.room sign j) (w j) (lo sign j) (hwcont j) (hloCont sign j)
        (fun u hu => hwpos j u)
        (fun u hu => hwle sign j u (by rw [← G.common_start sign j]; exact hu))
        (fun u hu => hlolt sign j u (by rw [← G.common_start sign j]; exact hu))
    let R : (sign : Bool) → Fin m → BandRoom sign := fun sign j => Classical.choose (cut sign j)
    have hR (sign : Bool) (j : Fin m) := Classical.choose_spec (cut sign j)
    have hstart : ∀ sign j, (R sign j).start = G.commonStart := by
      intro sign j
      exact (hR sign j).1.trans (G.common_start sign j)
    have hgood : ∀ sign j, (R sign j).good = (G.room sign j).good := by
      intro sign j
      rcases hR sign j with ⟨_, _, hg, _, _, _, _⟩
      exact hg
    have hside : ∀ sign j, (R sign j).side = (G.room sign j).side := by
      intro sign j
      rcases hR sign j with ⟨_, _, _, hs, _, _, _⟩
      exact hs
    have hcollar : ∀ sign j, (R sign j).collarWidth = (G.room sign j).collarWidth := by
      intro sign j
      rcases hR sign j with ⟨_, _, _, _, _, hc, _⟩
      exact hc
    have hdom : ∀ sign j, (R sign j).domain ⊆ (G.room sign j).domain := by
      intro sign j z hz
      rcases hR sign j with ⟨hs, hl, _, _, hu, _, _⟩
      change (R sign j).start < z.re ∧ (R sign j).lower z.re <
        signedHeight sign z ∧ signedHeight sign z < (R sign j).upper z.re at hz
      rw [hs, hl, hu] at hz
      exact ⟨hz.1, (le_max_left _ _).trans_lt hz.2.1, hz.2.2.trans_le (min_le_left _ _)⟩
    have hsw : ∀ sign j u, G.commonStart < u →
        (R sign j).sideWidth u ≤ (G.room sign j).sideWidth u := by
      intro sign j u hu
      rcases hR sign j with ⟨_, _, _, _, _, _, hw⟩
      rw [hw]
      exact hwle sign j u hu
    have hswl : ∀ sign j u, G.commonStart < u →
        1 / (G.constant * P.rate j u * (1 + P.referenceLog j u) ^ bp) ≤ (R sign j).sideWidth u := by
      intro sign j u hu
      rcases hR sign j with ⟨_, _, _, _, _, _, hw⟩
      rw [hw]
      dsimp [w]
      rw [hlamEq sign j u hu, hbaseEq sign j u hu]
    have hentering : ∀ sign (j : Fin m) (hj : 0 < j.val) u, G.commonStart < u →
        (R sign j).lower u =
          (R sign ⟨j.val - 1, by omega⟩).good u -
            (R sign ⟨j.val - 1, by omega⟩).collarWidth u := by
      intro sign j hj u hu
      let p : Fin m := ⟨j.val - 1, by omega⟩
      rcases hR sign j with ⟨_, hl, _, _, _, _, _⟩
      rw [hl]
      have hjne : j.val ≠ 0 := by omega
      simp only [lo, if_neg hjne]
      rw [G.entering_boundary sign j hj u hu]
      rw [hgood sign p, hcollar sign p]
      simp [p]
    have hcutAbove : ∀ sign j u, G.commonStart < u →
        (G.room sign j).good u - (G.room sign j).collarWidth u <
          (G.room sign j).side u + 2 * w j u := by
      intro sign j u hu
      have hroom : (G.room sign j).start < u := by rw [G.common_start]; exact hu
      have hord := (G.room sign j).ordered u hroom
      have hc := (G.room sign j).collar_positive u hroom
      have hw := hwpos j u
      have hsidew := (G.room sign j).side_positive u hroom
      have hgoodCollar := hord.2.1
      have hnear : (G.room sign j).good u - (G.room sign j).collarWidth u <
          (G.room sign j).good u + (G.room sign j).collarWidth u := by linarith
      have hfar : (G.room sign j).side u - (G.room sign j).sideWidth u <
          (G.room sign j).side u + 2 * w j u := by linarith
      exact hnear.trans (hgoodCollar.trans hfar)
    have henteringOverlap : ∀ (sign : Bool) (j : Fin m) (hj : 0 < j.val),
        (R sign ⟨j.val - 1, by omega⟩).collar ⊆ (R sign j).domain := by
      intro sign j hj z hz
      let p : Fin m := ⟨j.val - 1, by omega⟩
      have hzPrevDomain : z ∈ (G.room sign p).domain := hdom sign p hz.1
      have hzClose : |signedHeight sign z - (G.room sign p).good z.re| <
          (G.room sign p).collarWidth z.re := by
        have hzCloseR : |signedHeight sign z - (R sign p).good z.re| <
            (R sign p).collarWidth z.re := by
          change z ∈ (R sign p).domain ∧
            |signedHeight sign z - (R sign p).good z.re| < (R sign p).collarWidth z.re at hz
          exact hz.2
        rw [hgood sign p, hcollar sign p] at hzCloseR
        exact hzCloseR
      have hzOldCollar : z ∈ (G.room sign p).collar := ⟨hzPrevDomain, hzClose⟩
      have hzNextOld : z ∈ (G.room sign j).domain := G.entering_overlap sign j hj hzOldCollar
      rcases hzNextOld with ⟨hzStart, hzLower, hzUpper⟩
      have hu : G.commonStart < z.re := by rw [← G.common_start sign j]; exact hzStart
      have hordPrev := (G.room sign p).ordered z.re (by rw [G.common_start]; exact hu)
      have hheightPrev : signedHeight sign z <
          (G.room sign p).side z.re + (G.room sign p).sideWidth z.re := by
        have hclose := (abs_lt.mp hzClose).2
        have hwidth := (G.room sign p).side_positive z.re (by rw [G.common_start]; exact hu)
        linarith
      have hpnext : p.val + 1 < m := by dsimp [p]; omega
      have hnest := G.contours_nested sign p hpnext z.re hu
      have hpSucc : (⟨p.val + 1, hpnext⟩ : Fin m) = j := by
        apply Fin.ext
        dsimp [p]
        omega
      rw [hpSucc] at hnest
      have hheightNext : signedHeight sign z < (G.room sign j).side z.re + 2 * w j z.re :=
        (hheightPrev.trans hnest).trans (hcutAbove sign j z.re hu)
      rcases hR sign j with ⟨hs, hl, _, _, hup, _, _⟩
      have hlowerEq : (R sign j).lower z.re = (G.room sign j).lower z.re := by
        rw [hl]
        simp [lo, show j.val ≠ 0 by omega]
      change (R sign j).start < z.re ∧ (R sign j).lower z.re <
        signedHeight sign z ∧ signedHeight sign z < (R sign j).upper z.re
      rw [hs, hlowerEq, hup]
      exact ⟨hzStart, hzLower, lt_min hzUpper hheightNext⟩
    have hfringeOverlap : ∀ (sign : Bool) (j : Fin m) (hj : j.val + 1 < m),
        (R sign j).fringe ⊆ (R sign ⟨j.val + 1, hj⟩).domain := by
      intro sign j hj z hz
      let n : Fin m := ⟨j.val + 1, hj⟩
      have hzOwnDomain : z ∈ (G.room sign j).domain := hdom sign j hz.1
      have hzOldFringe : z ∈ (G.room sign j).fringe := by
        refine ⟨hzOwnDomain, ?_⟩
        constructor
        · simpa [hgood sign j, hcollar sign j] using hz.2.1
        · simpa [hside sign j] using hz.2.2
      have hzNextOld : z ∈ (G.room sign n).domain := G.fringe_overlap sign j hj hzOldFringe
      rcases hzNextOld with ⟨hzStart, hzLower, hzUpper⟩
      have hu : G.commonStart < z.re := by rw [← G.common_start sign n]; exact hzStart
      have hsideBound : signedHeight sign z ≤ (G.room sign j).side z.re := by
        simpa [hside sign j] using hz.2.2
      have hnest := G.contours_nested sign j hj z.re hu
      have hnextGood : (G.room sign n).good z.re - (G.room sign n).collarWidth z.re <
          (G.room sign n).side z.re + 2 * w n z.re := hcutAbove sign n z.re hu
      have hheightNext : signedHeight sign z < (G.room sign n).side z.re + 2 * w n z.re := by
        have hside : (G.room sign j).side z.re <
            (G.room sign n).good z.re - (G.room sign n).collarWidth z.re := by
          have hw := (G.room sign j).side_positive z.re (by rw [G.common_start]; exact hu)
          linarith
        exact (hsideBound.trans_lt (hside.trans hnextGood))
      rcases hR sign n with ⟨hs, hl, _, _, hup, _, _⟩
      have hlowerEq : (R sign n).lower z.re = (G.room sign n).lower z.re := by
        rw [hl]
        simp [lo, show n.val ≠ 0 by dsimp [n]; omega]
      change (R sign n).start < z.re ∧ (R sign n).lower z.re <
        signedHeight sign z ∧ signedHeight sign z < (R sign n).upper z.re
      rw [hs, hlowerEq, hup]
      exact ⟨hzStart, hzLower, lt_min hzUpper hheightNext⟩
    have hroot : ∀ j : Fin m, j.val = 0 → ∀ (sign : Bool) (u : ℝ),
        G.commonStart < u → (u : ℂ) ∈ (R sign j).domain := by
      intro j hj sign u hu
      have hroom : (G.room sign j).start < u := by rw [G.common_start]; exact hu
      have hzold := G.root_ray j hj sign u hroom
      rcases hzold with ⟨_, hlowOld, hupOld⟩
      have hzbounds : (G.room sign j).lower u < 0 ∧ 0 < (G.room sign j).upper u := by
        simpa [signedHeight] using And.intro hlowOld hupOld
      have hgood := (G.room sign j).collar_small u hroom
      have hord := (G.room sign j).ordered u hroom
      have hside : 0 < (G.room sign j).side u := by
        have hw := (G.room sign j).side_positive u hroom
        have hc := (G.room sign j).collar_positive u hroom
        have hgap := hord.2.1
        linarith
      have hlow : max ((G.room sign j).lower u) (lo sign j u) < 0 := by
        apply max_lt hzbounds.1
        simpa [lo, hj] using (neg_lt_zero.mpr (one_div_pos.mpr (hlampos j u)))
      have htop : 0 < (G.room sign j).side u + 2 * w j u := by
        nlinarith [hside, hwpos j u]
      have hup : 0 < min ((G.room sign j).upper u)
          ((G.room sign j).side u + 2 * w j u) := lt_min hzbounds.2 htop
      rcases hR sign j with ⟨hs, hl, _, _, hupp, _, _⟩
      change (R sign j).start < (u : ℂ).re ∧ (R sign j).lower (u : ℂ).re <
        signedHeight sign (u : ℂ) ∧ signedHeight sign (u : ℂ) < (R sign j).upper (u : ℂ).re
      rw [hs, hl, hupp]
      simp only [Complex.ofReal_re, Complex.ofReal_im, signedHeight, mul_zero]
      exact ⟨hroom, hlow, hup⟩
    have hfirst : ∀ j : Fin m, j.val = 0 → ∀ (sign : Bool) (u : ℝ),
        G.commonStart < u → -(R sign j).lower u ≤ (R (!sign) j).good u := by
      intro j hj sign u hu
      rcases hR sign j with ⟨_, hl, _, _, _, _, _⟩
      rw [hl, hgood (!sign) j]
      dsimp only
      have hold := G.first_lower j hj sign u hu
      have hmax := le_max_left ((G.room sign j).lower u) (lo sign j u)
      linarith
    obtain ⟨G', hroomEq, hcommon, hdetermination, hweight, hpower, hepsilon, hconstant,
        herror, hjet, hpolylog, hbuffer⟩ :=
      angularGeometry_exists_withRooms_local G R bp hbp hstart hgood hside hcollar hdom hsw hswl
        hentering henteringOverlap hfringeOverlap hroot hfirst
    refine ⟨G', hcommon, hdetermination, hweight, hpower, hepsilon, hconstant, herror,
      hjet, hpolylog, hbuffer, ?_, ?_, ?_, ?_⟩
    · intro sign j
      constructor
      · rw [hroomEq]
        exact hgood sign j
      · rw [hroomEq]
        exact hdom sign j
    · intro sign j u hu
      have hRwidth := hR sign j
      rcases hRwidth with ⟨_, _, _, hs, hup, _, hw⟩
      constructor
      · rw [hroomEq, hup, hs, hw]
        exact min_le_right _ _
      · rw [hroomEq, hw, hconstant, hbuffer]
        dsimp [w]
        rw [hlamEq sign j u (by rw [← hcommon]; exact hu),
          hbaseEq sign j u (by rw [← hcommon]; exact hu)]
        have hroom : (G.room sign j).start < u := by
          rw [G.common_start]
          exact (by rw [← hcommon]; exact hu)
        have hden : 0 < G.constant * P.rate j u *
            (1 + P.referenceLog j u) ^ bp := by
          exact mul_pos (mul_pos G.constant_positive (G.rates_positive sign j u hroom))
            (pow_pos (by linarith [G.reference_positive sign j j u hroom]) _)
        exact div_le_div_of_nonneg_right (by norm_num) hden.le
    · intro sign j hj u hu
      have huG : G.commonStart < u := by rw [hcommon] at hu; exact hu
      have hrate := hlamEq sign j u huG
      rw [hroomEq]
      calc
        -(1 / P.rate j u) = lo sign j u := by simp [lo, hj, hrate]
        _ ≤ (R sign j).lower u := by
          rcases hR sign j with ⟨_, hl, _, _, _, _, _⟩
          rw [hl]
          exact le_max_right _ _
    · intro sign j z hz him
      change (G.room sign j).start < z.re ∧
        (G.room sign j).lower z.re < signedHeight sign z ∧
        signedHeight sign z < (G.room sign j).upper z.re at hz
      have hheight : signedHeight sign z = 0 := by
        simp [signedHeight, him]
      have hlowOld : (G.room sign j).lower z.re < 0 := by
        simpa [hheight] using hz.2.1
      have hupOld : 0 < (G.room sign j).upper z.re := by
        simpa [hheight] using hz.2.2
      have hlow : max ((G.room sign j).lower z.re) (lo sign j z.re) < 0 := by
        by_cases hj : j.val = 0
        · apply max_lt hlowOld
          simpa [lo, hj] using
            (neg_lt_zero.mpr (one_div_pos.mpr (hlampos j z.re)))
        · simpa [lo, hj] using hlowOld
      have hroom : (G.room sign j).start < z.re := hz.1
      have hside : 0 < (G.room sign j).side z.re := by
        have hw := (G.room sign j).side_positive z.re hroom
        have hc := (G.room sign j).collar_positive z.re hroom
        have hgood := (G.room sign j).collar_small z.re hroom
        have hgap := ((G.room sign j).ordered z.re hroom).2.1
        linarith
      have htop : 0 < (G.room sign j).side z.re + 2 * w j z.re := by
        nlinarith [hside, hwpos j z.re]
      have hup : 0 < min ((G.room sign j).upper z.re)
          ((G.room sign j).side z.re + 2 * w j z.re) := lt_min hupOld htop
      rw [hroomEq]
      rcases hR sign j with ⟨hs, hl, _, _, hupp, _, _⟩
      change (R sign j).start < z.re ∧
        (R sign j).lower z.re < signedHeight sign z ∧
        signedHeight sign z < (R sign j).upper z.re
      rw [hs, hl, hupp, hheight]
      exact ⟨hz.1, hlow, hup⟩

end

section

open Set Filter Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/-- The points of a band where the chart determination of the band lift is the
path's chart determination. -/
private def ChartLogRegion (P : FreePath F) (j : Fin m) (z : ℂ) : Prop :=
  (j.val = 0 → ∀ l, |(P.freeLog z l).im| < Real.pi) ∧
    (j.val ≠ 0 → |z.im| < Real.pi / 2 ∧ |(Complex.exp z).im| < Real.pi)

private theorem chartInput_free (P : FreePath F) (f : ℂ → ComplexSpace n) (z : ℂ) (l : Fin k) :
    chartInput P f z (Fin.natAdd n l) = Complex.exp (P.freeLog z l) := by
  simp [chartInput]

private theorem complexOrdinaryPart_chartInput (P : FreePath F) (f : ℂ → ComplexSpace n) (z : ℂ) :
    complexOrdinaryPart (chartInput P f z) = f z := by
  funext j
  simp [complexOrdinaryPart, chartInput]

private theorem exp_mem_slitPlane_of_abs_im {w : ℂ} (h : |w.im| < Real.pi) :
    Complex.exp w ∈ Complex.slitPlane :=
  Complex.expOpenPartialHomeomorph.map_source ⟨(abs_lt.1 h).1, (abs_lt.1 h).2⟩

private theorem log_exp_of_abs_im {w : ℂ} (h : |w.im| < Real.pi) :
    Complex.log (Complex.exp w) = w :=
  Complex.log_exp (abs_lt.1 h).1 (abs_lt.1 h).2.le

/-- On the chart log region the chart logarithms of the band lift at the chart
input are defined and equal the chart determination. -/
private theorem flagLogarithms_chartInput (E : FlagChartExtension C) (P : FreePath F)
    (f : ℂ → ComplexSpace n) {U : Set ℂ} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    (hsmall : ∀ z ∈ P.domain, P.freeLog z (pathSmallestFree P) = Complex.exp z)
    {j : Fin m} {z : ℂ} (hz : z ∈ chartDomain E P f U) (hreg : ChartLogRegion P j z) :
    chartInput P f z ∈ flagLogDomain E (flagBandLift P j) ∧
      ∀ i, flagLogarithms E (flagBandLift P j) (chartInput P f z) i =
        (chartDetermination E P f U hU hf).logarithm i z := by
  have hord : complexOrdinaryPart (chartInput P f z) ∈ E.domain := by
    rw [complexOrdinaryPart_chartInput]; exact hz.2.2
  by_cases hj : j.val = 0
  · have hl := hreg.1 hj
    have hlift : flagBandLift P j = none := if_pos hj
    have hfree : flagFreeLog (n := n) (none : FlagLift F) (chartInput P f z) = P.freeLog z := by
      funext l
      change Complex.log (chartInput P f z (Fin.natAdd n l)) = _
      rw [chartInput_free, log_exp_of_abs_im (hl l)]
    refine ⟨?_, fun i => ?_⟩
    · rw [hlift]
      refine ⟨fun l => ?_, hord⟩
      rw [chartInput_free]
      exact exp_mem_slitPlane_of_abs_im (hl l)
    · rw [hlift]
      change flagLogVector F (E.background (complexOrdinaryPart (chartInput P f z)))
        (flagFreeLog (none : FlagLift F) (chartInput P f z)) i = _
      rw [hfree, complexOrdinaryPart_chartInput]
      rfl
  · obtain ⟨him, hexp⟩ := hreg.2 hj
    have hlift : flagBandLift P j = some P := if_neg hj
    have hs : chartInput P f z (Fin.natAdd n (pathSmallestFree P)) =
        Complex.exp (Complex.exp z) := by
      rw [chartInput_free, hsmall z hz.1]
    have him' : |z.im| < Real.pi := lt_trans him (by linarith [Real.pi_pos])
    have hlog1 : Complex.log (chartInput P f z (Fin.natAdd n (pathSmallestFree P))) =
        Complex.exp z := by
      rw [hs, log_exp_of_abs_im hexp]
    have hslow : pathSlowCoordinate P (chartInput P f z) = z := by
      unfold pathSlowCoordinate
      rw [hlog1, log_exp_of_abs_im him']
    have hratio : ∀ l, chartInput P f z (Fin.natAdd n l) /
        Complex.exp (P.freeLog (pathSlowCoordinate P (chartInput P f z)) l) = 1 := by
      intro l
      rw [hslow, chartInput_free]
      exact div_self (Complex.exp_ne_zero _)
    have hfree : flagFreeLog (some P) (chartInput P f z) = P.freeLog z := by
      funext l
      change P.freeLog (pathSlowCoordinate P (chartInput P f z)) l +
        Complex.log (chartInput P f z (Fin.natAdd n l) /
          Complex.exp (P.freeLog (pathSlowCoordinate P (chartInput P f z)) l)) = _
      rw [hratio l, Complex.log_one, add_zero, hslow]
    refine ⟨?_, fun i => ?_⟩
    · rw [hlift]
      refine ⟨⟨?_, ?_, ?_, fun l => ?_⟩, hord⟩
      · rw [hs]; exact exp_mem_slitPlane_of_abs_im hexp
      · rw [hlog1]; exact exp_mem_slitPlane_of_abs_im him'
      · rw [hslow]; exact hz.1
      · rw [hratio l]; exact Complex.one_mem_slitPlane
    · rw [hlift]
      change flagLogVector F (E.background (complexOrdinaryPart (chartInput P f z)))
        (flagFreeLog (some P) (chartInput P f z)) i = _
      rw [hfree, complexOrdinaryPart_chartInput]
      rfl

end

section

open Set Filter Hilbert16.Blueprint Hilbert16.FlagContours
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}

/-- The good contour of an angular geometry with the determinations `D`, at a
point where its error is at most one half: positive height below `π/Λ_j`,
signed phase in `(0, π/2)` with cosine `ε_j / Λ_j`. -/
private theorem good_contour_facts (G : AngularGeometry P) (hd : ∀ sign j, G.determination sign j = D sign j)
    (sign : Bool) (j : Fin m) {u : ℝ} (hu : G.commonStart < u) (he : G.error.value u ≤ 1 / 2) :
    0 < (G.room sign j).good u ∧ (G.room sign j).good u < Real.pi / P.rate j u ∧
      0 < th (D sign j) sign j u ((G.room sign j).good u) ∧
      th (D sign j) sign j u ((G.room sign j).good u) < Real.pi / 2 ∧
      Real.cos (th (D sign j) sign j u ((G.room sign j).good u)) = G.epsilon j / P.rate j u := by
  set t := (G.room sign j).good u with ht_def
  have hst : (G.room sign j).start < u := by rw [G.common_start]; exact hu
  have ht : 0 < t := ((G.room sign j).collar_small u hst).1
  have hord := (G.room sign j).ordered u hst
  have hcw := (G.room sign j).collar_positive u hst
  have hsw := (G.room sign j).side_positive u hst
  have hz : atHeight sign u t ∈ (G.room sign j).domain := by
    refine ⟨?_, ?_, ?_⟩
    · rw [atHeight_re]; exact hst
    · rw [atHeight_re, signedHeight_atHeight]; linarith [hord.1]
    · rw [atHeight_re, signedHeight_atHeight]; linarith [hord.2.1, hord.2.2]
  have hΛ := G.rates_positive sign j u hst
  have hphase := G.good_phase sign j u hst
  have heq := G.good_equation sign j u hst
  have him := G.angular_imaginary sign j j (atHeight sign u t) le_rfl hz
  rw [hd] at hphase heq him
  rw [atHeight_re, atHeight_im, abs_mul, abs_lateralSign, one_mul, abs_of_pos ht] at him
  set x := ((D sign j).logarithm j (atHeight sign u t)).im with hx
  have hth : th (D sign j) sign j u t = lateralSign sign * x := rfl
  have hsq := lateralSign_sq sign
  have hdiff : th (D sign j) sign j u t - t * P.rate j u =
      lateralSign sign * (x - lateralSign sign * t * P.rate j u) := by
    rw [hth]; linear_combination (t * P.rate j u) * hsq
  have habs : |th (D sign j) sign j u t - t * P.rate j u| ≤
      G.error.value u * t * P.rate j u := by
    rw [hdiff, abs_mul, abs_lateralSign, one_mul]; exact him
  have hlow : t * P.rate j u / 2 ≤ th (D sign j) sign j u t := by
    have h1 := (abs_le.1 habs).1
    have h2 : G.error.value u * t * P.rate j u ≤ 1 / 2 * t * P.rate j u := by
      have := mul_pos ht hΛ
      nlinarith
    linarith
  have hcos : Real.cos (th (D sign j) sign j u t) = Real.cos x := by
    rw [hth]; cases sign <;> simp [lateralSign, Real.cos_neg]
  refine ⟨ht, ?_, hphase.1, hphase.2, by rw [hcos]; exact heq⟩
  rw [lt_div_iff₀ hΛ]
  linarith [hphase.2]

/-- Two angular geometries with the determinations of a finite request and the
same margin on a band have the same good contour on that band sufficiently far
out. Source: `02-flags.tex:581–634`; `03-separation.tex:106–109`. -/
private theorem good_eventually_eq (H : PathEstimates P D N width start) (hwidth : 4 ≤ width)
    (G₁ G₂ : AngularGeometry P) (h₁ : ∀ sign j, G₁.determination sign j = D sign j)
    (h₂ : ∀ sign j, G₂.determination sign j = D sign j) (sign : Bool) (j : Fin m)
    (hε : G₁.epsilon j = G₂.epsilon j) :
    ∀ᶠ u in atTop, (G₁.room sign j).good u = (G₂.room sign j).good u := by
  have e₁ : ∀ᶠ u in atTop, G₁.error.value u < 1 / 2 :=
    (tendsto_order.1 G₁.error.tends_zero).2 _ (by norm_num)
  have e₂ : ∀ᶠ u in atTop, G₂.error.value u < 1 / 2 :=
    (tendsto_order.1 G₂.error.tends_zero).2 _ (by norm_num)
  have eH : ∀ᶠ u in atTop, H.error.value u < 1 :=
    (tendsto_order.1 H.error.tends_zero).2 _ (by norm_num)
  filter_upwards [e₁, e₂, eH, eventually_gt_atTop start, eventually_gt_atTop G₁.commonStart,
    eventually_gt_atTop G₂.commonStart] with u he₁ he₂ heH hs hs₁ hs₂
  obtain ⟨a₁, b₁, c₁, d₁, f₁⟩ := good_contour_facts G₁ h₁ sign j hs₁ he₁.le
  obtain ⟨a₂, b₂, c₂, d₂, f₂⟩ := good_contour_facts G₂ h₂ sign j hs₂ he₂.le
  have hΛ : 0 < P.rate j u := (H.positive j u hs).2
  have hw : Real.pi / P.rate j u < width / P.rate j u :=
    div_lt_div_of_pos_right (by linarith [Real.pi_lt_four]) hΛ
  have hpos : 0 < width / P.rate j u := div_pos (by linarith) hΛ
  have hmono := th_strictMonoOn H sign (le_refl j) hs heH
  have mem₁ : (G₁.room sign j).good u ∈ Ioo (-(width / P.rate j u)) (width / P.rate j u) :=
    ⟨by linarith, by linarith⟩
  have mem₂ : (G₂.room sign j).good u ∈ Ioo (-(width / P.rate j u)) (width / P.rate j u) :=
    ⟨by linarith, by linarith⟩
  have hth : th (D sign j) sign j u ((G₁.room sign j).good u) =
      th (D sign j) sign j u ((G₂.room sign j).good u) :=
    Real.injOn_cos ⟨c₁.le, by linarith [Real.pi_pos]⟩ ⟨c₂.le, by linarith [Real.pi_pos]⟩
      (by rw [f₁, f₂, hε])
  exact hmono.injOn mem₁ mem₂ hth

end

section

open Set Filter Hilbert16.Blueprint Hilbert16.FlagContours
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Positive heights of a band room lie below `π / (2 (1 - ε) Λ_j)`. -/
private theorem room_height_lt (G : AngularGeometry P) {D₀ : BandDetermination P}
    (hdet : ∀ sign j, G.determination sign j = D₀) (sign : Bool) (j : Fin m) {u t : ℝ}
    (hu : G.commonStart < u) (he : G.error.value u ≤ 1 / 2) (ht : 0 < t)
    (hz : atHeight sign u t ∈ (G.room sign j).domain) :
    t * P.rate j u * (1 - G.error.value u) < Real.pi / 2 := by
  have hst : (G.room sign j).start < u := by rw [G.common_start]; exact hu
  have hΛ := G.rates_positive sign j u hst
  have hD : ∀ sign j, G.determination sign j = (fun _ _ => D₀) sign j := hdet
  obtain ⟨hg0, -, hgph, hgph2, -⟩ := good_contour_facts G hD sign j hu he
  set g := (G.room sign j).good u with hg
  -- the phase lower bound at any room point of positive height
  have lower_phase : ∀ s, 0 < s → atHeight sign u s ∈ (G.room sign j).domain →
      s * P.rate j u * (1 - G.error.value u) ≤ th D₀ sign j u s := by
    intro s hs hzs
    have him := G.angular_imaginary sign j j (atHeight sign u s) le_rfl hzs
    rw [hdet] at him
    rw [atHeight_re, atHeight_im, abs_mul, abs_lateralSign, one_mul, abs_of_pos hs] at him
    have hsq := lateralSign_sq sign
    have hdiff : th D₀ sign j u s - s * P.rate j u = lateralSign sign *
        ((D₀.logarithm j (atHeight sign u s)).im - lateralSign sign * s * P.rate j u) := by
      change lateralSign sign * (D₀.logarithm j (atHeight sign u s)).im - s * P.rate j u = _
      linear_combination (s * P.rate j u) * hsq
    have habs : |th D₀ sign j u s - s * P.rate j u| ≤ G.error.value u * s * P.rate j u := by
      rw [hdiff, abs_mul, abs_lateralSign, one_mul]; exact him
    have := (abs_le.1 habs).1
    nlinarith
  have he1 : 0 < 1 - G.error.value u := by linarith
  by_cases htg : t ≤ g
  · have h1 := lower_phase g hg0 (by
      have hord := (G.room sign j).ordered u hst
      have hcw := (G.room sign j).collar_positive u hst
      refine ⟨by rw [atHeight_re]; exact hst, ?_, ?_⟩
      · rw [atHeight_re, signedHeight_atHeight]; linarith [hord.1]
      · rw [atHeight_re, signedHeight_atHeight]; linarith [hord.2.1, hord.2.2,
          (G.room sign j).side_positive u hst])
    have h2 : t * P.rate j u * (1 - G.error.value u) ≤ g * P.rate j u * (1 - G.error.value u) := by
      have := mul_pos hΛ he1
      nlinarith
    linarith
  · push_neg at htg
    -- the vertical segment from the good contour to the point lies in the room
    have hseg : ∀ s ∈ Icc g t, atHeight sign u s ∈ (G.room sign j).domain := by
      intro s hs
      have hord := (G.room sign j).ordered u hst
      have hcw := (G.room sign j).collar_positive u hst
      have hzt := hz.2
      rw [atHeight_re, signedHeight_atHeight] at hzt
      refine ⟨by rw [atHeight_re]; exact hst, ?_, ?_⟩
      · rw [atHeight_re, signedHeight_atHeight]; linarith [hord.1, hs.1]
      · rw [atHeight_re, signedHeight_atHeight]; linarith [hzt.2, hs.2]
    have hcont : ContinuousOn (th D₀ sign j u) (Icc g t) := by
      intro s hs
      have hmem : atHeight sign u s ∈ D₀.domain := by
        have := G.domain_inside sign j (hseg s hs)
        rw [hdet] at this
        exact this
      exact (th_hasDerivAt D₀ sign j hmem).continuousAt.continuousWithinAt
    have hlt : th D₀ sign j u t < Real.pi / 2 := by
      by_contra hge
      push_neg at hge
      obtain ⟨s, hs, hseq⟩ := intermediate_value_Icc htg.le hcont ⟨hgph2.le, hge⟩
      have hbuf := G.retained_buffer sign j j (atHeight sign u s) le_rfl (hseg s hs)
      rw [hdet] at hbuf
      have hpos : 0 < P.scale j (atHeight sign u s).re /
          (1 + P.referenceLog j (atHeight sign u s).re) ^ G.bufferPower := by
        have hL := G.reference_positive sign j j u hst
        rw [atHeight_re]
        exact div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
      have hre : (D₀.scale j (atHeight sign u s)).re = 0 := by
        have hsq := lateralSign_sq sign
        have him : (D₀.logarithm j (atHeight sign u s)).im = lateralSign sign * (Real.pi / 2) := by
          have h : lateralSign sign * (D₀.logarithm j (atHeight sign u s)).im = Real.pi / 2 := hseq
          have : (D₀.logarithm j (atHeight sign u s)).im =
              lateralSign sign * (lateralSign sign * (D₀.logarithm j (atHeight sign u s)).im) := by
            linear_combination (-(D₀.logarithm j (atHeight sign u s)).im) * hsq
          rw [this, h]
        unfold BandDetermination.scale
        rw [Complex.exp_re, him]
        cases sign <;> simp [lateralSign, Real.cos_neg]
      linarith
    have := lower_phase t ht hz
    linarith

/-- The rate of a free path at its smallest node is `exp u`; every rate is at
least that one on a room. -/
private theorem exp_le_rate (G : AngularGeometry P) (sign : Bool) (j : Fin m) {u : ℝ}
    (hu : G.commonStart < u) : Real.exp u ≤ P.rate j u := by
  have hst : (G.room sign j).start < u := by rw [G.common_start]; exact hu
  have hpu : P.start < u := lt_of_le_of_lt G.path_start hu
  have hsm : P.rate P.smallestNode u = Real.exp u := by
    unfold FreePath.rate
    have h : P.referenceLog P.smallestNode =ᶠ[𝓝 u] Real.exp :=
      Filter.eventually_of_mem (Ioi_mem_nhds hpu) (fun v hv => P.smallest_log v hv)
    rw [h.deriv_eq, Real.deriv_exp]
  have hjs : j ≤ P.smallestNode := by
    rw [Fin.le_def]; have := P.smallest_last; omega
  rcases hjs.lt_or_eq with hlt | heq
  · rw [← hsm]; exact (G.real_rate_order sign j j P.smallestNode u hst hlt).le
  · rw [heq, hsm]

/-- Beyond a point after the common start where the error is below `1/4` and every
rate is at least `4`, the rooms of a geometry with one band determination whose first
band reaches below the real ray only within height `1/Λ_0` lie in the chart log region.
Source: `02-flags.tex:581–634,656–657`; `03-separation.tex:114–120`. -/
private theorem chartRooms_logRegion_of (G : AngularGeometry P) {D₀ : BandDetermination P}
    (hdet : ∀ sign j, G.determination sign j = D₀)
    (hlow : ∀ sign (j : Fin m), j.val = 0 → ∀ u, G.commonStart < u →
      -(1 / P.rate j u) ≤ (G.room sign j).lower u) (S : ℝ)
    (hS : ∀ u, S < u → (G.error.value u < 1 / 4 ∧ ∀ j : Fin m, 4 ≤ P.rate j u) ∧
      G.commonStart < u) :
    ∀ sign j z, z ∈ (G.room sign j).domain → S < z.re → ChartLogRegion P j z := by
  intro sign j z hz hzS
  obtain ⟨⟨he, hΛ4⟩, hu⟩ := hS z.re hzS
  set u := z.re with hu_def
  set t := signedHeight sign z with ht_def
  have hzt : atHeight sign u t = z := atHeight_signedHeight sign z
  have hzt' : atHeight sign u t ∈ (G.room sign j).domain := by rw [hzt]; exact hz
  have hst : (G.room sign j).start < u := by rw [G.common_start]; exact hu
  have he0 := G.error.nonnegative u
  have hΛj : 0 < P.rate j u := G.rates_positive sign j u hst
  have him_abs : |z.im| = |t| := by
    rw [ht_def, signedHeight, abs_mul, abs_lateralSign, one_mul]
  have hheight : 0 < t → t * P.rate j u < 2 * Real.pi / 3 := by
    intro ht
    have h := room_height_lt G hdet sign j hu (by linarith) ht hzt'
    have hpos : 0 < t * P.rate j u := mul_pos ht hΛj
    have hpi := Real.pi_pos
    nlinarith
  refine ⟨fun hj0 l => ?_, fun hj0 => ?_⟩
  · have hzD : z ∈ D₀.domain := by
      have := G.domain_inside sign j hz
      rw [hdet] at this
      exact this
    rw [← D₀.free_identity z hzD l]
    have hji : j ≤ F.freeNode l := by rw [Fin.le_def]; omega
    have him := G.angular_imaginary sign j (F.freeNode l) z hji hz
    rw [hdet] at him
    have hΛi : P.rate (F.freeNode l) u ≤ P.rate j u := by
      rcases hji.lt_or_eq with hlt | heq
      · exact (G.real_rate_order sign j j (F.freeNode l) u hst hlt).le
      · rw [heq]
    have hΛi0 : 0 < P.rate (F.freeNode l) u := G.rates_positive sign (F.freeNode l) u (by
      rw [G.common_start]; exact hu)
    have hbound : |(D₀.logarithm (F.freeNode l) z).im| ≤
        |t| * P.rate j u * (1 + G.error.value u) := by
      have h1 := abs_sub_abs_le_abs_sub (D₀.logarithm (F.freeNode l) z).im
        (z.im * P.rate (F.freeNode l) z.re)
      rw [abs_mul, abs_of_pos hΛi0] at h1
      rw [← hu_def, him_abs] at h1 him
      have h2 : |t| * P.rate (F.freeNode l) u ≤ |t| * P.rate j u :=
        mul_le_mul_of_nonneg_left hΛi (abs_nonneg t)
      nlinarith [abs_nonneg t]
    rcases lt_or_ge 0 t with ht | ht
    · have := hheight ht
      rw [abs_of_pos ht] at hbound
      have hpi := Real.pi_pos
      nlinarith
    · have hlo := hlow sign j hj0 u hu
      have hzl := hz.2.1
      rw [← hu_def, ← ht_def] at hzl
      have h1 : |t| * P.rate j u < 1 := by
        rw [abs_of_nonpos ht]
        have : -(1 / P.rate j u) < t := lt_of_le_of_lt hlo hzl
        have h2 : -(1 / P.rate j u) * P.rate j u = -1 := by field_simp
        nlinarith
      have hpi := Real.pi_gt_three
      nlinarith [abs_nonneg t]
  · have hj : 0 < j.val := Nat.pos_of_ne_zero hj0
    have hprev : (G.room sign ⟨j.val - 1, by omega⟩).start < u := by rw [G.common_start]; exact hu
    have hlowj := G.entering_boundary sign j hj u hu
    have hcs := (G.room sign ⟨j.val - 1, by omega⟩).collar_small u hprev
    have hzl := hz.2.1
    rw [← hu_def, ← ht_def, hlowj] at hzl
    have ht : 0 < t := by linarith [hcs.1, hcs.2]
    have hh := hheight ht
    have h4 := hΛ4 j
    have hpi := Real.pi_gt_three
    have htsmall : t < Real.pi / 2 := by
      have : t * 4 ≤ t * P.rate j u := mul_le_mul_of_nonneg_left h4 ht.le
      nlinarith
    refine ⟨by rw [him_abs, abs_of_pos ht]; exact htsmall, ?_⟩
    rw [Complex.exp_im, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsin : |Real.sin z.im| ≤ t := by
      rw [← abs_of_pos ht, ← him_abs]; exact Real.abs_sin_le_abs
    have hexp := exp_le_rate G sign j hu
    have : Real.exp z.re * |Real.sin z.im| ≤ P.rate j u * t :=
      mul_le_mul hexp hsin (abs_nonneg _) hΛj.le
    nlinarith

/-- Far out, the rooms of a geometry with one band determination whose first band
reaches below the real ray only within height `1/Λ_0` lie in the chart log region.
Source: `02-flags.tex:581–634,656–657`; `03-separation.tex:114–120`. -/
private theorem chartRooms_logRegion (G : AngularGeometry P) {D₀ : BandDetermination P}
    (hdet : ∀ sign j, G.determination sign j = D₀)
    (hlow : ∀ sign (j : Fin m), j.val = 0 → ∀ u, G.commonStart < u →
      -(1 / P.rate j u) ≤ (G.room sign j).lower u) :
    ∃ S : ℝ, ∀ sign j z, z ∈ (G.room sign j).domain → S < z.re → ChartLogRegion P j z := by
  have e1 : ∀ᶠ u in atTop, G.error.value u < 1 / 4 :=
    (tendsto_order.1 G.error.tends_zero).2 _ (by norm_num)
  have e2 : ∀ᶠ u in atTop, ∀ j : Fin m, 4 ≤ P.rate j u :=
    eventually_all.2 fun j => (G.rate_diverges j).eventually_ge_atTop 4
  obtain ⟨S, hS⟩ := eventually_atTop.1 ((e1.and e2).and (eventually_gt_atTop G.commonStart))
  exact ⟨S, chartRooms_logRegion_of G hdet hlow S fun u hu => hS u hu.le⟩

end

section

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {Tag : Type} {d : ℕ}

private theorem complexIndependentJet_eventuallyEq_aimed {d : ℕ} {f g : ComplexSpace d → ℂ}
    {x : ComplexSpace d} (h : f =ᶠ[𝓝 x] g) (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word f =ᶠ[𝓝 x] complexIndependentJet word g := by
  induction word with
  | nil => exact h
  | cons slot word ih =>
      have hd := ih.fderiv (𝕜 := ℝ)
      filter_upwards [hd] with y hy
      simp only [complexIndependentJet, hy]

/-- All ambient jets agree for two representatives at the same lifted point. -/
private theorem representative_jet_eq_aimed (g : LiftedFunction Tag d) {lift : Tag}
    {x : ComplexSpace d} (r s : RepresentativeAt g lift x)
    (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word (g.value r.representative) x =
      complexIndependentJet word (g.value s.representative) x := by
  have h : g.value r.representative =ᶠ[𝓝 x] g.value s.representative := by
    filter_upwards [(g.domain_open r.representative).mem_nhds r.contains,
      (g.domain_open s.representative).mem_nhds s.contains] with y hyr hys
    exact g.overlap r.representative s.representative
      (r.same_lift.trans s.same_lift.symm) ⟨hyr, hys⟩
  exact (complexIndependentJet_eventuallyEq_aimed h word).self_of_nhds

/-- An existing evaluation agrees with any representative of the same
retained determination, for every independent derivative word. -/
private theorem evaluation_jet_at_representative_aimed {g : LiftedFunction Tag d}
    {D : Set ℂ} {input : ℂ → ComplexSpace d} (E : LiftedEvaluation g D input)
    {z : ℂ} (hz : z ∈ D) (r : RepresentativeAt g E.lift (input z))
    (word : List (ComplexDerivativeSlot d)) :
    E.jet word z = complexIndependentJet word (g.value r.representative) (input z) := by
  obtain ⟨W, s, _, hWz, htag, hlocal⟩ := E.locally_represented z hz
  exact ((hlocal z ⟨hWz, hz⟩).2 word).trans
    (representative_jet_eq_aimed g ⟨s, (hlocal z ⟨hWz, hz⟩).1, htag⟩ r word)

/-- Actual local representative coverage constructs a full evaluation. Its
jets are ambient independent derivatives of the fixed lifted function.
Source: 04-calculus.tex:90–109. -/
private def evaluationOfLocalCoverage_aimed (g : LiftedFunction Tag d) (D : Set ℂ)
    (input : ℂ → ComplexSpace d) (lift : Tag)
    (cover : ∀ z ∈ D, ∃ (W : Set ℂ) (r : g.Representative),
      IsOpen W ∧ z ∈ W ∧ g.tag r = lift ∧
        ∀ w ∈ W ∩ D, input w ∈ g.domain r) : LiftedEvaluation g D input := by
  classical
  choose W r hW hanchor htag hcoverage using cover
  let sample : ∀ z ∈ D, RepresentativeAt g lift (input z) := fun z hz =>
    ⟨r z hz, hcoverage z hz z ⟨hanchor z hz, hz⟩, htag z hz⟩
  refine {
    lift := lift
    jet := fun word z => if hz : z ∈ D then
      complexIndependentJet word (g.value (sample z hz).representative) (input z) else 0
    locally_represented := ?_ }
  intro z hz
  refine ⟨W z hz, r z hz, hW z hz, hanchor z hz, htag z hz, ?_⟩
  intro w hw
  refine ⟨hcoverage z hz w hw, ?_⟩
  intro word
  simp only [dite_eq_left hw.2]
  exact representative_jet_eq_aimed g (sample w hw.2)
    ⟨r z hz, hcoverage z hz w hw, htag z hz⟩ word

end

section
private theorem isOpen_bandRoom_domain {sign : Bool} (B : BandRoom sign) : IsOpen B.domain := by
  have height : Continuous (signedHeight sign) := continuous_const.mul Complex.continuous_im
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt (B.continuous_lower.comp Complex.continuous_re) height).inter
      (isOpen_lt height (B.continuous_upper.comp Complex.continuous_re)))

private def evaluationOfPointCoverage_aimed {Tag : Type} {d : ℕ} (g : LiftedFunction Tag d)
    (D : Set ℂ) (hD : IsOpen D) (input : ℂ → ComplexSpace d)
    (continuous : ContinuousOn input D) (lift : Tag)
    (coverage : ∀ z ∈ D, Nonempty (RepresentativeAt g lift (input z))) :
    LiftedEvaluation g D input :=
  evaluationOfLocalCoverage_aimed g D input lift (by
    intro z hz
    let r := (coverage z hz).some
    have hp : input ⁻¹' g.domain r.representative ∈ 𝓝 z :=
      (continuous z hz).continuousAt (hD.mem_nhds hz) |>.preimage_mem_nhds
        ((g.domain_open r.representative).mem_nhds r.contains)
    obtain ⟨W, hW, hopen, hzW⟩ := mem_nhds_iff.mp hp
    exact ⟨W, r.representative, hopen, hzW, r.same_lift, fun w hw => hW hw.1⟩)

private theorem sameSourceJet_aimed {Tag : Type} {d : ℕ} {g h : LiftedFunction Tag d} (heq : g = h)
    {D U : Set ℂ} {input : ℂ → ComplexSpace d}
    (E : LiftedEvaluation g D input) (V : LiftedEvaluation h U input)
    (hlift : E.lift = V.lift) {z : ℂ} (hz : z ∈ D) (hu : z ∈ U)
    (word : List (ComplexDerivativeSlot d)) : E.jet word z = V.jet word z := by
  cases heq
  obtain ⟨W', r', hopen', hzr', htag', hlocal'⟩ := E.locally_represented z hz
  let original : RepresentativeAt g V.lift (input z) :=
    ⟨r', (hlocal' z ⟨hzr', hz⟩).1, htag'.trans hlift⟩
  exact ((hlocal' z ⟨hzr', hz⟩).2 word).trans
    (evaluation_jet_at_representative_aimed V hu original word).symm
end

section

/-- The path anchor and room common start use the same prescribed anchor.
Choose startFloor floor; rewrite the two supplied equalities and common_start.
The remaining power field is the given family bound.
Source: 02-flags.tex:793–805,824–834; 04-calculus.tex:46–70. -/
private theorem angularControls_anchorStarts {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} (tests : ι → PacketTest F n b R)
    (anchor : ι → ℝ) (floor : ℝ)
    (path_anchor : ∀ i, (tests i).path.anchor = anchor i)
    (common_start : ∀ i, (tests i).geometry.commonStart = anchor i - floor)
    (power : ℕ) (power_bound : ∀ i, (tests i).geometry.polylogPower ≤ power)
    (buffer : ℕ) (buffer_bound : ∀ i, (tests i).geometry.bufferPower ≤ buffer) :
    Nonempty (PacketFamilyAngularControls tests) := by
  refine ⟨{
    startFloor := floor
    start_floor := ?_
    polylogBound := power
    polylog_bound := power_bound
    bufferBound := buffer
    buffer_bound := buffer_bound }⟩
  intro i sign j hj
  rw [(tests i).geometry.common_start sign j, common_start i, path_anchor i]

end

section

open Set Filter Hilbert16.Blueprint

/-- On a path with the free logarithms and domain of an explicit path, the free logarithm of
the smallest node is the exponential. -/
private theorem explicit_smallestFree {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
    (X : ExplicitFlagPaths A B) (q : ℕ) (P : FreePath F) (hdom : P.domain = (X.path q).domain)
    (hfree : P.freeLog = (X.path q).freeLog) :
    ∀ z ∈ P.domain, P.freeLog z (pathSmallestFree P) = Complex.exp z := by
  let l := pathSmallestFree P
  have hl : (F.freeNode l).val + 1 = m := by
    change (F.freeNode (pathSmallestFree P)).val + 1 = m
    rw [freeNode_pathSmallestFree P]
    exact P.smallest_last
  rcases X.rules q l with hfirst | ⟨next, hnext, _⟩ | ⟨length, chain, terminal, _, hzero, _⟩
  · intro z hz
    have hz' : z ∈ (X.path q).domain := by simpa [hdom] using hz
    calc
      P.freeLog z l = (X.path q).freeLog z l := by
        exact congrFun (congrFun hfree z) l
      _ = Complex.exp z := (hfirst.2 z hz').1
  · have hlt := (F.freeNode next).isLt
    omega
  · have hlt := (chain 0).isLt
    omega

end

section

open Set Filter Hilbert16.Blueprint

/-- Path estimates from a start hold from every later start. -/
private theorem pathEstimates_exists_later {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    (H : PathEstimates P D N width start) {start' : ℝ} (h : start ≤ start') :
    Nonempty (PathEstimates P D N width start') := by
  have hmono (j : Fin m) :
      angularRange P j width start' ⊆ angularRange P j width start := by
    intro z hz
    exact ⟨lt_of_le_of_lt h hz.1, hz.2⟩
  refine ⟨{ H with
    path_domain := fun j => (hmono j).trans (H.path_domain j)
    determination_domain := fun sign j =>
      (hmono j).trans (H.determination_domain sign j)
    positive := fun i u hu => H.positive i u (lt_of_le_of_lt h hu)
    first_bounds := fun i u hu => H.first_bounds i u (lt_of_le_of_lt h hu)
    gaps := fun i j u hij hu => H.gaps i j u hij (lt_of_le_of_lt h hu)
    rate_order := fun i j u hij hu => H.rate_order i j u hij (lt_of_le_of_lt h hu)
    adjacent_speed := fun i hi u hu =>
      H.adjacent_speed i hi u (lt_of_le_of_lt h hu)
    jets := fun i r u hr hrN hu => H.jets i r u hr hrN (lt_of_le_of_lt h hu)
    gap_jets := fun i j r u hij hr hrN hu =>
      H.gap_jets i j r u hij hr hrN (lt_of_le_of_lt h hu)
    second_small := fun i u hu => H.second_small i u (lt_of_le_of_lt h hu)
    angular_real := fun sign j i z hji hz =>
      H.angular_real sign j i z hji (hmono j hz)
    angular_imaginary := fun sign j i z hji hz =>
      H.angular_imaginary sign j i z hji (hmono j hz)
    angular_gap := fun sign j i l z hji hil hz =>
      H.angular_gap sign j i l z hji hil (hmono j hz)
    angular_speed := fun sign j i z hji hz =>
      H.angular_speed sign j i z hji (hmono j hz)
    vertical_real_speed := fun sign j i z hji hz =>
      H.vertical_real_speed sign j i z hji (hmono j hz)
    vertical_jets := fun sign j i r z hji hr hrN hz =>
      H.vertical_jets sign j i r z hji hr hrN (hmono j hz)
    vertical_gap_jets := fun sign j i l r z hji hil hr hrN hz =>
      H.vertical_gap_jets sign j i l r z hji hil hr hrN (hmono j hz)
    free_jets := fun j l r z hj rN hz =>
      H.free_jets j l r z hj rN (hmono j hz)
    exceptional := fun j hj power u hu =>
      H.exceptional j hj power u (lt_of_le_of_lt h hu)
    exceptional_speed := fun j hj u hu hconst =>
      H.exceptional_speed j hj u (lt_of_le_of_lt h hu) hconst
    horizontal_phase := fun sign j => (H.horizontal_phase sign j).imp fun _ =>
      Exists.imp fun _ hb z hz hU => hb z (hmono j hz) hU }⟩

end

section

open Set Filter Hilbert16.Blueprint

/-- Two free paths with the same reference logarithms and the same anchor give
every rate expression the same values. -/
private theorem rateExpression_eval_eq_of_referenceLog {m k : ℕ} {F : FlagSignature m k}
    {P Q : FreePath F} (h : P.referenceLog = Q.referenceLog) (hanchor : P.anchor = Q.anchor)
    (e : RateExpression m) :
    e.eval P = e.eval Q := by
  funext u
  induction e with
  | constant c => rfl
  | logarithm j =>
      exact congrFun (congrFun h j) u
  | scale j =>
      change Real.exp (P.referenceLog j u) = Real.exp (Q.referenceLog j u)
      exact congrArg Real.exp (congrFun (congrFun h j) u)
  | speed j =>
      change deriv (P.referenceLog j) u = deriv (Q.referenceLog j) u
      exact congrArg (fun f : ℝ → ℝ => deriv f u) (congrFun h j)
  | add a b ha hb => simp [RateExpression.eval, ha, hb]
  | mul a b ha hb => simp [RateExpression.eval, ha, hb]
  | inv a ha => simp [RateExpression.eval, ha]
  | exp a ha => simp [RateExpression.eval, ha]
  | log a ha => simp [RateExpression.eval, ha]
  | sinceAnchor =>
      change u - P.anchor = u - Q.anchor
      rw [hanchor]

end

section

open Set Filter Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k}

/-- A comparison of a seed threshold: a reference logarithm, a rate, the gap between
two reference logarithms, or the gap between two rates. -/
private def StandardKind (e : RateExpression m) : Prop :=
  (∃ j, e = .logarithm j) ∨ (∃ j, e = .speed j) ∨
    (∃ i j : Fin m, i < j ∧ e = .add (.logarithm i) (.mul (.constant (-1)) (.logarithm j))) ∨
    ∃ i j : Fin m, i < j ∧ e = .add (.speed i) (.mul (.constant (-1)) (.speed j))

/-- Coverage comparisons are seed comparisons. -/
private theorem standardKind_of_chartComparison {e : RateExpression m × ℝ} (h : ChartComparison e) :
    StandardKind e.1 := by
  rcases h with ⟨j, hj⟩ | ⟨i, j, hij, hj⟩
  · exact Or.inl ⟨j, hj⟩
  · exact Or.inr (Or.inr (Or.inl ⟨i, j, hij, hj⟩))

/-- Rate expressions only see the reference logarithms of a path. -/
private theorem eval_withStart (P : FreePath F) (s : ℝ) (hs : P.start ≤ s) (hsa : s < P.anchor)
    (e : RateExpression m) : e.eval (FreePath.withStart P s hs hsa) = e.eval P := by
  induction e with
  | constant c => rfl
  | logarithm j => rfl
  | scale j => rfl
  | speed j => rfl
  | add a b iha ihb => simp only [RateExpression.eval, iha, ihb]
  | mul a b iha ihb => simp only [RateExpression.eval, iha, ihb]
  | inv a iha => simp only [RateExpression.eval, iha]
  | exp a iha => simp only [RateExpression.eval, iha]
  | log a iha => simp only [RateExpression.eval, iha]
  | sinceAnchor => rfl

end

section
private theorem standardKind_clockFree {m : ℕ} {e : RateExpression m} (he : StandardKind e) :
    e.ClockFree := by
  rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
    simp [RateExpression.ClockFree]
end

section

open Set Filter Hilbert16.Blueprint

/-- A threshold with every seed comparison kind and only seed comparisons. -/
private theorem exists_standardThreshold (m : ℕ) : ∃ T : RateThreshold m,
    (∀ j : Fin m, ∃ e ∈ T.comparisons, e.1 = .logarithm j) ∧
    (∀ j : Fin m, ∃ e ∈ T.comparisons, e.1 = .speed j) ∧
    (∀ i j : Fin m, i < j → ∃ e ∈ T.comparisons,
      e.1 = .add (.logarithm i) (.mul (.constant (-1)) (.logarithm j))) ∧
    (∀ i j : Fin m, i < j → ∃ e ∈ T.comparisons,
      e.1 = .add (.speed i) (.mul (.constant (-1)) (.speed j))) ∧
    ∀ e ∈ T.comparisons, StandardKind e.1 := by
  let L : List (RateExpression m × ℝ) :=
    (List.finRange m).map (fun j => (RateExpression.logarithm j, (0 : ℝ))) ++
    (List.finRange m).map (fun j => (RateExpression.speed j, (0 : ℝ))) ++
    (List.finRange m).flatMap (fun i => ((List.finRange m).filter (fun j => decide (i < j))).map
      fun j => (RateExpression.add (RateExpression.logarithm i)
        (RateExpression.mul (RateExpression.constant (-1)) (RateExpression.logarithm j)), (0 : ℝ))) ++
    (List.finRange m).flatMap (fun i => ((List.finRange m).filter (fun j => decide (i < j))).map
      fun j => (RateExpression.add (RateExpression.speed i)
        (RateExpression.mul (RateExpression.constant (-1)) (RateExpression.speed j)), (0 : ℝ)))
  refine ⟨⟨L⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact ⟨(RateExpression.logarithm j, 0), by simp [L], rfl⟩
  · intro j
    exact ⟨(RateExpression.speed j, 0), by simp [L], rfl⟩
  · intro i j hij
    exact ⟨(RateExpression.add (RateExpression.logarithm i)
      (RateExpression.mul (RateExpression.constant (-1)) (RateExpression.logarithm j)), 0),
      by simp [L, hij], rfl⟩
  · intro i j hij
    exact ⟨(RateExpression.add (RateExpression.speed i)
      (RateExpression.mul (RateExpression.constant (-1)) (RateExpression.speed j)), 0),
      by simp [L, hij], rfl⟩
  · intro e he
    rcases List.mem_append.1 he with he | hD
    · rcases List.mem_append.1 he with he | hC
      · rcases List.mem_append.1 he with hA | hB
        · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hA
          exact Or.inl ⟨j, rfl⟩
        · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hB
          exact Or.inr (Or.inl ⟨j, rfl⟩)
      · obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hC
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
        have hij : i < j := of_decide_eq_true (List.mem_filter.1 hj).2
        exact Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl⟩))
    · obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hD
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
      have hij : i < j := of_decide_eq_true (List.mem_filter.1 hj).2
      exact Or.inr (Or.inr (Or.inr ⟨i, j, hij, rfl⟩))

end

section

open Set Filter Hilbert16.Blueprint

/-- Seed comparisons diverge on every path with path estimates. -/
private theorem standardKind_diverges {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    (H : PathEstimates P D N width start) {e : RateExpression m} (he : StandardKind e) :
    Tendsto (e.eval P) atTop atTop := by
  rcases he with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
  · exact H.diverges j
  · exact H.rate_diverges j
  · refine Tendsto.congr (fun u => ?_) (H.gap_diverges i j hij)
    simp only [RateExpression.eval]
    ring
  · refine tendsto_atTop_mono' atTop ?_ ((H.gap_diverges i j hij).atTop_div_const two_pos)
    filter_upwards [eventually_gt_atTop start] with u hu
    simp only [RateExpression.eval]
    linarith [(H.gaps i j u hij hu).1]

end

section

open Set Filter Hilbert16.Blueprint Hilbert16.FlagPaths

/-- Seed comparisons are uniformly large on the full estimate ranges of a tail of
controlled variations. -/
private theorem standardKind_tail_large {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
    {X : ExplicitFlagPaths A B} {J : ℕ} (V : ControlledPathVariations X J) (hA : Saturated A)
    (hJ : 1 ≤ J) {e : RateExpression m} (he : StandardKind e) (c : ℝ) :
    Tail (startOf V) (fun q u => c ≤ e.eval (V.path q) u) := by
  have hall : ∀ i : Fin m, Good V 1 i :=
    good_all (V := V) (S := 1) hA le_rfl hJ
  change (∃ j, e = .logarithm j) ∨ (∃ j, e = .speed j) ∨
    (∃ i j : Fin m, i < j ∧ e = .add (.logarithm i) (.mul (.constant (-1)) (.logarithm j))) ∨
    ∃ i j : Fin m, i < j ∧ e = .add (.speed i) (.mul (.constant (-1)) (.speed j)) at he
  rcases he with hlog | hrest
  · rcases hlog with ⟨j, rfl⟩
    refine ((hall j).exp_le.and (Tail.start_ge (tendsto_startOf V) c)).mono ?_
    intro q u hu ⟨hexp, huc⟩
    change c ≤ pathLog V q j u
    have hu_le_exp : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    linarith
  · rcases hrest with hspeed | hrest
    · rcases hspeed with ⟨j, rfl⟩
      refine (((hall j).growth.and (hall j).exp_le).and
        (Tail.start_ge (tendsto_startOf V) (2 * |c|))).mono ?_
      intro q u hu ⟨⟨hgrowth, hexp⟩, hu_large⟩
      change pathLog V q j u / 2 ≤ deriv (pathLog V q j) u at hgrowth
      change Real.exp u ≤ pathLog V q j u at hexp
      have hu_exp : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
      change c ≤ deriv (pathLog V q j) u
      linarith [le_abs_self c]
    · rcases hrest with hgap | hrest
      · rcases hgap with ⟨i, j, hij, rfl⟩
        exact ((hall i).gap_large j hij c).mono fun q u hu hgap => by
          change c ≤ (V.path q).referenceLog i u +
            (-1) * (V.path q).referenceLog j u
          change c ≤ (V.path q).referenceLog i u - (V.path q).referenceLog j u at hgap
          linarith
      · rcases hrest with ⟨i, j, hij, rfl⟩
        have hlarge := (hall i).gap_large j hij (2 * c)
        have hgrowth := (hall i).gap_growth j hij
        refine (hlarge.and hgrowth).mono ?_
        intro q u hu ⟨hlarge, hgrowth⟩
        change c ≤ deriv ((V.path q).referenceLog i) u +
          (-1) * deriv ((V.path q).referenceLog j) u
        change 2 * c ≤ (V.path q).referenceLog i u - (V.path q).referenceLog j u at hlarge
        change ((V.path q).referenceLog i u - (V.path q).referenceLog j u) / 2 ≤
          deriv (gapFun V q i j) u at hgrowth
        have hderiv := deriv_gapFun (V := V) q i j u
        have hderiv' : deriv (gapFun V q i j) u =
            deriv ((V.path q).referenceLog i) u - deriv ((V.path q).referenceLog j) u := by
          simpa only [pathLog] using hderiv
        rw [hderiv'] at hgrowth
        linarith

end

section

open Set Filter Hilbert16.Blueprint

/-- Real points of the smaller ordinary box and the germ are uniformly bounded. -/
private theorem ordinaryRoom_bounded {n : ℕ} {b : Space n} (room : OrdinaryRoom n b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : Space n, (fun j => (x j : ℂ)) ∈ room.smaller →
      ∀ j, |x j - b j| ≤ K ∧ |b j| ≤ K := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp room.compact_closure.isBounded
  let germ : ComplexSpace n := fun j => (b j : ℂ)
  let K : ℝ := 2 * max R 0
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hRleK : R ≤ K := by
    dsimp [K]
    nlinarith [le_max_left R 0]
  have hsum : R + R ≤ K := by
    dsimp [K]
    nlinarith [le_max_left R 0]
  have hgermBound : ‖germ‖ ≤ R := hR germ (subset_closure room.contains_germ)
  refine ⟨K, hK, ?_⟩
  intro x hx j
  have hxBound : ‖(fun i => (x i : ℂ))‖ ≤ R := hR _ (subset_closure hx)
  have hxCoord : |x j| ≤ R := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using
      (norm_le_pi_norm (fun i => (x i : ℂ)) j).trans hxBound
  have hbCoord : |b j| ≤ R := by
    simpa only [germ, Complex.norm_real, Real.norm_eq_abs] using
      (norm_le_pi_norm germ j).trans hgermBound
  have hdiff : |x j - b j| ≤ R + R := by
    calc
      |x j - b j| = ‖(x j : ℂ) - (b j : ℂ)‖ := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖(x j : ℂ)‖ + ‖(b j : ℂ)‖ := norm_sub_le _ _
      _ = |x j| + |b j| := by simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ R + R := add_le_add hxCoord hbCoord
  exact ⟨hdiff.trans hsum, hbCoord.trans hRleK⟩

end


section AimedPaths

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open scoped Topology

private theorem exp_iter_mono_step (n : ℕ) (t : ℝ) :
    (Real.exp^[n]) t ≤ (Real.exp^[n + 1]) t := by
  rw [Function.iterate_succ_apply']
  linarith [Real.add_one_le_exp ((Real.exp^[n]) t)]

private theorem exp_iter_mono {a b : ℕ} (hab : a ≤ b) (t : ℝ) :
    (Real.exp^[a]) t ≤ (Real.exp^[b]) t := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (exp_iter_mono_step _ t)

private theorem exp_iter_strictMono (n : ℕ) : StrictMono (Real.exp^[n]) := by
  induction n with
  | zero => exact strictMono_id
  | succ n ih =>
    intro x y hxy
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact Real.exp_strictMono (ih hxy)

private theorem two_mul_le_exp_iter2 {x : ℝ} (hx : 0 ≤ x) :
    2 * x ≤ (Real.exp^[2]) x := by
  change 2 * x ≤ Real.exp (Real.exp x)
  have hy1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have hxy : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hq := Real.quadratic_le_exp_of_nonneg (Real.exp_nonneg x)
  nlinarith

private theorem sq_le_exp_iter3 {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 ≤ (Real.exp^[3]) x := by
  have hq := Real.quadratic_le_exp_of_nonneg hx
  have hx2 : x ^ 2 ≤ 2 * Real.exp x := by linarith
  exact hx2.trans (two_mul_le_exp_iter2 (Real.exp_nonneg x))

private theorem complex_exp_iterate_ofReal (n : ℕ) (x : ℝ) :
    (Complex.exp^[n]) (x : ℂ) = (((Real.exp^[n]) x : ℝ) : ℂ) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← Complex.ofReal_exp]
    exact ih (Real.exp x)

private theorem freePath_freeLog_ofReal {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (u : ℝ) (hu : P.start < u) (c : Fin k) :
    P.freeLog (u : ℂ) c = ((P.referenceLog (F.freeNode c) u : ℝ) : ℂ) := by
  apply Complex.ext
  · simpa using (P.free_agreement c u hu).symm
  · simpa using P.freeLog_real u hu c

private theorem flagSequence_background_bound {m k : ℕ} {F : FlagSignature m k}
    (A₀ : FlagSequence F) :
    ∃ B_bg : ℝ, 0 < B_bg ∧ ∀ idx : ℕ, ∀ l : Fin m, |A₀.background idx l| ≤ B_bg := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (eventually_all.2 fun l => Hilbert16.FlagPaths.eventually_abs_background_le A₀ l)
  refine ⟨1 + (∑ l : Fin m, (|A₀.backgroundLimit l| + 1)) +
    ∑ idx ∈ Finset.range N₀, ∑ l : Fin m, |A₀.background idx l|, by positivity, ?_⟩
  intro idx l
  have hsum_nonneg : 0 ≤ ∑ idx' ∈ Finset.range N₀, ∑ l' : Fin m, |A₀.background idx' l'| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hlim_nonneg : 0 ≤ ∑ l' : Fin m, (|A₀.backgroundLimit l'| + 1) :=
    Finset.sum_nonneg fun _ _ => by positivity
  by_cases hlt : idx < N₀
  · have h1 : |A₀.background idx l| ≤ ∑ l' : Fin m, |A₀.background idx l'| :=
      Finset.single_le_sum (f := fun l' => |A₀.background idx l'|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
    have h2 : ∑ l' : Fin m, |A₀.background idx l'| ≤
        ∑ idx' ∈ Finset.range N₀, ∑ l' : Fin m, |A₀.background idx' l'| :=
      Finset.single_le_sum (f := fun idx' => ∑ l' : Fin m, |A₀.background idx' l'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_range.2 hlt)
    linarith
  · have hge : N₀ ≤ idx := Nat.le_of_not_lt hlt
    have h1 : |A₀.background idx l| ≤ |A₀.backgroundLimit l| + 1 := hN₀ idx hge l
    have h2 : |A₀.backgroundLimit l| + 1 ≤ ∑ l' : Fin m, (|A₀.backgroundLimit l'| + 1) :=
      Finset.single_le_sum (f := fun l' => |A₀.backgroundLimit l'| + 1)
        (fun _ _ => by positivity) (Finset.mem_univ l)
    linarith

private theorem deriv_iter_zero : ∀ r : ℕ,
    ((fun g : ℝ → ℂ => deriv g)^[r]) (fun _ : ℝ => (0 : ℂ)) = fun _ : ℝ => (0 : ℂ)
  | 0 => rfl
  | r + 1 => by
    rw [Function.iterate_succ_apply]
    have hd : deriv (fun _ : ℝ => (0 : ℂ)) = fun _ : ℝ => (0 : ℂ) :=
      funext fun _ => deriv_const _ (0 : ℂ)
    rw [hd]
    exact deriv_iter_zero r

private theorem norm_realJet_const_le (c B_bg : ℝ) (hc : |c| ≤ B_bg) (hB : 0 < B_bg)
    (r : ℕ) (u : ℝ) :
    ‖realJet r (fun _ : ℝ => (c : ℂ)) u‖ ≤ B_bg := by
  cases r with
  | zero =>
    change ‖(c : ℂ)‖ ≤ B_bg
    simpa [Complex.norm_real] using hc
  | succ r =>
    unfold realJet
    rw [Function.iterate_succ_apply]
    have hd : deriv (fun _ : ℝ => (c : ℂ)) = fun _ : ℝ => (0 : ℂ) :=
      funext fun _ => deriv_const _ (c : ℂ)
    rw [hd, deriv_iter_zero r]
    simp [hB.le]

/-- Controlled first-order background variations along an explicit path family with constant
reference backgrounds. -/
private def constantVariations {m k : ℕ} {F : FlagSignature m k}
    {A₀ : FlagSequence F} {B_bg : ℝ} (hB_bg : 0 < B_bg)
    (hbg : ∀ idx l, |A₀.background idx l| ≤ B_bg) {B_q : ℝ}
    (X_q : ExplicitFlagPaths A₀ B_q)
    (hdom_eq : ∀ n, (X_q.path n).domain = {z : ℂ | (X_q.path n).start < z.re}) :
    ControlledPathVariations X_q 1 :=
  have hDo : ∀ n, IsOpen {z : ℂ | (X_q.path n).anchor - B_q < z.re} := fun _ =>
    isOpen_lt continuous_const Complex.continuous_re
  have hdom : ∀ n, {z : ℂ | (X_q.path n).anchor - B_q < z.re} ⊆ (X_q.path n).domain := by
    intro n z hz
    rw [hdom_eq n]
    exact lt_trans (X_q.backstep n) hz
  have hjet : ∀ n (l : Fin m) (r : ℕ) (u : ℝ),
      ‖realJet r (fun t => (((X_q.path n).referenceBackground t l : ℝ) : ℂ)) u‖ ≤ B_bg := by
    intro n l r u
    have heq : (fun t => (((X_q.path n).referenceBackground t l : ℝ) : ℂ)) =
        fun _ => ((A₀.background (X_q.subsequence n) l : ℝ) : ℂ) := by
      funext t
      rw [X_q.background_constant n t]
    rw [heq]
    exact norm_realJet_const_le _ B_bg (hbg (X_q.subsequence n) l) hB_bg r u
  { path := X_q.path
    same_free := fun _ => rfl
    same_anchor := fun _ => rfl
    same_exceptional := fun _ => rfl
    backstep := X_q.backstep
    first := 0
    width := 4
    width_large := le_rfl
    constant := B_bg
    constant_positive := hB_bg
    determination := fun n _ _ => taylorDetermination (X_q.path n) _ (hDo n) (hdom n)
      (taylorVector 1 (X_q.path n)) (taylorVector_smooth 1 (X_q.path n))
    background := fun n _ _ l => taylorBackground 1 _ (hDo n)
      (fun t => (X_q.path n).referenceBackground t l)
      (referenceBackground_apply_smooth (X_q.path n) l)
      B_bg hB_bg (fun a _ u _ => hjet n l a u)
    path_domain := fun n _ _ _ hz => hdom n hz.1
    domain := fun _ _ _ _ _ hz => hz.1
    background_domain := fun _ _ _ _ _ _ hz => hz.1
    current_background := fun _ _ _ _ _ _ _ => rfl
    real_background := fun _ _ _ _ _ => rfl
    background_bound := fun _ _ _ _ => le_rfl
    background_defect := fun n _ _ _ l => ⟨B_bg, fun z _ =>
      realTaylor_one_defect_le (fun t => (X_q.path n).referenceBackground t l)
        (referenceBackground_apply_smooth (X_q.path n) l) B_bg z (hjet n l 2 z.re)⟩ }

private def aimedCoeffBound {m k : ℕ} {F : FlagSignature m k}
    (_A₀ : FlagSequence F) (B_bg : ℝ) : ℝ :=
  4 + B_bg + ∑ i : Fin m, ∑ r : Fin m, |F.coefficient i r|

private def towerBoundSteps (d : ℕ) (j : Fin d) : ℕ :=
  (d - 1 - j.val) * (2 * d + 16) + 4

private theorem towerBoundSteps_step {m : ℕ} {j r : Fin m} (hjr : j < r)
    {s : ℕ} (hs : s ≤ 2 * m + 16) :
    towerBoundSteps m r + s ≤ towerBoundSteps m j := by
  unfold towerBoundSteps
  have hjlt : j.val < r.val := hjr
  have hrlt : r.val < m := r.isLt
  have h1 : m - 1 - r.val + 1 ≤ m - 1 - j.val := by omega
  have h2 : (m - 1 - r.val + 1) * (2 * m + 16) ≤ (m - 1 - j.val) * (2 * m + 16) :=
    Nat.mul_le_mul_right _ h1
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

private theorem towerBoundSteps_anti {m : ℕ} {r l : Fin m} (hrl : r ≤ l) :
    towerBoundSteps m l ≤ towerBoundSteps m r := by
  unfold towerBoundSteps
  have h1 : m - 1 - l.val ≤ m - 1 - r.val := by
    have : r.val ≤ l.val := hrl
    omega
  have h2 := Nat.mul_le_mul_right (2 * m + 16) h1
  omega

private theorem chain_strictMono_bound {m k : ℕ} {F : FlagSignature m k}
    {length : ℕ} (chain : Fin (length + 1) → Fin m)
    (hlead : ∀ a : Fin length, LeadingChild F (chain a.castSucc) (chain a.succ)) :
    ∀ (t : ℕ) (ht : t ≤ length), (chain 0).val + t ≤ (chain ⟨t, by omega⟩).val := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have hprev := ih (by omega)
    have hstep : (chain (⟨t, by omega⟩ : Fin length).castSucc).val <
        (chain (⟨t, by omega⟩ : Fin length).succ).val := (hlead ⟨t, by omega⟩).2.1
    simp only [Fin.castSucc_mk, Fin.succ_mk] at hstep
    omega

/-- Upper bound for every target scale in terms of a fixed iterate of `Real.exp` applied to the
scale read at a shifted anchor `a_q ≤ P.anchor`. -/
private theorem scale_le_towerBound {m k : ℕ} {F : FlagSignature m k}
    (A₀ : FlagSequence F) {B_bg : ℝ} (hB_bg : 0 < B_bg) {idx : ℕ}
    (hbg_idx : ∀ i, |A₀.background idx i| ≤ B_bg) {P : FreePath F}
    {B_full : ℝ} {tuning : Fin k → ℝ} {a_q : ℝ}
    (hp_start : P.start < a_q) (hp_le : a_q ≤ P.anchor)
    (hp_thru : ∀ i, P.referenceLog i P.anchor = Real.log (A₀.scale idx i))
    (hp_rules : ∀ l, GlobalFreeNodeRule A₀ idx P B_full tuning l)
    (htuning : ∀ l, tuning l ≤ 1)
    (hC_le : aimedCoeffBound A₀ B_bg ≤ Real.exp a_q)
    (hexp_diff : Real.exp (P.anchor - a_q) ≤ Real.exp a_q)
    (hexp_le : ∀ i, Real.exp a_q ≤ P.referenceLog i a_q)
    (hord : ∀ i j, i ≤ j → P.referenceLog j a_q ≤ P.referenceLog i a_q) :
    ∀ j : Fin m, A₀.scale idx j ≤
      (Real.exp^[towerBoundSteps m j]) (Real.exp (P.referenceLog j a_q)) := by
  let S' : Fin m → ℝ := fun i => Real.exp (P.referenceLog i a_q)
  have hC4 : 4 ≤ aimedCoeffBound A₀ B_bg := by
    unfold aimedCoeffBound
    have hsum : 0 ≤ ∑ i : Fin m, ∑ r : Fin m, |F.coefficient i r| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hlog4 : ∀ i, 4 ≤ P.referenceLog i a_q := fun i =>
    (hC4.trans hC_le).trans (hexp_le i)
  have hS4 : ∀ i, 4 ≤ S' i := fun i => by
    dsimp [S']
    have := hlog4 i
    linarith [Real.add_one_le_exp (P.referenceLog i a_q)]
  have hlog_le_S : ∀ i, P.referenceLog i a_q ≤ S' i := fun i => by
    dsimp [S']
    linarith [Real.add_one_le_exp (P.referenceLog i a_q)]
  have hS_ord : ∀ i j, i ≤ j → S' j ≤ S' i := fun i j hij =>
    Real.exp_le_exp.2 (hord i j hij)
  have hC_S : ∀ i, aimedCoeffBound A₀ B_bg ≤ S' i := fun i =>
    (hC_le.trans (hexp_le i)).trans (hlog_le_S i)
  have hdiff_S : ∀ i, Real.exp (P.anchor - a_q) ≤ S' i := fun i =>
    (hexp_diff.trans (hexp_le i)).trans (hlog_le_S i)
  have key : ∀ d : ℕ, ∀ j : Fin m, m - 1 - j.val = d →
      A₀.scale idx j ≤ (Real.exp^[towerBoundSteps m j]) (S' j) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro j hj_eq
      have ih_gt : ∀ r : Fin m, j < r →
          A₀.scale idx r ≤ (Real.exp^[towerBoundSteps m r]) (S' r) := by
        intro r hjr
        exact ih (m - 1 - r.val) (by
          have hjlt : j.val < r.val := hjr
          have hrlt : r.val < m := r.isLt
          omega) r rfl
      by_cases hfree : j ∈ Set.range F.freeNode
      · obtain ⟨l, hl_eq⟩ := hfree
        subst hl_eq
        rcases hp_rules l with ⟨hlast, h1⟩ | ⟨next, hnext, h2a | ⟨d_own, child, hcap, hτ0, hgap_lt, _, _, _, _, _⟩⟩ |
          ⟨length, chain, terminal, hlen, hch0, hch_last, hlead, hx0_pos, _, h3⟩
        · -- Branch 1: smallest free node
          have ha_anc : P.start < P.anchor := lt_of_lt_of_le hp_start hp_le
          have hlog_aq : P.referenceLog (F.freeNode l) a_q = Real.exp a_q := by
            rw [P.free_agreement l a_q hp_start, (h1 (a_q : ℂ)).1]
            exact Complex.exp_ofReal_re a_q
          have hlog_anc : Real.log (A₀.scale idx (F.freeNode l)) = Real.exp P.anchor := by
            rw [← hp_thru (F.freeNode l), P.free_agreement l P.anchor ha_anc, (h1 (P.anchor : ℂ)).1]
            exact Complex.exp_ofReal_re P.anchor
          have hprod : Real.exp P.anchor ≤ (S' (F.freeNode l)) ^ 2 := by
            have heq : Real.exp P.anchor = Real.exp a_q * Real.exp (P.anchor - a_q) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [heq]
            have h1' : Real.exp a_q ≤ S' (F.freeNode l) :=
              (hexp_le _).trans (hlog_le_S _)
            have h2' : Real.exp (P.anchor - a_q) ≤ S' (F.freeNode l) := hdiff_S _
            nlinarith [Real.exp_pos a_q, Real.exp_pos (P.anchor - a_q)]
          have hsq : Real.log (A₀.scale idx (F.freeNode l)) ≤
              (Real.exp^[3]) (S' (F.freeNode l)) := by
            rw [hlog_anc]
            exact hprod.trans (sq_le_exp_iter3 (by linarith [hS4 (F.freeNode l)]))
          have hexp4 : A₀.scale idx (F.freeNode l) ≤
              (Real.exp^[4]) (S' (F.freeNode l)) := by
            rw [← Real.exp_log (A₀.positive idx (F.freeNode l)), Function.iterate_succ_apply']
            exact Real.exp_le_exp.2 hsq
          exact hexp4.trans (exp_iter_mono (by unfold towerBoundSteps; omega) _)
        · -- Branch 2a: uncapped gap
          set r := F.freeNode next
          have hjr : F.freeNode l < r := by
            rw [Fin.lt_def]; dsimp [r]; omega
          rcases h2a with ⟨_, hgap_pos, _, hform⟩
          set gap := Real.log (A₀.scale idx (F.freeNode l)) - Real.log (A₀.scale idx r)
          have heval := congrArg Complex.re (hform (a_q : ℂ))
          rw [freePath_freeLog_ofReal P a_q hp_start l,
            freePath_freeLog_ofReal P a_q hp_start next] at heval
          have hexp_re : (((gap : ℂ) * Complex.exp ((a_q : ℂ) - (P.anchor : ℂ))).re) =
              gap * Real.exp (a_q - P.anchor) := by
            rw [show (a_q : ℂ) - (P.anchor : ℂ) = ((a_q - P.anchor : ℝ) : ℂ) by push_cast; ring,
              ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
          simp only [Complex.add_re, Complex.ofReal_re, hexp_re] at heval
          have hr_nonneg : 0 ≤ P.referenceLog r a_q := by linarith [hlog4 r]
          have hgap_prod : gap * Real.exp (a_q - P.anchor) ≤ S' (F.freeNode l) := by
            have : gap * Real.exp (a_q - P.anchor) ≤ P.referenceLog (F.freeNode l) a_q := by
              linarith
            exact this.trans (hlog_le_S _)
          have hgap_bound : gap ≤ (S' (F.freeNode l)) ^ 2 := by
            have hmul := mul_le_mul_of_nonneg_right hgap_prod (Real.exp_nonneg (P.anchor - a_q))
            have hcancel : gap * Real.exp (a_q - P.anchor) * Real.exp (P.anchor - a_q) = gap := by
              rw [mul_assoc, ← Real.exp_add]
              simp
            rw [hcancel] at hmul
            have hd := hdiff_S (F.freeNode l)
            nlinarith [hS4 (F.freeNode l)]
          set W := (Real.exp^[towerBoundSteps m r]) (S' (F.freeNode l))
          have hS_le_W : S' (F.freeNode l) ≤ W := exp_iter_mono (Nat.zero_le _) _
          have hW4 : 4 ≤ W := (hS4 _).trans hS_le_W
          have hr_scale : A₀.scale idx r ≤ W :=
            (ih_gt r hjr).trans ((Real.exp_monotone.iterate _) (hS_ord _ _ hjr.le))
          have hr_log : Real.log (A₀.scale idx r) ≤ W := by
            have := Real.add_one_le_exp (Real.log (A₀.scale idx r))
            rw [Real.exp_log (A₀.positive idx r)] at this
            linarith
          have hlog_sum : Real.log (A₀.scale idx (F.freeNode l)) ≤ (2 * W) ^ 2 := by
            have h1' : Real.log (A₀.scale idx (F.freeNode l)) =
                Real.log (A₀.scale idx r) + gap := by dsimp [gap]; ring
            have h2' : gap ≤ W ^ 2 := by nlinarith [hS4 (F.freeNode l)]
            nlinarith
          have hiter5 : Real.log (A₀.scale idx (F.freeNode l)) ≤ (Real.exp^[5]) W := by
            have h2W : 2 * W ≤ (Real.exp^[2]) W := two_mul_le_exp_iter2 (by linarith)
            have hsq2 : (2 * W) ^ 2 ≤ ((Real.exp^[2]) W) ^ 2 := by
              nlinarith [hW4]
            have hsq3 : ((Real.exp^[2]) W) ^ 2 ≤ (Real.exp^[5]) W := by
              rw [show (5 : ℕ) = 3 + 2 by rfl, Function.iterate_add_apply (f := Real.exp) 3 2 W]
              exact sq_le_exp_iter3 (by
                have := exp_iter_mono (Nat.zero_le 2) W
                linarith)
            exact hlog_sum.trans (hsq2.trans hsq3)
          have hexp6 : A₀.scale idx (F.freeNode l) ≤
              (Real.exp^[towerBoundSteps m r + 6]) (S' (F.freeNode l)) := by
            have hstep6 : Real.exp ((Real.exp^[5]) W) =
                (Real.exp^[towerBoundSteps m r + 6]) (S' (F.freeNode l)) := by
              rw [show towerBoundSteps m r + 6 = 6 + towerBoundSteps m r by omega,
                Function.iterate_add_apply]
              rfl
            rw [← Real.exp_log (A₀.positive idx (F.freeNode l)), ← hstep6]
            exact Real.exp_le_exp.2 hiter5
          exact hexp6.trans (exp_iter_mono (towerBoundSteps_step hjr (by omega)) _)
        · -- Branch 2b: capped gap
          set r := F.freeNode next
          set ch := F.freeNode child
          have hjr : F.freeNode l < r := by rw [Fin.lt_def]; dsimp [r]; omega
          have hjch : F.freeNode l < ch := hcap.2.2.1
          set k_max := max (towerBoundSteps m r) (towerBoundSteps m ch)
          set W := (Real.exp^[k_max]) (S' (F.freeNode l))
          have hr_scale : A₀.scale idx r ≤ W := by
            calc A₀.scale idx r ≤ (Real.exp^[towerBoundSteps m r]) (S' r) := ih_gt r hjr
              _ ≤ (Real.exp^[towerBoundSteps m r]) (S' (F.freeNode l)) :=
                (Real.exp_monotone.iterate _) (hS_ord _ _ hjr.le)
              _ ≤ W := exp_iter_mono (le_max_left _ _) _
          have hch_scale : A₀.scale idx ch ≤ W := by
            calc A₀.scale idx ch ≤ (Real.exp^[towerBoundSteps m ch]) (S' ch) := ih_gt ch hjch
              _ ≤ (Real.exp^[towerBoundSteps m ch]) (S' (F.freeNode l)) :=
                (Real.exp_monotone.iterate _) (hS_ord _ _ hjch.le)
              _ ≤ W := exp_iter_mono (le_max_right _ _) _
          have hr_log : Real.log (A₀.scale idx r) ≤ W := by
            have := Real.add_one_le_exp (Real.log (A₀.scale idx r))
            rw [Real.exp_log (A₀.positive idx r)] at this
            linarith
          have hgap_W : Real.log (A₀.scale idx (F.freeNode l)) - Real.log (A₀.scale idx r) ≤ W := by
            have h1' : tuning l * A₀.scale idx ch ≤ 1 * A₀.scale idx ch :=
              mul_le_mul_of_nonneg_right (htuning l) (A₀.positive idx ch).le
            linarith
          have hW0 : 0 ≤ W := by
            have : 4 ≤ W := (hS4 _).trans (exp_iter_mono (Nat.zero_le _) _)
            linarith
          have hlog_2W : Real.log (A₀.scale idx (F.freeNode l)) ≤ (Real.exp^[2]) W :=
            (by linarith : Real.log (A₀.scale idx (F.freeNode l)) ≤ 2 * W).trans
              (two_mul_le_exp_iter2 hW0)
          have hk_step : k_max + 3 ≤ towerBoundSteps m (F.freeNode l) := by
            have h1' := towerBoundSteps_step hjr (s := 3) (by omega)
            have h2' := towerBoundSteps_step hjch (s := 3) (by omega)
            unfold k_max
            omega
          have hexp3 : A₀.scale idx (F.freeNode l) ≤
              (Real.exp^[k_max + 3]) (S' (F.freeNode l)) := by
            have hstep3 : Real.exp ((Real.exp^[2]) W) =
                (Real.exp^[k_max + 3]) (S' (F.freeNode l)) := by
              rw [show k_max + 3 = 3 + k_max by omega, Function.iterate_add_apply]
              rfl
            rw [← Real.exp_log (A₀.positive idx (F.freeNode l)), ← hstep3]
            exact Real.exp_le_exp.2 hlog_2W
          exact hexp3.trans (exp_iter_mono hk_step _)
        · -- Branch 3: tower boundary
          set r := F.freeNode terminal
          have hchain_end := chain_strictMono_bound chain hlead length le_rfl
          have hlast_eq : (⟨length, by omega⟩ : Fin (length + 1)) = Fin.last length :=
            Fin.ext rfl
          rw [hlast_eq, hch_last, hch0] at hchain_end
          have hjr : F.freeNode l < r := by
            rw [Fin.lt_def]; dsimp [r]; omega
          have hlen_le : length ≤ m := by
            have := r.isLt
            omega
          set tower₀ := (Real.exp^[length - 1]) (A₀.scale idx r ^ 2)
          set x₀ := Real.log (A₀.scale idx (F.freeNode l)) - tower₀ ^ 2
          have heval := congrArg Complex.re (h3 (a_q : ℂ))
          rw [freePath_freeLog_ofReal P a_q hp_start l,
            freePath_freeLog_ofReal P a_q hp_start terminal] at heval
          have hterm_re : ((((Complex.exp^[length - 1])
              (Complex.exp ((P.referenceLog (F.freeNode terminal) a_q : ℝ) : ℂ) ^ 2)) ^ 2).re) =
              (((Real.exp^[length - 1]) (Real.exp (P.referenceLog (F.freeNode terminal) a_q) ^ 2)) ^ 2) := by
            rw [← Complex.ofReal_exp, ← Complex.ofReal_pow, complex_exp_iterate_ofReal,
              ← Complex.ofReal_pow, Complex.ofReal_re]
          have hexp_re : (((x₀ : ℂ) * Complex.exp ((a_q : ℂ) - (P.anchor : ℂ))).re) =
              x₀ * Real.exp (a_q - P.anchor) := by
            rw [show (a_q : ℂ) - (P.anchor : ℂ) = ((a_q - P.anchor : ℝ) : ℂ) by push_cast; ring,
              ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
          simp only [Complex.add_re, Complex.ofReal_re] at heval
          rw [hterm_re, hexp_re] at heval
          have hsq_nonneg : 0 ≤ (((Real.exp^[length - 1])
              (Real.exp (P.referenceLog (F.freeNode terminal) a_q) ^ 2)) ^ 2) := sq_nonneg _
          have hx0_prod : x₀ * Real.exp (a_q - P.anchor) ≤ S' (F.freeNode l) := by
            have : x₀ * Real.exp (a_q - P.anchor) ≤ P.referenceLog (F.freeNode l) a_q := by
              linarith
            exact this.trans (hlog_le_S _)
          have hx0_bound : x₀ ≤ (S' (F.freeNode l)) ^ 2 := by
            have hmul := mul_le_mul_of_nonneg_right hx0_prod (Real.exp_nonneg (P.anchor - a_q))
            have hcancel : x₀ * Real.exp (a_q - P.anchor) * Real.exp (P.anchor - a_q) = x₀ := by
              rw [mul_assoc, ← Real.exp_add]; simp
            rw [hcancel] at hmul
            have hd := hdiff_S (F.freeNode l)
            nlinarith [hS4 (F.freeNode l)]
          set W := (Real.exp^[towerBoundSteps m r]) (S' (F.freeNode l))
          have hS_le_W : S' (F.freeNode l) ≤ W := exp_iter_mono (Nat.zero_le _) _
          have hW4 : 4 ≤ W := (hS4 _).trans hS_le_W
          have hr_scale : A₀.scale idx r ≤ W :=
            (ih_gt r hjr).trans ((Real.exp_monotone.iterate _) (hS_ord _ _ hjr.le))
          have hr_sq : A₀.scale idx r ^ 2 ≤ (Real.exp^[3]) W := by
            have h1' : A₀.scale idx r ^ 2 ≤ W ^ 2 := by
              nlinarith [A₀.positive idx r]
            exact h1'.trans (sq_le_exp_iter3 (by linarith))
          have htower_le : tower₀ ≤ (Real.exp^[length - 1 + 3]) W := by
            change (Real.exp^[length - 1]) (A₀.scale idx r ^ 2) ≤ (Real.exp^[length - 1 + 3]) W
            rw [Function.iterate_add_apply]
            exact (Real.exp_monotone.iterate (length - 1)) hr_sq
          have htower_nonneg : 0 ≤ tower₀ := by
            dsimp [tower₀]
            cases length with
            | zero => omega
            | succ len' =>
              cases len' with
              | zero => simp; positivity
              | succ len'' =>
                rw [Nat.add_sub_cancel, Function.iterate_succ_apply']
                exact Real.exp_nonneg _
          have htower_sq : tower₀ ^ 2 ≤ (Real.exp^[m + 6]) W := by
            have h1' : tower₀ ^ 2 ≤ ((Real.exp^[length - 1 + 3]) W) ^ 2 := by
              nlinarith
            have h2' : ((Real.exp^[length - 1 + 3]) W) ^ 2 ≤
                (Real.exp^[3 + (length - 1 + 3)]) W := by
              rw [Function.iterate_add_apply (f := Real.exp) 3 (length - 1 + 3) W]
              apply sq_le_exp_iter3
              have : 4 ≤ (Real.exp^[length - 1 + 3]) W :=
                hW4.trans (exp_iter_mono (Nat.zero_le _) _)
              linarith
            exact (h1'.trans h2').trans
              (exp_iter_mono (a := 3 + (length - 1 + 3)) (b := m + 6) (by omega) W)
          have hx0_W : x₀ ≤ (Real.exp^[m + 6]) W := by
            have h1' : x₀ ≤ W ^ 2 := by nlinarith [hS4 (F.freeNode l)]
            exact (h1'.trans (sq_le_exp_iter3 (by linarith))).trans
              (exp_iter_mono (a := 3) (b := m + 6) (by omega) W)
          have hlog_all : Real.log (A₀.scale idx (F.freeNode l)) ≤ (Real.exp^[m + 8]) W := by
            have hsum_eq : Real.log (A₀.scale idx (F.freeNode l)) = tower₀ ^ 2 + x₀ := by
              dsimp [x₀]; ring
            have h2Z : tower₀ ^ 2 + x₀ ≤ 2 * (Real.exp^[m + 6]) W := by linarith
            have hZ0 : 0 ≤ (Real.exp^[m + 6]) W := by
              have := hW4.trans (exp_iter_mono (Nat.zero_le (m + 6)) W); linarith
            have hiter2 : 2 * (Real.exp^[m + 6]) W ≤ (Real.exp^[m + 8]) W := by
              rw [show m + 8 = 2 + (m + 6) by omega,
                Function.iterate_add_apply (f := Real.exp) 2 (m + 6) W]
              exact two_mul_le_exp_iter2 hZ0
            rw [hsum_eq]
            exact h2Z.trans hiter2
          have hexp_m9 : A₀.scale idx (F.freeNode l) ≤
              (Real.exp^[towerBoundSteps m r + (m + 9)]) (S' (F.freeNode l)) := by
            have hstep9 : Real.exp ((Real.exp^[m + 8]) W) =
                (Real.exp^[towerBoundSteps m r + (m + 9)]) (S' (F.freeNode l)) := by
              rw [show towerBoundSteps m r + (m + 9) = (1 + (m + 8)) + towerBoundSteps m r by omega,
                Function.iterate_add_apply (f := Real.exp) (1 + (m + 8)) (towerBoundSteps m r) _,
                Function.iterate_add_apply (f := Real.exp) 1 (m + 8) _, Function.iterate_one]
            rw [← Real.exp_log (A₀.positive idx (F.freeNode l)), ← hstep9]
            exact Real.exp_le_exp.2 hlog_all
          exact hexp_m9.trans (exp_iter_mono (towerBoundSteps_step hjr (by omega)) _)
      · -- Case A: dependent node
        have hlt : j.val + 1 < m := by
          by_contra hlast
          exact hfree (Hilbert16.FlagPaths.last_mem_range (by have := j.isLt; omega))
        set r := Hilbert16.FlagPaths.succNode j hlt
        have hjr : j < r := Hilbert16.FlagPaths.succNode_lt j hlt
        set W := (Real.exp^[towerBoundSteps m r]) (S' j)
        have hS_le_W : S' j ≤ W := exp_iter_mono (Nat.zero_le _) _
        have hW4 : 4 ≤ W := (hS4 j).trans hS_le_W
        have hterm : ∀ l : Fin m, F.coefficient j l * A₀.scale idx l ≤
            |F.coefficient j l| * W := by
          intro l
          by_cases hlj : l ≤ j
          · rw [F.triangular j l hlj, zero_mul]
            exact mul_nonneg (abs_nonneg _) (by linarith)
          · have hjl : j < l := lt_of_not_ge hlj
            have hrl : r ≤ l := Hilbert16.FlagPaths.succNode_le_of_lt hlt hjl
            have hl_W : A₀.scale idx l ≤ W := by
              calc A₀.scale idx l ≤ (Real.exp^[towerBoundSteps m l]) (S' l) := ih_gt l hjl
                _ ≤ (Real.exp^[towerBoundSteps m l]) (S' j) :=
                  (Real.exp_monotone.iterate _) (hS_ord j l hjl.le)
                _ ≤ W := exp_iter_mono (towerBoundSteps_anti hrl) _
            calc F.coefficient j l * A₀.scale idx l
                ≤ |F.coefficient j l| * A₀.scale idx l :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) (A₀.positive idx l).le
              _ ≤ |F.coefficient j l| * W :=
                  mul_le_mul_of_nonneg_left hl_W (abs_nonneg _)
        have hsum_le : ∑ l : Fin m, F.coefficient j l * A₀.scale idx l ≤
            (∑ l : Fin m, |F.coefficient j l|) * W := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun l _ => hterm l
        have hcoeff_le_C : (∑ l : Fin m, |F.coefficient j l|) + B_bg ≤
            aimedCoeffBound A₀ B_bg := by
          unfold aimedCoeffBound
          have hrow : ∑ l : Fin m, |F.coefficient j l| ≤
              ∑ i : Fin m, ∑ l : Fin m, |F.coefficient i l| :=
            Finset.single_le_sum (f := fun i => ∑ l : Fin m, |F.coefficient i l|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
              (Finset.mem_univ j)
          linarith
        have hbg_j : A₀.background idx j ≤ B_bg * W := by
          have h1' : A₀.background idx j ≤ B_bg := (le_abs_self _).trans (hbg_idx j)
          nlinarith
        have hdep_log : Real.log (A₀.scale idx j) ≤ W ^ 2 := by
          rw [A₀.exact_dependency idx j hfree]
          have h1' : ∑ l : Fin m, F.coefficient j l * A₀.scale idx l + A₀.background idx j ≤
              ((∑ l : Fin m, |F.coefficient j l|) + B_bg) * W := by linarith
          have h2' : ((∑ l : Fin m, |F.coefficient j l|) + B_bg) * W ≤
              aimedCoeffBound A₀ B_bg * W :=
            mul_le_mul_of_nonneg_right hcoeff_le_C (by linarith)
          have h3' : aimedCoeffBound A₀ B_bg ≤ W := (hC_S j).trans hS_le_W
          nlinarith
        have hiter3 : Real.log (A₀.scale idx j) ≤ (Real.exp^[3]) W :=
          hdep_log.trans (sq_le_exp_iter3 (by linarith))
        have hexp4 : A₀.scale idx j ≤ (Real.exp^[towerBoundSteps m r + 4]) (S' j) := by
          have hstep4 : Real.exp ((Real.exp^[3]) W) =
              (Real.exp^[towerBoundSteps m r + 4]) (S' j) := by
            rw [show towerBoundSteps m r + 4 = 4 + towerBoundSteps m r by omega,
              Function.iterate_add_apply]
            rfl
          rw [← Real.exp_log (A₀.positive idx j), ← hstep4]
          exact Real.exp_le_exp.2 hiter3
        exact hexp4.trans (exp_iter_mono (towerBoundSteps_step hjr (by omega)) _)
  exact fun j => key _ j rfl

/-- Re-anchor a free path to an earlier point `a_q` after `P.start`, rescaling its uncapped
anchors by `exp (a_q - P.anchor)` so that all global continuation formulas remain unchanged. -/
private def reanchorPath {m k : ℕ} {F : FlagSignature m k} (P : FreePath F) (a_q : ℝ)
    (hsa : P.start < a_q) : FreePath F :=
  { P with
    anchor := a_q
    anchor_after_start := hsa
    uncappedAnchor := fun i => (P.uncappedAnchor i).map (· * Real.exp (a_q - P.anchor))
    uncapped_positive := by
      intro i y hy
      rcases h : P.uncappedAnchor i with _ | x
      · simp [h] at hy
      · simp only [h, Option.map_some, Option.some.injEq] at hy
        rw [← hy]
        exact mul_pos (P.uncapped_positive i x h) (Real.exp_pos _) }

private theorem reanchor_exp_shift (c a_q a₀ : ℝ) (z : ℂ) :
    ((c * Real.exp (a_q - a₀) : ℝ) : ℂ) * Complex.exp (z - (a_q : ℂ)) =
      (c : ℂ) * Complex.exp (z - (a₀ : ℂ)) := by
  rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem globalFreeNodeRule_reanchor {m k : ℕ} {F : FlagSignature m k}
    {A₀ A' : FlagSequence F} {idx q : ℕ} {P : FreePath F} {B_full B : ℝ}
    {tuning : Fin k → ℝ} {a_q : ℝ} (hsa : P.start < a_q)
    (hback_eq : a_q - B = P.anchor - B_full)
    (hscale : ∀ i, A'.scale q i = Real.exp (P.referenceLog i a_q))
    (hCap : ∀ i d child, CapOwner A' i d child ↔ CapOwner A₀ i d child)
    (l : Fin k) (hrule : GlobalFreeNodeRule A₀ idx P B_full tuning l) :
    GlobalFreeNodeRule A' q (reanchorPath P a_q hsa) B tuning l := by
  have hlog : ∀ c : Fin k, Real.log (A'.scale q (F.freeNode c)) =
      P.referenceLog (F.freeNode c) a_q := by
    intro c
    rw [hscale (F.freeNode c), Real.log_exp]
  have hfree_aq : ∀ c : Fin k, P.freeLog (a_q : ℂ) c =
      ((Real.log (A'.scale q (F.freeNode c)) : ℝ) : ℂ) := by
    intro c
    rw [freePath_freeLog_ofReal P a_q hsa c, hlog c]
  rcases hrule with ⟨hlast, h1⟩ |
    ⟨next, hnext, ⟨hnoCap, hgap0, hunc0, hform⟩ |
      ⟨d, child, hcap0, hτ0, hgap_lt0, hfloor0, hunc0, hgap0, hx0_pos, hform⟩⟩ |
    ⟨length, chain, terminal, hlen, hch0, hch_last, hlead, hx0_pos, hunc0, hform⟩
  · -- Branch 1: smallest free node
    refine Or.inl ⟨hlast, fun z => ⟨(h1 z).1, ?_⟩⟩
    change (P.uncappedAnchor (F.freeNode l)).map _ = none
    rw [(h1 z).2]
    rfl
  · -- Branch 2a: uncapped gap
    refine Or.inr (Or.inl ⟨next, hnext, Or.inl ?_⟩)
    set gap₀ := Real.log (A₀.scale idx (F.freeNode l)) -
      Real.log (A₀.scale idx (F.freeNode next))
    have heval := congrArg Complex.re (hform (a_q : ℂ))
    rw [hfree_aq l, hfree_aq next] at heval
    have hexp_re : (((gap₀ : ℂ) * Complex.exp ((a_q : ℂ) - (P.anchor : ℂ))).re) =
        gap₀ * Real.exp (a_q - P.anchor) := by
      rw [show (a_q : ℂ) - (P.anchor : ℂ) = ((a_q - P.anchor : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
    simp only [Complex.add_re, Complex.ofReal_re, hexp_re] at heval
    have hgap_eq : Real.log (A'.scale q (F.freeNode l)) -
        Real.log (A'.scale q (F.freeNode next)) = gap₀ * Real.exp (a_q - P.anchor) := by
      linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ⟨d', c', hc'⟩
      exact hnoCap ⟨d', c', (hCap _ _ _).1 hc'⟩
    · rw [hgap_eq]
      exact mul_pos hgap0 (Real.exp_pos _)
    · change (P.uncappedAnchor (F.freeNode l)).map (· * Real.exp (a_q - P.anchor)) = _
      rw [hunc0, Option.map_some, hgap_eq]
    · intro z
      change P.freeLog z l = P.freeLog z next +
        ((Real.log (A'.scale q (F.freeNode l)) -
          Real.log (A'.scale q (F.freeNode next)) : ℝ) : ℂ) * Complex.exp (z - (a_q : ℂ))
      rw [hgap_eq, reanchor_exp_shift]
      exact hform z
  · -- Branch 2b: capped gap
    refine Or.inr (Or.inl ⟨next, hnext, Or.inr ⟨d, child, (hCap _ _ _).2 hcap0, hτ0, ?_⟩⟩)
    set gap₀ := Real.log (A₀.scale idx (F.freeNode l)) -
      Real.log (A₀.scale idx (F.freeNode next))
    set y₀ := tuning l * A₀.scale idx (F.freeNode child)
    set x₀ := y₀ * Real.log (y₀ / (y₀ - gap₀))
    set y' := tuning l * A'.scale q (F.freeNode child)
    set x_scaled := x₀ * Real.exp (a_q - P.anchor)
    have hy' : 0 < y' := mul_pos hτ0 (A'.positive q _)
    have hx_scaled : 0 < x_scaled := mul_pos hx0_pos (Real.exp_pos _)
    have heval := congrArg Complex.re (hform (a_q : ℂ))
    rw [hfree_aq l, hfree_aq next, hfree_aq child] at heval
    have hexp_child : Complex.exp ((Real.log (A'.scale q (F.freeNode child)) : ℝ) : ℂ) =
        (A'.scale q (F.freeNode child) : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log (A'.positive q _)]
    have hx_aq : (x₀ : ℂ) * Complex.exp ((a_q : ℂ) - (P.anchor : ℂ)) = (x_scaled : ℂ) := by
      change (x₀ : ℂ) * Complex.exp ((a_q : ℂ) - (P.anchor : ℂ)) =
        ((x₀ * Real.exp (a_q - P.anchor) : ℝ) : ℂ)
      rw [Complex.ofReal_mul x₀ (Real.exp (a_q - P.anchor)), Complex.ofReal_exp]
      congr 2
      push_cast
      ring
    have hy_aq : (tuning l : ℂ) * Complex.exp ((Real.log (A'.scale q (F.freeNode child)) : ℝ) : ℂ) =
        (y' : ℂ) := by
      rw [hexp_child]; dsimp [y']; push_cast; rfl
    have hcap_re : (((tuning l : ℂ) *
        Complex.exp ((Real.log (A'.scale q (F.freeNode child)) : ℝ) : ℂ) *
        (1 - Complex.exp (-((x₀ : ℂ) * Complex.exp ((a_q : ℂ) - (P.anchor : ℂ)) /
          ((tuning l : ℂ) * Complex.exp ((Real.log (A'.scale q (F.freeNode child)) : ℝ) : ℂ)))))).re) =
        y' * (1 - Real.exp (-(x_scaled / y'))) := by
      rw [hx_aq, hy_aq, ← Complex.ofReal_div, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
        show (1 : ℂ) - ((Real.exp (-(x_scaled / y')) : ℝ) : ℂ) =
          ((1 - Real.exp (-(x_scaled / y')) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    simp only [Complex.add_re, Complex.ofReal_re] at heval
    rw [hcap_re] at heval
    set gap' := Real.log (A'.scale q (F.freeNode l)) -
      Real.log (A'.scale q (F.freeNode next))
    have hgap'_eq : gap' = y' * (1 - Real.exp (-(x_scaled / y'))) := by
      dsimp [gap']; linarith
    have hexp_lt1 : Real.exp (-(x_scaled / y')) < 1 :=
      Real.exp_lt_one_iff.2 (neg_lt_zero.2 (div_pos hx_scaled hy'))
    have hexp_pos : 0 < Real.exp (-(x_scaled / y')) := Real.exp_pos _
    have hgap'_pos : 0 < gap' := by
      rw [hgap'_eq]
      exact mul_pos hy' (by linarith)
    have hgap'_lt : gap' < y' := by
      rw [hgap'_eq]
      nlinarith
    have hx'_eq : y' * Real.log (y' / (y' - gap')) = x_scaled := by
      have hsub : y' - gap' = y' * Real.exp (-(x_scaled / y')) := by
        rw [hgap'_eq]; ring
      have hquot : y' / (y' - gap') = Real.exp (x_scaled / y') := by
        rw [hsub, div_mul_eq_div_div, div_self hy'.ne', one_div, ← Real.exp_neg, neg_neg]
      rw [hquot, Real.log_exp, mul_div_cancel₀ _ hy'.ne']
    refine ⟨hgap'_lt, ?_, ?_, hgap'_pos, ?_, ?_⟩
    · change Real.rpow (P.scale (F.freeNode child) (a_q - B)) (-(1 / 4 : ℝ)) ≤ tuning l
      rw [hback_eq]
      exact hfloor0
    · change (P.uncappedAnchor (F.freeNode l)).map _ = none
      rw [hunc0]
      rfl
    · rw [hx'_eq]
      exact hx_scaled
    · intro z
      change P.freeLog z l = P.freeLog z next +
        (tuning l : ℂ) * Complex.exp (P.freeLog z child) *
          (1 - Complex.exp (-(((y' * Real.log (y' / (y' - gap')) : ℝ) : ℂ) *
            Complex.exp (z - (a_q : ℂ)) /
              ((tuning l : ℂ) * Complex.exp (P.freeLog z child)))))
      rw [hx'_eq]
      dsimp [x_scaled]
      rw [reanchor_exp_shift]
      exact hform z
  · -- Branch 3: tower boundary
    refine Or.inr (Or.inr ⟨length, chain, terminal, hlen, hch0, hch_last, hlead, ?_⟩)
    set x₀ := Real.log (A₀.scale idx (F.freeNode l)) -
      ((Real.exp^[length - 1]) (A₀.scale idx (F.freeNode terminal) ^ 2)) ^ 2
    set tower' := (Real.exp^[length - 1]) (A'.scale q (F.freeNode terminal) ^ 2)
    have heval := congrArg Complex.re (hform (a_q : ℂ))
    rw [hfree_aq l, hfree_aq terminal] at heval
    have hterm_re : ((((Complex.exp^[length - 1])
        (Complex.exp ((Real.log (A'.scale q (F.freeNode terminal)) : ℝ) : ℂ) ^ 2)) ^ 2).re) =
        tower' ^ 2 := by
      rw [← Complex.ofReal_exp, Real.exp_log (A'.positive q _), ← Complex.ofReal_pow,
        complex_exp_iterate_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
    have hexp_re : (((x₀ : ℂ) * Complex.exp ((a_q : ℂ) - (P.anchor : ℂ))).re) =
        x₀ * Real.exp (a_q - P.anchor) := by
      rw [show (a_q : ℂ) - (P.anchor : ℂ) = ((a_q - P.anchor : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
    simp only [Complex.add_re, Complex.ofReal_re, hterm_re, hexp_re] at heval
    have hx'_eq : Real.log (A'.scale q (F.freeNode l)) - tower' ^ 2 =
        x₀ * Real.exp (a_q - P.anchor) := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hx'_eq]
      exact mul_pos hx0_pos (Real.exp_pos _)
    · change (P.uncappedAnchor (F.freeNode l)).map (· * Real.exp (a_q - P.anchor)) = _
      rw [hunc0, Option.map_some, hx'_eq]
    · intro z
      change P.freeLog z l =
        ((Complex.exp^[length - 1]) (Complex.exp (P.freeLog z terminal) ^ 2)) ^ 2 +
          ((Real.log (A'.scale q (F.freeNode l)) - tower' ^ 2 : ℝ) : ℂ) *
            Complex.exp (z - (a_q : ℂ))
      rw [hx'_eq, reanchor_exp_shift]
      exact hform z

private theorem freeNodeRule_of_global {m k : ℕ} {F : FlagSignature m k}
    {A' : FlagSequence F} {q : ℕ} {P : FreePath F} {B : ℝ} {tuning : Fin k → ℝ} {l : Fin k}
    (h : GlobalFreeNodeRule A' q P B tuning l) :
    FreeNodeRule A' q P B tuning l := by
  rcases h with ⟨hlast, h1⟩ | ⟨next, hnext, ⟨hnc, hg, hu, hf⟩ | ⟨d, c, hc, hτ, hglt, hfl, hu, hg, hx, hf⟩⟩ |
    ⟨len, ch, term, hlen, hc0, hcl, hld, hx, hu, hf⟩
  · exact Or.inl ⟨hlast, fun z _ => h1 z⟩
  · exact Or.inr (Or.inl ⟨next, hnext, Or.inl ⟨hnc, hg, hu, fun z _ => hf z⟩⟩)
  · exact Or.inr (Or.inl ⟨next, hnext, Or.inr ⟨d, c, hc, hτ, hglt, hfl, hu, hg, hx, fun z _ => hf z⟩⟩)
  · exact Or.inr (Or.inr ⟨len, ch, term, hlen, hc0, hcl, hld, hx, hu, fun z _ => hf z⟩)

/-- Diagonal construction of a saturated re-anchored flag sequence `A'` and explicit global-rule
paths `X₀` with backstep `B`, anchored at `τ_q - q` and hitting the `σ₀ q`-th free target scales
at `anchor + q`. Source: 02-flags.tex:288–336,429–487; 03-separation.tex:911–919,1211–1299. -/
private theorem exists_aimedPaths {m k : ℕ} {F : FlagSignature m k}
    (A₀ : FlagSequence F) (hA₀ : Saturated A₀) (hm : 0 < m) (B : ℝ) (hB : 0 < B) :
    ∃ (σ₀ : ℕ → ℕ) (A' : FlagSequence F) (_ : Saturated A')
      (X₀ : ExplicitFlagPaths A' B),
      StrictMono σ₀ ∧ X₀.subsequence = id ∧ X₀.GlobalRules ∧
      (∀ q, (X₀.path q).domain = {z : ℂ | (X₀.path q).start < z.re}) ∧
      (∀ q l, (X₀.path q).freeLog (((X₀.path q).anchor + (q : ℝ) : ℝ) : ℂ) l =
        ((Real.log (A₀.scale (σ₀ q) (F.freeNode l)) : ℝ) : ℂ)) := by
  classical
  obtain ⟨B_bg, hB_bg, hbg_all⟩ := flagSequence_background_bound A₀
  let B_q : ℕ → ℝ := fun q => (q : ℝ) + B
  have hB_q : ∀ q, 0 < B_q q := fun q => by dsimp [B_q]; positivity
  let X_fam : ∀ q, ExplicitFlagPaths A₀ (B_q q) :=
    fun q => Hilbert16.FlagPaths.explicitFlagPaths A₀ hA₀ hm (B_q q) (hB_q q).le
  have hX_dom : ∀ q n, ((X_fam q).path n).domain = {z : ℂ | ((X_fam q).path n).start < z.re} :=
    fun q n => Hilbert16.FlagPaths.explicitFlagPaths_domain A₀ hA₀ hm (B_q q) (hB_q q).le n
  have hX_glob : ∀ q, (X_fam q).GlobalRules :=
    fun q => Hilbert16.FlagPaths.explicitFlagPaths_globalRules A₀ hA₀ hm (B_q q) (hB_q q).le
  let V_fam : ∀ q, ControlledPathVariations (X_fam q) 1 :=
    fun q => constantVariations hB_bg hbg_all (X_fam q) (hX_dom q)
  let a_fn : ℕ → ℕ → ℝ := fun q n => ((X_fam q).path n).anchor - (q : ℝ)
  have hstart_lt_a : ∀ q n, Hilbert16.FlagPaths.startOf (V_fam q) n < a_fn q n := by
    intro q n
    change ((X_fam q).path n).anchor - ((q : ℝ) + B) < ((X_fam q).path n).anchor - (q : ℝ)
    linarith
  have hp_start_back : ∀ q n, ((X_fam q).path n).start < a_fn q n - B := by
    intro q n
    have h1 := (X_fam q).backstep n
    dsimp [a_fn, B_q] at h1 ⊢
    linarith
  have hp_start_a : ∀ q n, ((X_fam q).path n).start < a_fn q n := by
    intro q n
    linarith [hp_start_back q n, hB]
  have ha_le_anc : ∀ q n, a_fn q n ≤ ((X_fam q).path n).anchor := by
    intro q n
    dsimp [a_fn]
    have : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    linarith
  let GoodAimedN : ℕ → ℕ → Prop := fun q n =>
    max (Real.log (aimedCoeffBound A₀ B_bg)) (2 * ((q : ℝ) + 1)) ≤ a_fn q n ∧
    Hilbert16.FlagPaths.tuningMass (X_fam q) n ≤ 1 / ((q : ℝ) + 1) ∧
    (∀ i : Fin m, ∀ u : ℝ, Hilbert16.FlagPaths.startOf (V_fam q) n < u →
      Real.exp u ≤ ((X_fam q).path n).referenceLog i u ∧
        0 < deriv (((X_fam q).path n).referenceLog i) u) ∧
    (∀ i j : Fin m, i ≤ j →
      ((X_fam q).path n).referenceLog j (a_fn q n) ≤
        ((X_fam q).path n).referenceLog i (a_fn q n)) ∧
    (∀ i j : Fin m, i < j →
      (q : ℝ) ≤ ((X_fam q).path n).referenceLog i (a_fn q n) -
        ((X_fam q).path n).referenceLog j (a_fn q n)) ∧
    (∀ (d : Fin m) (hd : d ∉ Set.range F.freeNode) (hlt : d.val + 1 < m),
      Hilbert16.FlagPaths.succNode d hlt ∈ Set.range F.freeNode →
      3 / 4 * F.coefficient d (Hilbert16.FlagPaths.leadingOf d hd) *
          Real.exp (((X_fam q).path n).referenceLog (Hilbert16.FlagPaths.leadingOf d hd) (a_fn q n)) ≤
        ((X_fam q).path n).referenceLog d (a_fn q n) ∧
      ∀ e : Fin m, d < e → e ≤ Hilbert16.FlagPaths.leadingOf d hd →
        ((X_fam q).path n).referenceLog e (a_fn q n) ≤
          ((X_fam q).path n).referenceLog (Hilbert16.FlagPaths.leadingOf d hd) (a_fn q n) +
            ((m : ℝ) * Hilbert16.FlagPaths.tuningMass (X_fam q) n) *
              Real.exp (((X_fam q).path n).referenceLog (Hilbert16.FlagPaths.leadingOf d hd) (a_fn q n))) ∧
    (∀ i j : Fin m, i < j → ¬ SameHeight A₀ i j →
      (Real.exp^[towerBoundSteps m i + q]) (A₀.scale ((X_fam q).subsequence n) j) <
        A₀.scale ((X_fam q).subsequence n) i)
  have hev_good : ∀ q, ∀ᶠ n in atTop, GoodAimedN q n := by
    intro q
    have hall : ∀ i : Fin m, Hilbert16.FlagPaths.Good (V_fam q) 1 i :=
      Hilbert16.FlagPaths.good_all (V := V_fam q) (S := 1) hA₀ le_rfl le_rfl
    have hev1 : ∀ᶠ n in atTop,
        max (Real.log (aimedCoeffBound A₀ B_bg)) (2 * ((q : ℝ) + 1)) ≤ a_fn q n := by
      have hdiv : Tendsto (a_fn q) atTop atTop := by
        simpa [a_fn, sub_eq_add_neg] using
          tendsto_atTop_add_const_right atTop (-(q : ℝ)) (X_fam q).anchors_diverge
      exact hdiv.eventually_ge_atTop _
    have hev2 : ∀ᶠ n in atTop,
        Hilbert16.FlagPaths.tuningMass (X_fam q) n ≤ 1 / ((q : ℝ) + 1) := by
      have hlt := (tendsto_order.1 (Hilbert16.FlagPaths.tendsto_tuningMass (X := X_fam q))).2
        (1 / ((q : ℝ) + 1)) (by positivity)
      exact hlt.mono fun _ h => h.le
    have hev3 : ∀ᶠ n in atTop, ∀ i : Fin m, ∀ u : ℝ,
        Hilbert16.FlagPaths.startOf (V_fam q) n < u →
          Real.exp u ≤ ((X_fam q).path n).referenceLog i u ∧
            0 < deriv (((X_fam q).path n).referenceLog i) u := by
      refine eventually_all.2 fun i => ?_
      obtain ⟨n₀, hn₀⟩ := (hall i).exp_le.and (Hilbert16.FlagPaths.rate_pos (hall i))
      exact eventually_atTop.2 ⟨n₀, hn₀⟩
    have hev4 : ∀ᶠ n in atTop, ∀ i j : Fin m, i ≤ j →
        ((X_fam q).path n).referenceLog j (a_fn q n) ≤
          ((X_fam q).path n).referenceLog i (a_fn q n) := by
      have hp : ∀ p : Fin m × Fin m, ∀ᶠ n in atTop, p.1 ≤ p.2 →
          ((X_fam q).path n).referenceLog p.2 (a_fn q n) ≤
            ((X_fam q).path n).referenceLog p.1 (a_fn q n) := by
        intro p
        by_cases hle : p.1 ≤ p.2
        · obtain ⟨n₀, hn₀⟩ := Hilbert16.FlagPaths.value_le_of_le hle (hall p.1)
          exact eventually_atTop.2 ⟨n₀, fun n hn _ => hn₀ n hn (a_fn q n) (hstart_lt_a q n)⟩
        · exact Eventually.of_forall fun _ h => absurd h hle
      exact (eventually_all.2 hp).mono fun n hn i j hij => hn (i, j) hij
    have hev5 : ∀ᶠ n in atTop, ∀ i j : Fin m, i < j →
        (q : ℝ) ≤ ((X_fam q).path n).referenceLog i (a_fn q n) -
          ((X_fam q).path n).referenceLog j (a_fn q n) := by
      have hp : ∀ p : Fin m × Fin m, ∀ᶠ n in atTop, p.1 < p.2 →
          (q : ℝ) ≤ ((X_fam q).path n).referenceLog p.1 (a_fn q n) -
            ((X_fam q).path n).referenceLog p.2 (a_fn q n) := by
        intro p
        by_cases hlt : p.1 < p.2
        · obtain ⟨n₀, hn₀⟩ := (hall p.1).gap_large p.2 hlt (q : ℝ)
          exact eventually_atTop.2 ⟨n₀, fun n hn _ => hn₀ n hn (a_fn q n) (hstart_lt_a q n)⟩
        · exact Eventually.of_forall fun _ h => absurd h hlt
      exact (eventually_all.2 hp).mono fun n hn i j hij => hn (i, j) hij
    have hev6 : ∀ᶠ n in atTop, ∀ (d : Fin m) (hd : d ∉ Set.range F.freeNode)
        (hlt : d.val + 1 < m), Hilbert16.FlagPaths.succNode d hlt ∈ Set.range F.freeNode →
        3 / 4 * F.coefficient d (Hilbert16.FlagPaths.leadingOf d hd) *
            Real.exp (((X_fam q).path n).referenceLog (Hilbert16.FlagPaths.leadingOf d hd) (a_fn q n)) ≤
          ((X_fam q).path n).referenceLog d (a_fn q n) ∧
        ∀ e : Fin m, d < e → e ≤ Hilbert16.FlagPaths.leadingOf d hd →
          ((X_fam q).path n).referenceLog e (a_fn q n) ≤
            ((X_fam q).path n).referenceLog (Hilbert16.FlagPaths.leadingOf d hd) (a_fn q n) +
              ((m : ℝ) * Hilbert16.FlagPaths.tuningMass (X_fam q) n) *
                Real.exp (((X_fam q).path n).referenceLog (Hilbert16.FlagPaths.leadingOf d hd) (a_fn q n)) := by
      refine eventually_all.2 fun d => ?_
      by_cases hd : d ∉ Set.range F.freeNode
      · by_cases hlt : d.val + 1 < m
        · by_cases hsucc : Hilbert16.FlagPaths.succNode d hlt ∈ Set.range F.freeNode
          · have hlc := Hilbert16.FlagPaths.leadingChild_leadingOf hd
            obtain ⟨ck, hck⟩ := Hilbert16.FlagPaths.free_of_between_leading hA₀ hd
              (rfl : (Hilbert16.FlagPaths.succNode d hlt).val = d.val + 1) hsucc hlc hlc.2.1 le_rfl
            have hck_lc : LeadingChild F d (F.freeNode ck) := by rw [hck]; exact hlc
            obtain ⟨n₁, hn₁⟩ := (hall d).leading hd
            have hev_lead : ∀ᶠ n in atTop,
                3 / 4 * F.coefficient d (Hilbert16.FlagPaths.leadingOf d hd) *
                    Real.exp (((X_fam q).path n).referenceLog (Hilbert16.FlagPaths.leadingOf d hd) (a_fn q n)) ≤
                  ((X_fam q).path n).referenceLog d (a_fn q n) :=
              eventually_atTop.2 ⟨n₁, fun n hn => (hn₁ n hn (a_fn q n) (hstart_lt_a q n)).1⟩
            have hev_cap : ∀ e : Fin m, ∀ᶠ n in atTop,
                d < e → e ≤ Hilbert16.FlagPaths.leadingOf d hd →
                  ((X_fam q).path n).referenceLog e (a_fn q n) ≤
                    ((X_fam q).path n).referenceLog (Hilbert16.FlagPaths.leadingOf d hd) (a_fn q n) +
                      ((m : ℝ) * Hilbert16.FlagPaths.tuningMass (X_fam q) n) *
                        Real.exp (((X_fam q).path n).referenceLog (Hilbert16.FlagPaths.leadingOf d hd) (a_fn q n)) := by
              intro e
              by_cases hde : d < e ∧ e ≤ Hilbert16.FlagPaths.leadingOf d hd
              · set t := (F.freeNode ck).val - e.val
                have het : e.val + t = (F.freeNode ck).val := by
                  have : e.val ≤ (F.freeNode ck).val := by rw [hck]; exact hde.2
                  omega
                have htm : (t : ℝ) ≤ (m : ℝ) := by
                  exact_mod_cast (by have := (F.freeNode ck).isLt; omega : t ≤ m)
                obtain ⟨n₂, hn₂⟩ := Hilbert16.FlagPaths.cap_chain hA₀ hd hlt hsucc hck_lc
                  (hall (F.freeNode ck)) t e hde.1 het
                refine eventually_atTop.2 ⟨n₂, fun n hn _ _ => ?_⟩
                have hc := (hn₂ n hn (a_fn q n) (hstart_lt_a q n)).1
                change ((X_fam q).path n).referenceLog e (a_fn q n) ≤
                  ((X_fam q).path n).referenceLog (F.freeNode ck) (a_fn q n) +
                    (t : ℝ) * Hilbert16.FlagPaths.tuningMass (X_fam q) n *
                      Real.exp (((X_fam q).path n).referenceLog (F.freeNode ck) (a_fn q n)) at hc
                rw [hck] at hc
                have hτ0 := Hilbert16.FlagPaths.tuningMass_nonneg (X := X_fam q) n
                have hZ0 := Real.exp_nonneg (((X_fam q).path n).referenceLog
                  (Hilbert16.FlagPaths.leadingOf d hd) (a_fn q n))
                have hmul : (t : ℝ) * Hilbert16.FlagPaths.tuningMass (X_fam q) n *
                    Real.exp (((X_fam q).path n).referenceLog (Hilbert16.FlagPaths.leadingOf d hd) (a_fn q n)) ≤
                    ((m : ℝ) * Hilbert16.FlagPaths.tuningMass (X_fam q) n) *
                    Real.exp (((X_fam q).path n).referenceLog (Hilbert16.FlagPaths.leadingOf d hd) (a_fn q n)) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htm hτ0) hZ0
                linarith
              · exact Eventually.of_forall fun _ h1' h2' => absurd ⟨h1', h2'⟩ hde
            exact (hev_lead.and (eventually_all.2 hev_cap)).mono
              fun _ ⟨hl, hc⟩ _ _ _ => ⟨hl, hc⟩
          · exact Eventually.of_forall fun _ _ _ hs => absurd hs hsucc
        · exact Eventually.of_forall fun _ _ hl => absurd hl hlt
      · exact Eventually.of_forall fun _ hd' => absurd hd' hd
    have hev7 : ∀ᶠ n in atTop, ∀ i j : Fin m, i < j → ¬ SameHeight A₀ i j →
        (Real.exp^[towerBoundSteps m i + q]) (A₀.scale ((X_fam q).subsequence n) j) <
          A₀.scale ((X_fam q).subsequence n) i := by
      have hp : ∀ p : Fin m × Fin m, ∀ᶠ n in atTop, p.1 < p.2 → ¬ SameHeight A₀ p.1 p.2 →
          (Real.exp^[towerBoundSteps m p.1 + q]) (A₀.scale ((X_fam q).subsequence n) p.2) <
            A₀.scale ((X_fam q).subsequence n) p.1 := by
        intro p
        by_cases hcond : p.1 < p.2 ∧ ¬ SameHeight A₀ p.1 p.2
        · rcases hA₀.1 p.1 p.2 hcond.1 with hs | hsep
          · exact absurd hs hcond.2
          · exact ((X_fam q).strictMono.tendsto_atTop.eventually
              (hsep (towerBoundSteps m p.1 + q))).mono fun _ h _ _ => h
        · exact Eventually.of_forall fun _ h1' h2' => absurd ⟨h1', h2'⟩ hcond
      exact (eventually_all.2 hp).mono fun n hn i j hij hns => hn (i, j) hij hns
    filter_upwards [hev1, hev2, hev3, hev4, hev5, hev6, hev7] with n h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have hex_step : ∀ q M : ℕ, ∃ n : ℕ, GoodAimedN q n ∧ M < (X_fam q).subsequence n := by
    intro q M
    have hgt : ∀ᶠ n in atTop, M < (X_fam q).subsequence n :=
      (X_fam q).strictMono.tendsto_atTop.eventually_gt_atTop M
    exact ((hev_good q).and hgt).exists
  let n_seq : ℕ → ℕ := Nat.rec
    (Classical.choose (hex_step 0 0))
    (fun q prev => Classical.choose (hex_step (q + 1) ((X_fam q).subsequence prev)))
  have hn_good : ∀ q, GoodAimedN q (n_seq q) := by
    intro q
    cases q with
    | zero => exact (Classical.choose_spec (hex_step 0 0)).1
    | succ q => exact (Classical.choose_spec (hex_step (q + 1) ((X_fam q).subsequence (n_seq q)))).1
  let σ₀ : ℕ → ℕ := fun q => (X_fam q).subsequence (n_seq q)
  have hσ₀ : StrictMono σ₀ := by
    refine strictMono_nat_of_lt_succ fun q => ?_
    exact (Classical.choose_spec (hex_step (q + 1) ((X_fam q).subsequence (n_seq q)))).2
  let P_sel : ℕ → FreePath F := fun q => (X_fam q).path (n_seq q)
  let a_sel : ℕ → ℝ := fun q => a_fn q (n_seq q)
  have ha_ge_max : ∀ q : ℕ, max (Real.log (aimedCoeffBound A₀ B_bg)) (2 * ((q : ℝ) + 1)) ≤ a_sel q :=
    fun q => (hn_good q).1
  have ha_ge_q : ∀ q : ℕ, (q : ℝ) ≤ a_sel q := by
    intro q
    have h := (le_max_right _ _).trans (ha_ge_max q)
    have : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    linarith
  have ha_ge_2q : ∀ q : ℕ, 2 * ((q : ℝ) + 1) ≤ a_sel q :=
    fun q => (le_max_right _ _).trans (ha_ge_max q)
  have hC_exp : ∀ q, aimedCoeffBound A₀ B_bg ≤ Real.exp (a_sel q) := by
    intro q
    have hCpos : 0 < aimedCoeffBound A₀ B_bg := by
      unfold aimedCoeffBound
      have : 0 ≤ ∑ i : Fin m, ∑ r : Fin m, |F.coefficient i r| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      positivity
    rw [← Real.exp_log hCpos]
    exact Real.exp_le_exp.2 ((le_max_left _ _).trans (ha_ge_max q))
  have A'_div : ∀ i : Fin m, Tendsto (fun q => Real.exp ((P_sel q).referenceLog i (a_sel q)))
      atTop atTop := by
    intro i
    refine tendsto_atTop_mono (fun q => ?_) tendsto_natCast_atTop_atTop
    have hexp_u := ((hn_good q).2.2.1 i (a_sel q) (hstart_lt_a q (n_seq q))).1
    have hq_le := ha_ge_q q
    have hu_exp : a_sel q ≤ Real.exp (a_sel q) := by linarith [Real.add_one_le_exp (a_sel q)]
    have hr_exp : (P_sel q).referenceLog i (a_sel q) ≤
        Real.exp ((P_sel q).referenceLog i (a_sel q)) := by
      linarith [Real.add_one_le_exp ((P_sel q).referenceLog i (a_sel q))]
    linarith
  have A'_hier : ∀ i j : Fin m, i < j →
      Tendsto (fun q => Real.exp ((P_sel q).referenceLog j (a_sel q)) /
        Real.exp ((P_sel q).referenceLog i (a_sel q))) atTop (𝓝 0) := by
    intro i j hij
    have hlim : Tendsto (fun q : ℕ => Real.exp (-(q : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero (fun q => div_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
      (fun q => ?_) hlim
    rw [← Real.exp_sub]
    apply Real.exp_le_exp.2
    have hgap := (hn_good q).2.2.2.2.1 i j hij
    linarith
  let A' : FlagSequence F :=
    { scale := fun q i => Real.exp ((P_sel q).referenceLog i (a_sel q))
      positive := fun _ _ => Real.exp_pos _
      diverges := A'_div
      hierarchy := A'_hier
      background := fun q => A₀.background (σ₀ q)
      backgroundLimit := A₀.backgroundLimit
      background_converges := A₀.background_converges.comp hσ₀.tendsto_atTop
      exact_dependency := by
        intro q i hi
        rw [Real.log_exp, (P_sel q).dependent_agreement i (a_sel q) (hp_start_a q (n_seq q)) hi,
          (X_fam q).background_constant (n_seq q) (a_sel q)] }
  -- Monotonicity of referenceLog gives A'.scale q i ≤ A₀.scale (σ₀ q) i
  have hscale_le_A₀ : ∀ q i, A'.scale q i ≤ A₀.scale (σ₀ q) i := by
    intro q i
    have hmono : MonotoneOn ((P_sel q).referenceLog i) (Ici (a_sel q)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      · exact ((P_sel q).referenceLog_smooth i).continuous.continuousOn
      · exact (((P_sel q).referenceLog_smooth i).differentiable (by simp)).differentiableOn
      · intro x hx
        rw [interior_Ici] at hx
        exact (((hn_good q).2.2.1 i x (lt_trans (hstart_lt_a q (n_seq q)) hx)).2).le
    have hle := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 (ha_le_anc q (n_seq q))) (ha_le_anc q (n_seq q))
    rw [(X_fam q).through_anchor (n_seq q) i] at hle
    calc A'.scale q i = Real.exp ((P_sel q).referenceLog i (a_sel q)) := rfl
      _ ≤ Real.exp (Real.log (A₀.scale (σ₀ q) i)) := Real.exp_le_exp.2 hle
      _ = A₀.scale (σ₀ q) i := Real.exp_log (A₀.positive (σ₀ q) i)
  -- Tower bound gives A₀.scale (σ₀ q) j ≤ (Real.exp^[towerBoundSteps m j]) (A'.scale q j)
  have hA₀_le_tower : ∀ q j,
      A₀.scale (σ₀ q) j ≤ (Real.exp^[towerBoundSteps m j]) (A'.scale q j) := by
    intro q j
    refine scale_le_towerBound A₀ hB_bg (hbg_all (σ₀ q))
      (hp_start_a q (n_seq q)) (ha_le_anc q (n_seq q))
      ((X_fam q).through_anchor (n_seq q))
      (hX_glob q (n_seq q))
      (fun l => ?_)
      (hC_exp q)
      (?_)
      (fun i => ((hn_good q).2.2.1 i (a_sel q) (hstart_lt_a q (n_seq q))).1)
      ((hn_good q).2.2.2.1) j
    · have h1 : (X_fam q).tuning (n_seq q) l ≤ Hilbert16.FlagPaths.tuningMass (X_fam q) (n_seq q) :=
        (le_abs_self _).trans (Finset.single_le_sum (f := fun l' => |(X_fam q).tuning (n_seq q) l'|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ l))
      have h2 := (hn_good q).2.1
      have h3 : 1 / ((q : ℝ) + 1) ≤ 1 := div_le_self zero_le_one (by
        have : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q; linarith)
      linarith
    · have hdiff : (P_sel q).anchor - a_sel q = (q : ℝ) := by
        dsimp [P_sel, a_sel, a_fn]; ring
      rw [hdiff]
      exact Real.exp_le_exp.2 (ha_ge_q q)
  have hscale_ord : ∀ q (i j : Fin m), i ≤ j → A'.scale q j ≤ A'.scale q i :=
    fun q i j hij => Real.exp_le_exp.2 ((hn_good q).2.2.2.1 i j hij)
  have hsep_lt : ∀ (i j : Fin m), i < j → ¬ SameHeight A₀ i j →
      ∀ N : ℕ, ∀ᶠ q in atTop, (Real.exp^[N]) (A'.scale q j) < A'.scale q i := by
    intro i j hij hns N
    refine eventually_atTop.2 ⟨N, fun q hq => ?_⟩
    have hstep_q : (Real.exp^[towerBoundSteps m i + q]) (A₀.scale (σ₀ q) j) <
        A₀.scale (σ₀ q) i := (hn_good q).2.2.2.2.2.2 i j hij hns
    have hchain : (Real.exp^[towerBoundSteps m i]) ((Real.exp^[q]) (A'.scale q j)) <
        (Real.exp^[towerBoundSteps m i]) (A'.scale q i) := by
      rw [← Function.iterate_add_apply]
      calc (Real.exp^[towerBoundSteps m i + q]) (A'.scale q j)
          ≤ (Real.exp^[towerBoundSteps m i + q]) (A₀.scale (σ₀ q) j) :=
            (Real.exp_monotone.iterate _) (hscale_le_A₀ q j)
        _ < A₀.scale (σ₀ q) i := hstep_q
        _ ≤ (Real.exp^[towerBoundSteps m i]) (A'.scale q i) := hA₀_le_tower q i
    have hq_lt : (Real.exp^[q]) (A'.scale q j) < A'.scale q i :=
      (exp_iter_strictMono (towerBoundSteps m i)).lt_iff_lt.1 hchain
    exact (exp_iter_mono hq (A'.scale q j)).trans_lt hq_lt
  have hSame_lt : ∀ (i j : Fin m), i < j → (SameHeight A' i j ↔ SameHeight A₀ i j) := by
    intro i j hij
    constructor
    · intro hS'
      by_contra hns
      obtain ⟨N, hN⟩ := hS'.1
      obtain ⟨q, hq1, hq2⟩ := (hN.and (hsep_lt i j hij hns N)).exists
      linarith
    · intro hS₀
      obtain ⟨N₀, hN₀⟩ := hS₀.1
      refine ⟨⟨N₀ + towerBoundSteps m j, ?_⟩,
        ⟨0, Eventually.of_forall fun q => hscale_ord q i j hij.le⟩⟩
      filter_upwards [hσ₀.tendsto_atTop.eventually hN₀] with q hq
      rw [Function.iterate_add_apply]
      calc A'.scale q i ≤ A₀.scale (σ₀ q) i := hscale_le_A₀ q i
        _ ≤ (Real.exp^[N₀]) (A₀.scale (σ₀ q) j) := hq
        _ ≤ (Real.exp^[N₀]) ((Real.exp^[towerBoundSteps m j]) (A'.scale q j)) :=
          (Real.exp_monotone.iterate N₀) (hA₀_le_tower q j)
  have hSame : ∀ x y : Fin m, SameHeight A' x y ↔ SameHeight A₀ x y := by
    intro x y
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact hSame_lt x y hlt
    · exact ⟨fun _ => Hilbert16.FlagPaths.sameHeight_refl A₀ x,
        fun _ => Hilbert16.FlagPaths.sameHeight_refl A' x⟩
    · exact ⟨fun h => Hilbert16.FlagPaths.sameHeight_symm A₀
          ((hSame_lt y x hgt).1 (Hilbert16.FlagPaths.sameHeight_symm A' h)),
        fun h => Hilbert16.FlagPaths.sameHeight_symm A'
          ((hSame_lt y x hgt).2 (Hilbert16.FlagPaths.sameHeight_symm A₀ h))⟩
  have hCap : ∀ i d child, CapOwner A' i d child ↔ CapOwner A₀ i d child := by
    intro i d child
    simp only [CapOwner, hSame]
  have hHeightSep : HeightSeparated A' := by
    intro i j hij
    rcases hA₀.1 i j hij with hs | _
    · exact Or.inl ((hSame i j).2 hs)
    · by_cases hs : SameHeight A₀ i j
      · exact Or.inl ((hSame i j).2 hs)
      · exact Or.inr (hsep_lt i j hij hs)
  have hA' : Saturated A' := by
    refine ⟨hHeightSep, ?_⟩
    intro i j hi hj hS'
    have hS₀ : SameHeight A₀ i j := (hSame i j).1 hS'
    have hij : i < j := (hA₀.2 i j hi hj hS₀).1
    refine ⟨hij, ?_⟩
    let S_dep : Finset (Fin m) :=
      Finset.univ.filter (fun e : Fin m => e < j ∧ e ∉ Set.range F.freeNode)
    have hi_mem : i ∈ S_dep := Finset.mem_filter.2 ⟨Finset.mem_univ i, hij, hi⟩
    let d : Fin m := S_dep.max' ⟨i, hi_mem⟩
    have hd_mem : d ∈ S_dep := Finset.max'_mem S_dep ⟨i, hi_mem⟩
    obtain ⟨_, hdj, hd_dep⟩ := Finset.mem_filter.1 hd_mem
    have hid : i ≤ d := Finset.le_max' S_dep i hi_mem
    have hlt_d : d.val + 1 < m := by
      have hjlt : d.val < j.val := hdj
      have := j.isLt
      omega
    have hsucc_free : Hilbert16.FlagPaths.succNode d hlt_d ∈ Set.range F.freeNode := by
      have hsj : Hilbert16.FlagPaths.succNode d hlt_d ≤ j :=
        Hilbert16.FlagPaths.succNode_le_of_lt hlt_d hdj
      rcases eq_or_lt_of_le hsj with heq | hslt
      · rw [heq]; exact hj
      · by_contra hs_dep
        have hmem : Hilbert16.FlagPaths.succNode d hlt_d ∈ S_dep :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hslt, hs_dep⟩
        have hle := Finset.le_max' S_dep _ hmem
        exact absurd (Hilbert16.FlagPaths.succNode_lt d hlt_d) (not_lt.2 hle)
    have hlc := Hilbert16.FlagPaths.leadingChild_leadingOf hd_dep
    set a_pos : ℝ := 3 / 4 * F.coefficient d (Hilbert16.FlagPaths.leadingOf d hd_dep)
    have ha_pos : 0 < a_pos := by dsimp [a_pos]; linarith [hlc.2.2.1]
    have hlim_zero : Tendsto (fun q : ℕ => (((m : ℝ) + 1) / a_pos) * (1 / ((q : ℝ) + 1)))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ((m : ℝ) + 1) / a_pos)).mul
        tendsto_one_div_add_atTop_nhds_zero_nat
    refine squeeze_zero ?_ ?_ hlim_zero
    · intro q
      rw [show A'.scale q j = Real.exp ((P_sel q).referenceLog j (a_sel q)) from rfl,
        show A'.scale q i = Real.exp ((P_sel q).referenceLog i (a_sel q)) from rfl,
        Real.log_exp, Real.log_exp]
      have hj0 := ((hn_good q).2.2.1 j (a_sel q) (hstart_lt_a q (n_seq q))).1
      have hi0 := ((hn_good q).2.2.1 i (a_sel q) (hstart_lt_a q (n_seq q))).1
      exact div_nonneg (le_trans (Real.exp_nonneg _) hj0) (le_trans (Real.exp_nonneg _) hi0)
    · intro q
      rw [show A'.scale q j = Real.exp ((P_sel q).referenceLog j (a_sel q)) from rfl,
        show A'.scale q i = Real.exp ((P_sel q).referenceLog i (a_sel q)) from rfl,
        Real.log_exp, Real.log_exp]
      set x := (P_sel q).referenceLog (Hilbert16.FlagPaths.leadingOf d hd_dep) (a_sel q)
      set Z := Real.exp x
      have hZ : 0 < Z := Real.exp_pos x
      have hx_ge : 2 * ((q : ℝ) + 1) ≤ x := by
        have h1' := ha_ge_2q q
        have h2' : a_sel q ≤ Real.exp (a_sel q) := by linarith [Real.add_one_le_exp (a_sel q)]
        have h3' := ((hn_good q).2.2.1 (Hilbert16.FlagPaths.leadingOf d hd_dep)
          (a_sel q) (hstart_lt_a q (n_seq q))).1
        dsimp [x]
        linarith
      have hx_pos : 0 < x := by
        have : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
        linarith
      have hx_le_Z : x ≤ (1 / ((q : ℝ) + 1)) * Z := by
        have hq_exp := Real.quadratic_le_exp_of_nonneg hx_pos.le
        have hprod : ((q : ℝ) + 1) * x ≤ Z := by
          dsimp [Z]
          nlinarith
        have hq1 : 0 < (q : ℝ) + 1 := by positivity
        rw [one_div_mul_eq_div, le_div_iff₀ hq1, mul_comm]
        exact hprod
      obtain ⟨hlead_d, hcap_d⟩ := (hn_good q).2.2.2.2.2.1 d hd_dep hlt_d hsucc_free
      have hden_ge : a_pos * Z ≤ (P_sel q).referenceLog i (a_sel q) :=
        hlead_d.trans ((hn_good q).2.2.2.1 i d hid)
      have hnum_le : (P_sel q).referenceLog j (a_sel q) ≤
          (((m : ℝ) + 1) * (1 / ((q : ℝ) + 1))) * Z := by
        by_cases hjl : j ≤ Hilbert16.FlagPaths.leadingOf d hd_dep
        · have hc := hcap_d j hdj hjl
          have hτ := (hn_good q).2.1
          have htm : ((m : ℝ) * Hilbert16.FlagPaths.tuningMass (X_fam q) (n_seq q)) * Z ≤
              ((m : ℝ) * (1 / ((q : ℝ) + 1))) * Z :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hτ (Nat.cast_nonneg m)) hZ.le
          calc (P_sel q).referenceLog j (a_sel q)
              ≤ x + ((m : ℝ) * Hilbert16.FlagPaths.tuningMass (X_fam q) (n_seq q)) * Z := hc
            _ ≤ (1 / ((q : ℝ) + 1)) * Z + ((m : ℝ) * (1 / ((q : ℝ) + 1))) * Z :=
                add_le_add hx_le_Z htm
            _ = (((m : ℝ) + 1) * (1 / ((q : ℝ) + 1))) * Z := by ring
        · have hlj : Hilbert16.FlagPaths.leadingOf d hd_dep ≤ j := le_of_not_ge hjl
          have hj_le_x : (P_sel q).referenceLog j (a_sel q) ≤ x :=
            (hn_good q).2.2.2.1 _ j hlj
          have h1m : (1 / ((q : ℝ) + 1)) * Z ≤ (((m : ℝ) + 1) * (1 / ((q : ℝ) + 1))) * Z := by
            have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            have hq1 : 0 ≤ (1 / ((q : ℝ) + 1)) * Z := by positivity
            nlinarith
          exact (hj_le_x.trans hx_le_Z).trans h1m
      have hden_pos : 0 < a_pos * Z := mul_pos ha_pos hZ
      have hnum_nonneg : 0 ≤ (((m : ℝ) + 1) * (1 / ((q : ℝ) + 1))) * Z := by positivity
      calc (P_sel q).referenceLog j (a_sel q) / (P_sel q).referenceLog i (a_sel q)
          ≤ ((((m : ℝ) + 1) * (1 / ((q : ℝ) + 1))) * Z) / (P_sel q).referenceLog i (a_sel q) :=
            div_le_div_of_nonneg_right hnum_le (lt_of_lt_of_le hden_pos hden_ge).le
        _ ≤ ((((m : ℝ) + 1) * (1 / ((q : ℝ) + 1))) * Z) / (a_pos * Z) :=
            div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_ge
        _ = (((m : ℝ) + 1) / a_pos) * (1 / ((q : ℝ) + 1)) := by
            rw [mul_div_mul_right _ _ hZ.ne']
            ring
  set s_last : Fin m := ⟨m - 1, by omega⟩
  have hs_last : s_last.val + 1 = m := by dsimp [s_last]; omega
  let path_re : ℕ → FreePath F :=
    fun q => reanchorPath (P_sel q) (a_sel q) (hp_start_a q (n_seq q))
  have hglob_re : ∀ q l, GlobalFreeNodeRule A' q (path_re q) B
      ((X_fam q).tuning (n_seq q)) l := by
    intro q l
    refine globalFreeNodeRule_reanchor (hp_start_a q (n_seq q)) ?_ (fun _ => rfl) hCap l
      (hX_glob q (n_seq q) l)
    dsimp [a_sel, a_fn, P_sel, B_q]
    ring
  let X₀ : ExplicitFlagPaths A' B :=
    { subsequence := id
      strictMono := strictMono_id
      smallest := s_last
      smallest_last := hs_last
      path := path_re
      backstep := fun q => hp_start_back q (n_seq q)
      anchor_parameter := by
        intro q
        have hsn : (P_sel q).smallestNode = s_last :=
          Fin.ext (by have := (P_sel q).smallest_last; dsimp [s_last]; omega)
        change a_sel q = Real.log (Real.log (Real.exp ((P_sel q).referenceLog s_last (a_sel q))))
        rw [← hsn, (P_sel q).smallest_log (a_sel q) (hp_start_a q (n_seq q)),
          Real.log_exp, Real.log_exp]
      anchors_diverge := tendsto_atTop_mono ha_ge_q tendsto_natCast_atTop_atTop
      through_anchor := fun q i => (Real.log_exp _).symm
      background_constant := fun q u => (X_fam q).background_constant (n_seq q) u
      dependent_uncapped := by
        intro q i hi
        change ((P_sel q).uncappedAnchor i).map _ = none
        rw [(X_fam q).dependent_uncapped (n_seq q) i hi]
        rfl
      tuning := fun q => (X_fam q).tuning (n_seq q)
      tuning_zero := by
        intro l
        refine tendsto_zero_iff_norm_tendsto_zero.2
          (squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_)
            tendsto_one_div_add_atTop_nhds_zero_nat)
        rw [Real.norm_eq_abs]
        have h1 : |(X_fam q).tuning (n_seq q) l| ≤
            Hilbert16.FlagPaths.tuningMass (X_fam q) (n_seq q) :=
          Finset.single_le_sum (f := fun l' => |(X_fam q).tuning (n_seq q) l'|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
        exact h1.trans (hn_good q).2.1
      rules := fun q l => freeNodeRule_of_global (hglob_re q l) }
  refine ⟨σ₀, A', hA', X₀, hσ₀, rfl, hglob_re, fun q => hX_dom q (n_seq q), ?_⟩
  intro q l
  have htau : (X₀.path q).anchor + (q : ℝ) = (P_sel q).anchor := by
    change a_sel q + (q : ℝ) = (P_sel q).anchor
    dsimp [a_sel, a_fn, P_sel]
    ring
  change (P_sel q).freeLog (((X₀.path q).anchor + (q : ℝ) : ℝ) : ℂ) l = _
  rw [htau, freePath_freeLog_ofReal (P_sel q) (P_sel q).anchor (P_sel q).anchor_after_start l,
    (X_fam q).through_anchor (n_seq q) (F.freeNode l)]

end AimedPaths

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

section

open Set Filter Hilbert16.Blueprint


/-- The lift of the raw labels of a given depth on a chart path: the band lift
of the path, and the path's own determination for terminal labels. -/
private def chartDepthLift (P : FreePath F) (d : Fin (m + 1)) : FlagLift F :=
  if h : d.val < m then flagBandLift P ⟨d.val, h⟩ else some P

private theorem chartDepthLift_castSucc (P : FreePath F) (j : Fin m) :
    chartDepthLift P j.castSucc = flagBandLift P j := by
  unfold chartDepthLift
  rw [dif_pos (by simp)]
  rfl

private theorem chartDepthLift_last (P : FreePath F) : chartDepthLift P (Fin.last m) = some P := by
  unfold chartDepthLift
  rw [dif_neg (by simp)]

/-- The domain of a raw label of a request on a test: the room of its band when
the label is requested or used, and the rooms of the uses of a terminal label. -/
private def chartRawDomain {R : PacketRequest m n k b} (t : PacketTest F n b R) (sign : Bool)
    (α : PacketLabel m) : Set ℂ :=
  (⋃ (j : Fin m) (_ : j.castSucc = α.1 ∧ ((sign, α) ∈ R.labels ∨
      ∃ u ∈ R.domainUses, u.sign = sign ∧ u.label = α)), (t.geometry.room sign j).domain) ∪
    ⋃ u ∈ {u | u ∈ R.domainUses ∧ u.sign = sign ∧ u.label = α ∧ α.1 = Fin.last m},
      (t.geometry.room sign u.owner).domain

private theorem isOpen_chartRawDomain {R : PacketRequest m n k b} (t : PacketTest F n b R)
    (sign : Bool) (α : PacketLabel m) : IsOpen (chartRawDomain t sign α) :=
  (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_bandRoom_domain _).union
    (isOpen_biUnion fun _ _ => isOpen_bandRoom_domain _)

private theorem chartRawDomain_subset {R : PacketRequest m n k b} (t : PacketTest F n b R)
    (sign : Bool) (α : PacketLabel m) :
    chartRawDomain t sign α ⊆ t.ordinary.domain ∩ t.path.domain := by
  intro z hz
  rcases hz with hz | hz
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hz
    obtain ⟨_, hz⟩ := mem_iUnion.1 hj
    exact ⟨(t.room_ordinary_range hz).1, t.geometry.path_domain sign j hz⟩
  · obtain ⟨u, hu⟩ := mem_iUnion.1 hz
    obtain ⟨_, hz⟩ := mem_iUnion.1 hu
    exact ⟨(t.room_ordinary_range hz).1, t.geometry.path_domain sign u.owner hz⟩

/-- The input of a test is continuous where its ordinary test and path are defined. -/
private theorem input_continuousOn {R : PacketRequest m n k b} (T : PacketTest F n b R) :
    ContinuousOn T.input (T.ordinary.domain ∩ T.path.domain) := by
  have ho := T.ordinary.holomorphic.continuousOn.mono (inter_subset_left :
    T.ordinary.domain ∩ T.path.domain ⊆ T.ordinary.domain)
  have hf := T.path.freeLog_analytic.continuousOn.mono (inter_subset_right :
    T.ordinary.domain ∩ T.path.domain ⊆ T.path.domain)
  apply continuousOn_pi.mpr
  intro j
  refine Fin.addCases ?_ ?_ j
  · intro i
    simpa only [PacketTest.input, Fin.append_left, Function.comp_def] using
      (continuous_apply i).comp_continuousOn ho
  · intro i
    simpa only [PacketTest.input, Fin.append_right, Function.comp_def] using
      Complex.continuous_exp.comp_continuousOn ((continuous_apply i).comp_continuousOn hf)

/-- The points of an open set whose image has a representative with a prescribed lift form an
open set. -/
private theorem representativeAt_isOpen_setOf {Tag : Type} {N : ℕ} (g : LiftedFunction Tag N)
    (lift : Tag) {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ComplexSpace N} (hf : ContinuousOn f U) :
    IsOpen {z | z ∈ U ∧ Nonempty (RepresentativeAt g lift (f z))} := by
  have hV : IsOpen (⋃ r ∈ {r | g.tag r = lift}, g.domain r) :=
    isOpen_biUnion fun r _ => g.domain_open r
  convert hf.isOpen_inter_preimage hU hV using 1
  ext z
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hz, ⟨r⟩⟩
    exact ⟨hz, r.representative, r.same_lift, r.contains⟩
  · rintro ⟨hz, r, hr, hx⟩
    exact ⟨hz, ⟨⟨r, hx, hr⟩⟩⟩

/-- A chart evaluation of a covered chart test.
Source: `04-calculus.tex:90–173`; `03-separation.tex:106–147`. -/
private theorem exists_chartEvaluation (X : ChartDispersal A word array E) {W : PacketRequest m n k b}
    (hchart : W.ordinary.larger ⊆ E.domain) (t : PacketTest F n b W)
    {U : Set ℂ} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ t.ordinary.value U)
    (hsmall : ∀ z ∈ t.path.domain, t.path.freeLog z (pathSmallestFree t.path) = Complex.exp z)
    (hdet : ∀ sign j, t.geometry.determination sign j =
      chartDetermination E t.path t.ordinary.value U hU hf)
    (hlog : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z)
    (H : RateThreshold m) (hcov : ChartCovered X.toFlagRawJet t H)
    (hready : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → H.Ready t.path z.re) :
    ∃ Ev : PacketEvaluation X.core t, Ev.lift = (fun _ j => flagBandLift t.path j) ∧
      ChartBackgroundEvaluation X.toFlagRawJet X.nodes_pos Ev := by
  classical
  set P := t.path with hP
  have hinput : ∀ z, t.input z = chartInput P t.ordinary.value z := fun _ => rfl
  have hord : ∀ z, complexOrdinaryPart (t.input z) = t.ordinary.value z := fun z =>
    complexOrdinaryPart_chartInput P t.ordinary.value z
  have hroomPre : ∀ sign j, (t.geometry.room sign j).domain ⊆ chartPreimage t E.domain :=
    fun sign j z hz => ⟨(t.room_ordinary_range hz).1,
      hchart (t.room_ordinary_range hz).2⟩
  have hroomDom : ∀ sign j z, z ∈ (t.geometry.room sign j).domain →
      z ∈ chartDomain E P t.ordinary.value U := by
    intro sign j z hz
    have h := t.geometry.domain_inside sign j hz
    rw [hdet] at h
    exact h
  -- raw labels: the covered part of each requested room
  let rawDom : Bool → PacketLabel m → Set ℂ := fun sign α =>
    {z | z ∈ chartRawDomain t sign α ∧
      Nonempty (RepresentativeAt (X.core.raw sign α) (chartDepthLift P α.1) (t.input z))}
  have rawDom_open : ∀ sign α, IsOpen (rawDom sign α) := fun sign α =>
    representativeAt_isOpen_setOf (X.core.raw sign α) (chartDepthLift P α.1)
      (isOpen_chartRawDomain t sign α)
      ((input_continuousOn t).mono (chartRawDomain_subset t sign α))
  have rawCover : ∀ sign α z, z ∈ rawDom sign α →
      Nonempty (RepresentativeAt (X.core.raw sign α) (chartDepthLift P α.1) (t.input z)) :=
    fun _ _ _ hz => hz.2
  let raw := fun sign α => evaluationOfPointCoverage_aimed (X.core.raw sign α) (rawDom sign α)
    (rawDom_open sign α) t.input
    ((input_continuousOn t).mono fun _ hz => chartRawDomain_subset t sign α hz.1)
    (chartDepthLift P α.1) (rawCover sign α)
  -- global chart formulas
  let background := fun sign j l => evaluationOfLocalCoverage_aimed
    (X.core.background sign j l) (t.geometry.room sign j).domain t.input (flagBandLift P j)
    (fun z _ => ⟨univ, flagBandLift P j, isOpen_univ, mem_univ _, rfl, fun w hw => by
      change complexOrdinaryPart (t.input w) ∈ E.domain
      rw [hord]; exact (hroomPre sign j hw.2).2⟩)
  let logarithm := fun sign j l => evaluationOfLocalCoverage_aimed
    (X.core.logarithm sign j l) (t.geometry.room sign j).domain t.input (flagBandLift P j)
    (fun z _ => ⟨univ, flagBandLift P j, isOpen_univ, mem_univ _, rfl, fun w hw =>
      (flagLogarithms_chartInput E P t.ordinary.value hU hf hsmall (hroomDom sign j w hw.2)
        (hlog sign j w hw.2)).1⟩)
  let backgroundRaw := fun l sign α => evaluationOfLocalCoverage_aimed
    ((X.core.backgroundAtlas l).raw sign α) (chartPreimage t E.domain) t.input
    (chartDepthLift P α.1)
    (fun z _ => ⟨univ, chartDepthLift P α.1, isOpen_univ, mem_univ _, rfl, fun w hw => by
      change complexOrdinaryPart (t.input w) ∈ E.domain
      rw [hord]; exact hw.2.2⟩)
  let cutoff := fun c => evaluationOfLocalCoverage_aimed (X.core.cutoff c)
    (∅ : Set ℂ) t.input (none : FlagLift F) (fun z hz => hz.elim)
  refine ⟨{
    domain := rawDom
    domain_open := rawDom_open
    raw := raw
    coverageThreshold := H
    coverage_ready := (Filter.eventually_gt_atTop (t.geometry.room true ⟨0, X.nodes_pos⟩).start).mono
      fun u hu => by
        simpa using hready true ⟨0, X.nodes_pos⟩ (u : ℂ)
          (t.geometry.root_ray ⟨0, X.nodes_pos⟩ rfl true u hu)
    requested_band := ?_
    lift := fun _ j => flagBandLift P j
    root_lifts := rfl
    raw_lift := fun sign j α => chartDepthLift_castSucc P j
    background := background
    logarithm := logarithm
    background_lift := fun _ _ _ => rfl
    logarithm_lift := fun _ _ _ => rfl
    background_identity := ?_
    logarithm_identity := ?_
    backgroundRawDomain := fun _ _ _ => chartPreimage t E.domain
    backgroundRawDomain_open := fun _ _ _ =>
      t.ordinary.holomorphic.continuousOn.isOpen_inter_preimage t.ordinary.domain_open E.domain_open
    backgroundRaw := backgroundRaw
    backgroundRaw_lift := fun l sign j α => chartDepthLift_castSucc P j
    terminalLift := fun _ => chartDepthLift P (Fin.last m)
    raw_terminal_lift := fun _ _ => rfl
    backgroundRaw_terminal_lift := fun _ _ _ => rfl
    background_zero_prefix := fun l sign j => hroomPre sign j
    background_zero_value := ?_
    requested_domains := ?_
    cutoffDomain := fun _ => ∅
    cutoff := cutoff }, rfl, ⟨hroomPre, ?_⟩⟩
  · intro sign j α hα z hz
    obtain ⟨r, hr, hdom⟩ := hcov sign ⟨j.castSucc, α⟩ z hz.2 (Or.inl ⟨j, α, rfl, hα, hz.1⟩)
    exact ⟨Or.inl (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨⟨rfl, Or.inl hα⟩,
      t.ownerRegion_subset_domain sign j .band hz.1⟩⟩), ⟨⟨r, hdom, hr⟩⟩⟩
  · intro sign j l z hz
    have r : RepresentativeAt (X.core.background sign j l) (background sign j l).lift (t.input z) :=
      ⟨flagBandLift P j, by
        change complexOrdinaryPart (t.input z) ∈ E.domain
        rw [hord]; exact (hroomPre sign j hz).2, rfl⟩
    rw [evaluation_jet_at_representative_aimed _ hz r [], hdet]
    change (if (0 : Space j.castSucc.val) = 0 then
      E.background (complexOrdinaryPart (t.input z)) l else 0) = E.background (t.ordinary.value z) l
    rw [if_pos rfl, hord]
  · intro sign j l z hz
    have hl := flagLogarithms_chartInput E P t.ordinary.value hU hf hsmall (hroomDom sign j z hz)
      (hlog sign j z hz)
    let r : RepresentativeAt (X.core.logarithm sign j l) (logarithm sign j l).lift (t.input z) :=
      ⟨flagBandLift P j, hl.1, rfl⟩
    rw [evaluation_jet_at_representative_aimed _ hz r [], hdet]
    exact hl.2 l
  · intro l sign j word' z hz
    exact sameSourceJet_aimed (X.core.background_raw_identity sign j l).symm
      (backgroundRaw l sign ⟨j.castSucc, 0⟩) (background sign j l)
      (chartDepthLift_castSucc P j) (hroomPre sign j hz) hz word'
  · intro u hu
    have hreg : ∀ z, z ∈ t.ownerRegion u.sign u.owner u.region →
        z ∈ (t.geometry.room u.sign u.owner).domain :=
      fun z hz => t.ownerRegion_subset_domain u.sign u.owner u.region hz
    cases hn : u.backgroundNode with
    | none =>
      simp only
      intro hcase z hz
      have hrep : Nonempty (RepresentativeAt (X.core.raw u.sign u.label)
          (chartDepthLift P u.label.1) (t.input z)) := by
        obtain ⟨r, hr, hdom⟩ := hcov u.sign u.label z hz.2
          (Or.inr ⟨u, hu, hn, rfl, rfl, hcase, hz.1⟩)
        exact ⟨⟨r, hdom, hr⟩⟩
      refine ⟨?_, hrep⟩
      rcases hcase with hown | ⟨hnext, hfr⟩ | hlast
      · have hj : u.owner.castSucc = u.label.1 := Fin.ext (by simpa using hown)
        exact Or.inl (mem_iUnion.2 ⟨u.owner, mem_iUnion.2
          ⟨⟨hj, Or.inr ⟨u, hu, rfl, rfl⟩⟩, hreg z hz.1⟩⟩)
      · by_cases hlt : u.owner.val + 1 < m
        · have hj : (⟨u.owner.val + 1, hlt⟩ : Fin m).castSucc = u.label.1 :=
            Fin.ext (by simpa using hnext)
          have hzf : z ∈ (t.geometry.room u.sign u.owner).fringe := by
            have h := hz.1
            rw [hfr] at h
            exact h
          exact Or.inl (mem_iUnion.2 ⟨⟨u.owner.val + 1, hlt⟩, mem_iUnion.2
            ⟨⟨hj, Or.inr ⟨u, hu, rfl, rfl⟩⟩, t.geometry.fringe_overlap u.sign u.owner hlt hzf⟩⟩)
        · have hl : u.label.1 = Fin.last m := Fin.ext (by simp; omega)
          exact Or.inr (mem_iUnion.2 ⟨u, mem_iUnion.2 ⟨⟨hu, rfl, rfl, hl⟩, hreg z hz.1⟩⟩)
      · have hl : u.label.1 = Fin.last m := Fin.ext (by simpa using hlast)
        exact Or.inr (mem_iUnion.2 ⟨u, mem_iUnion.2 ⟨⟨hu, rfl, rfl, hl⟩, hreg z hz.1⟩⟩)
    | some l =>
      simp only
      intro _ z hz
      exact hroomPre u.sign u.owner (hreg z hz.1)
  · intro l sign α word' z hz
    have r : RepresentativeAt ((X.core.backgroundAtlas l).raw sign α)
        (backgroundRaw l sign α).lift (t.input z) :=
      ⟨chartDepthLift P α.1, by
        change complexOrdinaryPart (t.input z) ∈ E.domain
        rw [hord]; exact hz.2, rfl⟩
    exact evaluation_jet_at_representative_aimed _ hz r word'

end


section ProbeSmoothExtension

private def probeGlueTerm (k : ℕ) (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else x⁻¹ ^ k * Real.exp (-x⁻¹)

private lemma probeGlueTerm_of_nonpos (k : ℕ) {x : ℝ} (hx : x ≤ 0) :
    probeGlueTerm k x = 0 := by
  simp [probeGlueTerm, hx]

private lemma probeGlueTerm_of_pos (k : ℕ) {x : ℝ} (hx : 0 < x) :
    probeGlueTerm k x = x⁻¹ ^ k * Real.exp (-x⁻¹) := by
  simp [probeGlueTerm, not_le.2 hx]

private lemma probeGlueTerm_nonneg (k : ℕ) (x : ℝ) :
    0 ≤ probeGlueTerm k x := by
  by_cases hx : x ≤ 0
  · simp [probeGlueTerm, hx]
  · have hx' : 0 < x := not_le.1 hx
    rw [probeGlueTerm_of_pos k hx']
    positivity

private lemma probeGlueTerm_le_linear (k : ℕ) (x : ℝ) :
    |probeGlueTerm k x| ≤ ((k + 1).factorial : ℝ) * |x| := by
  by_cases hx : x ≤ 0
  · rw [probeGlueTerm_of_nonpos k hx, abs_zero]
    positivity
  · have hx' : 0 < x := not_le.1 hx
    rw [abs_of_nonneg (probeGlueTerm_nonneg k x), abs_of_pos hx',
      probeGlueTerm_of_pos k hx']
    have hpow := Real.pow_div_factorial_le_exp x⁻¹ (inv_nonneg.2 hx'.le) (k + 1)
    have hfac : (0 : ℝ) < ((k + 1).factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
    have h1 : x⁻¹ ^ (k + 1) ≤ ((k + 1).factorial : ℝ) * Real.exp x⁻¹ := by
      rwa [div_le_iff₀ hfac, mul_comm] at hpow
    have h2 : x⁻¹ ^ k * Real.exp (-x⁻¹) =
        (x⁻¹ ^ (k + 1) * Real.exp (-x⁻¹)) * x := by
      calc x⁻¹ ^ k * Real.exp (-x⁻¹)
          = x⁻¹ ^ k * (x⁻¹ * x) * Real.exp (-x⁻¹) := by rw [inv_mul_cancel₀ hx'.ne', mul_one]
        _ = (x⁻¹ ^ (k + 1) * Real.exp (-x⁻¹)) * x := by rw [pow_succ]; ring
    rw [h2]
    have h3 : x⁻¹ ^ (k + 1) * Real.exp (-x⁻¹) ≤ ((k + 1).factorial : ℝ) := by
      calc x⁻¹ ^ (k + 1) * Real.exp (-x⁻¹)
          ≤ (((k + 1).factorial : ℝ) * Real.exp x⁻¹) * Real.exp (-x⁻¹) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
        _ = ((k + 1).factorial : ℝ) * (Real.exp x⁻¹ * Real.exp (-x⁻¹)) := by ring
        _ = ((k + 1).factorial : ℝ) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    exact mul_le_mul_of_nonneg_right h3 hx'.le

private lemma tendsto_probeGlueTerm_zero (k : ℕ) :
    Tendsto (probeGlueTerm k) (𝓝 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hupper : Tendsto (fun x : ℝ => ((k + 1).factorial : ℝ) * |x|) (𝓝 0) (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => ((k + 1).factorial : ℝ) * |x|) (𝓝 0)
        (𝓝 (((k + 1).factorial : ℝ) * |0|)) :=
      tendsto_const_nhds.mul (continuous_abs.tendsto 0)
    simpa using h
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) hupper
  rw [Real.norm_eq_abs]
  exact probeGlueTerm_le_linear k x

private lemma hasDerivAt_probeGlueTerm (k : ℕ) (x : ℝ) :
    HasDerivAt (probeGlueTerm k)
      (probeGlueTerm (k + 2) x - (k : ℝ) * probeGlueTerm (k + 1) x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [probeGlueTerm_of_nonpos (k + 2) hx.le, probeGlueTerm_of_nonpos (k + 1) hx.le,
      mul_zero, sub_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact probeGlueTerm_of_nonpos k hy.le
  · rw [probeGlueTerm_of_nonpos (k + 2) le_rfl, probeGlueTerm_of_nonpos (k + 1) le_rfl,
      mul_zero, sub_zero, hasDerivAt_iff_tendsto_slope]
    refine ((tendsto_probeGlueTerm_zero (k + 1)).mono_left inf_le_left).congr fun y => ?_
    simp only [probeGlueTerm_of_nonpos k le_rfl, slope_def_field, sub_zero]
    by_cases hy : y ≤ 0
    · simp [probeGlueTerm, hy]
    · have hy' : 0 < y := not_le.1 hy
      rw [probeGlueTerm_of_pos (k + 1) hy', probeGlueTerm_of_pos k hy', pow_succ,
        div_eq_mul_inv]
      ring
  · have hinv : HasDerivAt Inv.inv (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx.ne'
    have hpow : HasDerivAt (fun y : ℝ => y⁻¹ ^ k)
        ((k : ℝ) * x⁻¹ ^ (k - 1) * (-(x ^ 2)⁻¹)) x := hinv.pow k
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (-y⁻¹))
        (Real.exp (-x⁻¹) * -(-(x ^ 2)⁻¹)) x := (hinv.neg).exp
    have hmul := hpow.mul hexp
    refine (hmul.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds hx] with y hy
      exact probeGlueTerm_of_pos k hy
    · rw [probeGlueTerm_of_pos (k + 2) hx, probeGlueTerm_of_pos (k + 1) hx, ← inv_pow]
      cases k with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, sub_zero, pow_zero, one_mul, zero_add]
        ring
      | succ d =>
        simp only [Nat.add_sub_cancel]
        push_cast
        ring

private lemma differentiable_probeGlueTerm (k : ℕ) :
    Differentiable ℝ (probeGlueTerm k) :=
  fun x => (hasDerivAt_probeGlueTerm k x).differentiableAt

private lemma contDiff_probeGlueTerm_nat (r : ℕ) :
    ∀ k : ℕ, ContDiff ℝ r (probeGlueTerm k) := by
  induction r with
  | zero =>
    intro k
    exact contDiff_zero.2 (differentiable_probeGlueTerm k).continuous
  | succ r ih =>
    intro k
    rw [show ((r + 1 : ℕ) : WithTop ℕ∞) = (r : WithTop ℕ∞) + 1 from rfl]
    refine contDiff_succ_iff_deriv.2 ⟨differentiable_probeGlueTerm k, by simp, ?_⟩
    have hderiv : deriv (probeGlueTerm k) =
        fun x => probeGlueTerm (k + 2) x - (k : ℝ) * probeGlueTerm (k + 1) x :=
      funext fun x => (hasDerivAt_probeGlueTerm k x).deriv
    rw [hderiv]
    exact (ih (k + 2)).sub (contDiff_const.mul (ih (k + 1)))

private lemma contDiff_probeGlueTerm (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (probeGlueTerm k) :=
  contDiff_infty.2 fun r => contDiff_probeGlueTerm_nat r k

private def probeSmoothTransition (x : ℝ) : ℝ :=
  probeGlueTerm 0 x / (probeGlueTerm 0 x + probeGlueTerm 0 (1 - x))

private lemma probeSmoothTransition_pos_denom (x : ℝ) :
    0 < probeGlueTerm 0 x + probeGlueTerm 0 (1 - x) := by
  by_cases hx : 0 < x
  · have hpos : 0 < probeGlueTerm 0 x := by
      rw [probeGlueTerm_of_pos 0 hx]; positivity
    exact add_pos_of_pos_of_nonneg hpos (probeGlueTerm_nonneg 0 (1 - x))
  · have hx1 : 0 < 1 - x := by linarith
    have hpos : 0 < probeGlueTerm 0 (1 - x) := by
      rw [probeGlueTerm_of_pos 0 hx1]; positivity
    exact add_pos_of_nonneg_of_pos (probeGlueTerm_nonneg 0 x) hpos

private lemma probeSmoothTransition_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    probeSmoothTransition x = 0 := by
  simp [probeSmoothTransition, probeGlueTerm_of_nonpos 0 hx]

private lemma probeSmoothTransition_one_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    probeSmoothTransition x = 1 := by
  unfold probeSmoothTransition
  rw [probeGlueTerm_of_nonpos 0 (by linarith : 1 - x ≤ 0), add_zero]
  have hx0 : 0 < x := by linarith
  have hpos : 0 < probeGlueTerm 0 x := by
    rw [probeGlueTerm_of_pos 0 hx0]; positivity
  exact div_self hpos.ne'

private lemma contDiff_probeSmoothTransition :
    ContDiff ℝ (⊤ : ℕ∞) probeSmoothTransition :=
  (contDiff_probeGlueTerm 0).div
    ((contDiff_probeGlueTerm 0).add
      ((contDiff_probeGlueTerm 0).comp (contDiff_const.sub contDiff_id)))
    fun x => (probeSmoothTransition_pos_denom x).ne'

private theorem exists_contDiff_eq_of_Ioi_probe {g : ℝ → ℝ} {c s : ℝ} (hcs : c < s)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Ioi c)) :
    ∃ G : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧ ∀ u, s < u → G u = g u := by
  set c' : ℝ := (c + s) / 2
  have hcc' : c < c' := by dsimp [c']; linarith
  have hc's : c' < s := by dsimp [c']; linarith
  have hpos : 0 < s - c' := sub_pos.2 hc's
  let ψ : ℝ → ℝ := fun u => probeSmoothTransition ((u - c') / (s - c'))
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    contDiff_probeSmoothTransition.comp ((contDiff_id.sub contDiff_const).div_const _)
  let G : ℝ → ℝ := fun u => if c < u then ψ u * g u else 0
  refine ⟨G, contDiff_iff_contDiffAt.2 fun u => ?_, fun u hu => ?_⟩
  · by_cases hcu : c < u
    · refine (hψ.contDiffAt.mul (hg.contDiffAt (Ioi_mem_nhds hcu))).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hcu] with v hv
      exact ite_eq_left_iff.2 fun h => (h hv).elim
    · have huc' : u < c' := lt_of_le_of_lt (not_lt.1 hcu) hcc'
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds huc'] with v hv
      have hv' : v < c' := hv
      by_cases hcv : c < v
      · simp only [G, hcv, ↓reduceIte]
        have hle : (v - c') / (s - c') ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
        rw [show ψ v = 0 from probeSmoothTransition_zero_of_nonpos hle, zero_mul]
      · simp [G, hcv]
  · have hcu : c < u := lt_trans hcs hu
    simp only [G, hcu, ↓reduceIte]
    have hge : 1 ≤ (u - c') / (s - c') :=
      (one_le_div hpos).2 (by linarith)
    rw [show ψ u = 1 from probeSmoothTransition_one_of_one_le hge, one_mul]

private theorem exists_chartPath_of_Ioi_probe (E : FlagChartExtension C) (P₀ : FreePath F)
    (f : ℂ → ComplexSpace n) {c s : ℝ} (hcs : c < s) (hs : P₀.start ≤ s) (hsa : s < P₀.anchor)
    (hf : ∀ u : ℝ, c < u → f u ∈ E.domain ∧ AnalyticAt ℂ f u)
    (hreal : ∀ u : ℝ, s < u → ∀ l, (E.background (f u) l).im = 0) :
    ∃ P : FreePath F, P.domain = P₀.domain ∧ P.start = s ∧ P.anchor = P₀.anchor ∧
      P.freeLog = P₀.freeLog ∧ P.uncappedAnchor = P₀.uncappedAnchor ∧
      P.smallestNode = P₀.smallestNode ∧
      ∀ u, s < u → ∀ l, (P.referenceBackground u l : ℂ) = E.background (f u) l := by
  classical
  have hbg_ext : ∀ l : Fin m, ∃ G : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧
      ∀ u, s < u → G u = (E.background (f u) l).re := fun l =>
    exists_contDiff_eq_of_Ioi_probe hcs ((chartBackground_re_contDiffOn E hf l).of_le le_top)
  choose G hG_smooth hG_eq using hbg_ext
  set bg : ℝ → Space m := fun u l => G l u with hbg
  have hbg_smooth : ContDiff ℝ (⊤ : ℕ∞) bg := contDiff_pi.2 fun l => hG_smooth l
  set freeRef : ℝ → Fin k → ℝ := fun u l => P₀.referenceLog (F.freeNode l) u with hfreeRef
  set L : Fin m → ℝ → ℝ := fun i u =>
    (flagLogVector F (fun l => (bg u l : ℂ)) (fun l => (freeRef u l : ℂ)) i).re with hL
  have hL_smooth : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (L i) := by
    intro i
    have hB : ContDiff ℝ (⊤ : ℕ∞) (fun u => fun l => (bg u l : ℂ)) :=
      contDiff_pi.2 fun l => Complex.ofRealCLM.contDiff.comp (hG_smooth l)
    have hlam : ContDiff ℝ (⊤ : ℕ∞) (fun u => fun l => (freeRef u l : ℂ)) :=
      contDiff_pi.2 fun l => Complex.ofRealCLM.contDiff.comp (P₀.referenceLog_smooth _)
    exact Complex.reCLM.contDiff.comp (flagLogVector_contDiff F hB hlam i)
  have hL_free : ∀ (l : Fin k) u, L (F.freeNode l) u = P₀.referenceLog (F.freeNode l) u := by
    intro l u
    simp only [hL, flagLogVector_free, Complex.ofReal_re, hfreeRef]
  have hL_real : ∀ i u, ((L i u : ℝ) : ℂ) =
      flagLogVector F (fun l => (bg u l : ℂ)) (fun l => (freeRef u l : ℂ)) i := by
    intro i u
    apply Complex.ext
    · simp [hL]
    · simp only [Complex.ofReal_im]
      exact (flagLogVector_im_eq_zero F (bg u) (freeRef u) i).symm
  have hdep : ∀ i u, i ∉ Set.range F.freeNode →
      L i u = ∑ j, F.coefficient i j * Real.exp (L j u) + bg u i := by
    intro i u hi
    have h := flagLogVector_dependent F (fun l => (bg u l : ℂ)) (fun l => (freeRef u l : ℂ)) hi
    rw [← hL_real i u] at h
    simp_rw [← hL_real _ u] at h
    have h' := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.add_re, Complex.re_sum] at h'
    rw [h']
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  obtain ⟨l₀, hl₀⟩ := P₀.smallest_free
  refine ⟨{
    domain := P₀.domain
    domain_open := P₀.domain_open
    start := s
    ray := fun u hu => P₀.ray u (lt_of_le_of_lt hs hu)
    anchor := P₀.anchor
    anchor_after_start := hsa
    freeLog := P₀.freeLog
    freeLog_analytic := P₀.freeLog_analytic
    freeLog_real := fun u hu => P₀.freeLog_real u (lt_of_le_of_lt hs hu)
    referenceBackground := bg
    referenceBackground_smooth := hbg_smooth
    referenceLog := L
    referenceLog_smooth := hL_smooth
    free_agreement := fun i u hu => by
      rw [hL_free]; exact P₀.free_agreement i u (lt_of_le_of_lt hs hu)
    dependent_agreement := fun i u _ hi => hdep i u hi
    smallestNode := P₀.smallestNode
    smallest_last := P₀.smallest_last
    smallest_free := P₀.smallest_free
    smallest_log := fun u hu => by
      rw [← hl₀, hL_free, hl₀]; exact P₀.smallest_log u (lt_of_le_of_lt hs hu)
    uncappedAnchor := P₀.uncappedAnchor
    uncapped_positive := P₀.uncapped_positive }, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro u hu l
  show ((G l u : ℝ) : ℂ) = E.background (f u) l
  rw [hG_eq l u hu]
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]; exact (hreal u hu l).symm

end ProbeSmoothExtension

/-- An ordinary room around `b` whose larger ball has radius `2 * r`. -/
private def probeBallOrdinaryRoom {r : ℝ} (hr : 0 < r) : OrdinaryRoom n b :=
  let p : ComplexSpace n := fun j => (b j : ℂ)
  have hclosed : ∀ x ∈ closure (Metric.ball p r), dist x p ≤ r := fun _ hx =>
    Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hx)
  { smaller := Metric.ball p r
    larger := Metric.ball p (2 * r)
    smaller_open := Metric.isOpen_ball
    larger_open := Metric.isOpen_ball
    smaller_convex := convex_ball _ _
    larger_convex := convex_ball _ _
    contains_germ := Metric.mem_ball_self hr
    compact_closure := (isCompact_closedBall p r).of_isClosed_subset
      isClosed_closure Metric.closure_ball_subset_closedBall
    larger_compact_closure := by
      apply (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      exact Metric.closure_ball_subset_closedBall
    closure_inside := fun x hx => Metric.mem_ball.mpr (by have := hclosed x hx; linarith)
    slack := r / 2
    slack_positive := by positivity
    slack_ball := fun x hx z hz => Metric.mem_ball.mpr (by
      have hx' := hclosed x hx
      have hz' := Metric.mem_ball.mp hz
      have htri := dist_triangle z x p
      linarith) }

/-- An initial request without retained joins and with the prescribed ordinary room. -/
private def probeInitialRequest (O : OrdinaryRoom n b) : PacketRequest m n k b where
  labels := ∅
  retainedJoins := ∅
  domainUses := []
  minimumSideWeight := 1
  minimumSideWeight_positive := zero_lt_one
  maximumJoinEpsilon := fun _ => 1
  maximumJoinEpsilon_positive := fun _ => zero_lt_one
  derivatives := ∅
  derivatives_sublist := fun _ hw => (Finset.notMem_empty _ hw).elim
  transitions := []
  normalizations := ∅
  jetOrder := 0
  taylorOrder := 0
  backstep := 1
  backstep_positive := one_pos
  angularBufferPowers := []
  safeIntervalLength := 1
  safeIntervalLength_positive := zero_lt_one
  collarWindowConstant := 1
  collarWindowConstant_positive := zero_lt_one
  ordinary := O

/-- Every neighborhood `K` of the complexified germ point contains the working ordinary room of a
planned request without retained joins, together with an open real neighborhood `room` of `b`
inside both the smaller working ordinary room and `X.core.ordinaryDomain`. -/
private theorem exists_probe_working_request (X : ChartDispersal A word array E)
    (K : Set (ComplexSpace n)) (hKb : K ∈ 𝓝 (fun j => (b j : ℂ))) :
    ∃ (R : PacketRequest m n k b) (room : Set (Space n)),
      IsOpen room ∧ b ∈ room ∧
      (X.plan R).working.retainedJoins = ∅ ∧
      (X.plan R).working.ordinary.larger ⊆ K ∧
      (∀ t ∈ room, (fun j => (t j : ℂ)) ∈ (X.plan R).working.ordinary.smaller) ∧
      ∀ t ∈ room, t ∈ X.core.ordinaryDomain := by
  obtain ⟨ε, hε, hεK⟩ := Metric.mem_nhds_iff.mp hKb
  have hr : 0 < ε / 4 := by positivity
  let R := probeInitialRequest (m := m) (k := k) (probeBallOrdinaryRoom (b := b) hr)
  let room : Set (Space n) :=
    {t | (fun j => (t j : ℂ)) ∈ (X.plan R).working.ordinary.smaller}
  have hcont : Continuous (fun (t : Space n) (j : Fin n) => (t j : ℂ)) :=
    continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
  have hroom_open : IsOpen room :=
    (X.plan R).working.ordinary.smaller_open.preimage hcont
  have hb_room : b ∈ room := (X.plan R).working.ordinary.contains_germ
  have hjoins : (X.plan R).working.retainedJoins = ∅ := by
    rw [X.plan_joins]
    rfl
  have hR_sub_K : R.ordinary.larger ⊆ K := by
    intro z hz
    apply hεK
    change z ∈ Metric.ball (fun j => (b j : ℂ)) (2 * (ε / 4)) at hz
    rw [Metric.mem_ball] at hz ⊢
    linarith
  have hlarger_sub_K : (X.plan R).working.ordinary.larger ⊆ K :=
    (X.plan R).refines.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hR_sub_K
  refine ⟨R, room, hroom_open, hb_room, hjoins, hlarger_sub_K, fun _ ht => ht, fun t ht => ?_⟩
  exact X.ordinary_room R t
    ((X.plan R).working.ordinary.closure_inside (subset_closure ht))


section ProbeTargets

private def subseqFlag {m k : ℕ} {F : FlagSignature m k} (A₀ : FlagSequence F)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) : FlagSequence F where
  scale q := A₀.scale (σ q)
  positive q i := A₀.positive (σ q) i
  diverges i := (A₀.diverges i).comp hσ.tendsto_atTop
  hierarchy i j hij := (A₀.hierarchy i j hij).comp hσ.tendsto_atTop
  background q := A₀.background (σ q)
  backgroundLimit := A₀.backgroundLimit
  background_converges := A₀.background_converges.comp hσ.tendsto_atTop
  exact_dependency q i hi := A₀.exact_dependency (σ q) i hi

private lemma sameHeight_subseq_iff {m k : ℕ} {F : FlagSignature m k} {A₀ : FlagSequence F}
    (hsep₀ : HeightSeparated A₀) {σ : ℕ → ℕ} (hσ : StrictMono σ) (x y : Fin m) :
    SameHeight (subseqFlag A₀ σ hσ) x y ↔ SameHeight A₀ x y := by
  constructor
  · intro hs
    rcases hs with ⟨⟨M, hM⟩, ⟨K, hK⟩⟩
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · rcases hsep₀ x y hlt with hs₀ | hfar
      · exact hs₀
      · exfalso
        obtain ⟨n, h1, h2⟩ := ((hσ.tendsto_atTop.eventually (hfar M)).and hM).exists
        dsimp [subseqFlag] at h2
        linarith
    · exact ⟨⟨0, Eventually.of_forall fun _ => le_rfl⟩,
        ⟨0, Eventually.of_forall fun _ => le_rfl⟩⟩
    · rcases hsep₀ y x hgt with hs₀ | hfar
      · exact ⟨hs₀.2, hs₀.1⟩
      · exfalso
        obtain ⟨n, h1, h2⟩ := ((hσ.tendsto_atTop.eventually (hfar K)).and hK).exists
        dsimp [subseqFlag] at h2
        linarith
  · rintro ⟨⟨M, hM⟩, ⟨K, hK⟩⟩
    exact ⟨⟨M, hσ.tendsto_atTop.eventually hM⟩, ⟨K, hσ.tendsto_atTop.eventually hK⟩⟩

private theorem saturated_subseq {m k : ℕ} {F : FlagSignature m k} {A₀ : FlagSequence F}
    (hA₀ : Saturated A₀) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    Saturated (subseqFlag A₀ σ hσ) := by
  refine ⟨fun i j hij => ?_, fun i j hi hj hs => ?_⟩
  · rcases hA₀.1 i j hij with hs | hfar
    · exact Or.inl ((sameHeight_subseq_iff hA₀.1 hσ i j).2 hs)
    · exact Or.inr fun N => hσ.tendsto_atTop.eventually (hfar N)
  · have hs₀ : SameHeight A₀ i j := (sameHeight_subseq_iff hA₀.1 hσ i j).1 hs
    obtain ⟨hij, hrat⟩ := hA₀.2 i j hi hj hs₀
    exact ⟨hij, hrat.comp hσ.tendsto_atTop⟩

private def probeTargets_reindex {Tag : Type} {Cr : PacketCore Tag F n b}
    {W : PacketRequest m n k b} (T : PacketTargets Cr W)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) : PacketTargets Cr W where
  firstBand := T.firstBand
  firstBand_zero := T.firstBand_zero
  point q := T.point (σ q)
  point_admissible q := T.point_admissible (σ q)
  lift q := T.lift (σ q)
  lift_real q := T.lift_real (σ q)
  central q := T.central (σ q)
  logarithm q i := T.logarithm (σ q) i
  background q i := T.background (σ q) i
  logarithm_real q i := T.logarithm_real (σ q) i
  background_real q i := T.background_real (σ q) i
  ordinary_range q := T.ordinary_range (σ q)
  flag := subseqFlag T.flag σ hσ
  flag_saturated := saturated_subseq T.flag_saturated hσ
  flag_scale q i := T.flag_scale (σ q) i
  flag_background q i := T.flag_background (σ q) i

private lemma tendsto_div_exp_atTop_probe {S : ℕ → ℝ} (hS : Tendsto S atTop atTop) :
    Tendsto (fun q => S q / Real.exp (S q)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun q => 2 * (S q)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hS)
  refine squeeze_zero' ?_ ?_ hinv
  · filter_upwards [hS.eventually (eventually_ge_atTop (1 : ℝ))] with q hq
    exact div_nonneg (by linarith) (Real.exp_nonneg _)
  · filter_upwards [hS.eventually (eventually_ge_atTop (1 : ℝ))] with q hq
    have hpos : 0 < S q := by linarith
    have hpow := Real.pow_div_factorial_le_exp (S q) hpos.le 2
    have hsq : (S q) ^ 2 / 2 ≤ Real.exp (S q) := by simpa using hpow
    have hsq_pos : 0 < (S q) ^ 2 / 2 := by positivity
    calc S q / Real.exp (S q)
        ≤ S q / ((S q) ^ 2 / 2) := div_le_div_of_nonneg_left hpos.le hsq_pos hsq
      _ = 2 * (S q)⁻¹ := by field_simp [hpos.ne']

private lemma tendsto_log_div_self_probe {S : ℕ → ℝ} (hS : Tendsto S atTop atTop) :
    Tendsto (fun q => Real.log (S q) / S q) atTop (𝓝 0) := by
  have hlog : Tendsto (fun q => Real.log (S q)) atTop atTop :=
    Real.tendsto_log_atTop.comp hS
  refine (tendsto_div_exp_atTop_probe hlog).congr' ?_
  filter_upwards [hS.eventually (eventually_gt_atTop (0 : ℝ))] with q hq
  rw [Real.exp_log hq]

private lemma tendsto_div_zero_of_exp_le_probe {X Y : ℕ → ℝ}
    (hY : ∀ q, 0 < Y q) (hX : Tendsto X atTop atTop)
    (hle : ∀ᶠ q in atTop, Real.exp (X q) ≤ Y q) :
    Tendsto (fun q => X q / Y q) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_div_exp_atTop_probe hX)
  · filter_upwards [hX.eventually (eventually_ge_atTop (0 : ℝ))] with q hq
    exact div_nonneg hq (hY q).le
  · filter_upwards [hle, hX.eventually (eventually_ge_atTop (0 : ℝ))] with q h1 h2
    exact div_le_div_of_nonneg_left h2 (Real.exp_pos _) h1

private lemma tendsto_div_zero_of_log_sub_atTop_probe {X Y : ℕ → ℝ}
    (hX : ∀ q, 0 < X q) (hY : ∀ q, 0 < Y q)
    (hgap : Tendsto (fun q => Real.log (Y q) - Real.log (X q)) atTop atTop) :
    Tendsto (fun q => X q / Y q) atTop (𝓝 0) := by
  have hexp : Tendsto (fun q => Real.exp (-(Real.log (Y q) - Real.log (X q)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hgap)
  refine hexp.congr fun q => ?_
  rw [neg_sub, Real.exp_sub, Real.exp_log (hX q), Real.exp_log (hY q)]

private lemma tendsto_linear_comb_div_leading {m : ℕ} {S : ℕ → Space m} {bg : ℕ → ℝ} {B : ℝ}
    (hbg : ∀ q, |bg q| ≤ B) (α : Fin m → ℝ) (j₀ : Fin m)
    (hzero : ∀ l : Fin m, l < j₀ → α l = 0)
    (hdiv : Tendsto (fun q => S q j₀) atTop atTop)
    (hhier : ∀ l : Fin m, j₀ < l → Tendsto (fun q => S q l / S q j₀) atTop (𝓝 0)) :
    Tendsto (fun q => (∑ l : Fin m, α l * S q l + bg q) / S q j₀) atTop (𝓝 (α j₀)) := by
  have hbg_lim : Tendsto (fun q => bg q / S q j₀) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hupper : Tendsto (fun q => max B 0 * (S q j₀)⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hdiv)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hupper
    filter_upwards [hdiv.eventually (eventually_gt_atTop (0 : ℝ))] with q hq
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hq, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ((hbg q).trans (le_max_left B 0)) (inv_nonneg.2 hq.le)
  have hterm : ∀ l : Fin m, Tendsto (fun q => α l * S q l / S q j₀) atTop
      (𝓝 (if l = j₀ then α j₀ else 0)) := by
    intro l
    rcases lt_trichotomy l j₀ with hlt | rfl | hgt
    · simp only [hlt.ne, ↓reduceIte, hzero l hlt, zero_mul, zero_div]
      exact tendsto_const_nhds
    · simp only [↓reduceIte]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hdiv.eventually (eventually_gt_atTop (0 : ℝ))] with q hq
      exact (mul_div_cancel_right₀ (α l) hq.ne').symm
    · simp only [hgt.ne', ↓reduceIte]
      have h1 : Tendsto (fun q => α l * (S q l / S q j₀)) atTop (𝓝 (α l * 0)) :=
        tendsto_const_nhds.mul (hhier l hgt)
      simpa [mul_div_assoc] using h1
  have hsum : Tendsto (fun q => ∑ l : Fin m, (α l * S q l / S q j₀)) atTop
      (𝓝 (∑ l : Fin m, if l = j₀ then α j₀ else 0)) :=
    tendsto_finsetSum Finset.univ fun l _ => hterm l
  have hite : (∑ l : Fin m, if l = j₀ then α j₀ else 0) = α j₀ := by simp
  rw [hite] at hsum
  have htot := hsum.add hbg_lim
  rw [add_zero] at htot
  refine htot.congr fun q => ?_
  rw [add_div, Finset.sum_div]

private lemma scale_bounds_of_log_div_tendsto {S₁ S₀ : ℕ → ℝ} {c : ℝ}
    (hpos : ∀ q, 0 < S₁ q) (hS₀ : Tendsto S₀ atTop atTop) (hc : 0 < c)
    (hlim : Tendsto (fun q => Real.log (S₁ q) / S₀ q) atTop (𝓝 c)) :
    Tendsto S₁ atTop atTop ∧
      (∀ᶠ q in atTop, (c / 2) * S₀ q ≤ Real.log (S₁ q)) ∧
      (∀ᶠ q in atTop, S₀ q ≤ S₁ q) ∧
      (∀ᶠ q in atTop, S₁ q ≤ (Real.exp^[2]) (S₀ q)) ∧
      Tendsto (fun q => S₀ q / S₁ q) atTop (𝓝 0) := by
  have hlow_ev : ∀ᶠ q in atTop, (c / 2) * S₀ q ≤ Real.log (S₁ q) := by
    have hev := hlim.eventually (Ioi_mem_nhds (by linarith : c / 2 < c))
    filter_upwards [hev, hS₀.eventually (eventually_gt_atTop (0 : ℝ))] with q h1 h2
    change c / 2 < Real.log (S₁ q) / S₀ q at h1
    exact ((lt_div_iff₀ h2).1 h1).le
  have hlog_div : Tendsto (fun q => Real.log (S₁ q)) atTop atTop :=
    tendsto_atTop_mono' atTop hlow_ev (hS₀.const_mul_atTop (by positivity))
  have hS₁_div : Tendsto S₁ atTop atTop := by
    refine (Real.tendsto_exp_atTop.comp hlog_div).congr fun q => ?_
    exact Real.exp_log (hpos q)
  have hge_ev : ∀ᶠ q in atTop, S₀ q ≤ S₁ q := by
    filter_upwards [hlow_ev, hS₀.eventually (eventually_ge_atTop (8 / c ^ 2 + 1))] with q h1 h2
    have hbd_pos : 0 < 8 / c ^ 2 + 1 := by positivity
    have hS₀_pos : 0 < S₀ q := lt_of_lt_of_le hbd_pos h2
    set y : ℝ := (c / 2) * S₀ q
    have hy_pos : 0 < y := by positivity
    have hpow := Real.pow_div_factorial_le_exp y hy_pos.le 2
    have hsq : y ^ 2 / 2 ≤ Real.exp y := by simpa using hpow
    have hexp_le : Real.exp y ≤ S₁ q := by
      rw [← Real.exp_log (hpos q)]
      exact Real.exp_le_exp.2 h1
    have hy2 : S₀ q ≤ y ^ 2 / 2 := by
      have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
      have h3 : 8 ≤ c ^ 2 * S₀ q := by
        have := (div_le_iff₀ hc2).1 (by linarith : 8 / c ^ 2 ≤ S₀ q)
        linarith
      dsimp [y]
      nlinarith
    exact hy2.trans (hsq.trans hexp_le)
  have hle_exp2 : ∀ᶠ q in atTop, S₁ q ≤ (Real.exp^[2]) (S₀ q) := by
    have hev := hlim.eventually (Iio_mem_nhds (by linarith : c < c + 1))
    filter_upwards [hev, hS₀.eventually (eventually_ge_atTop (2 * (c + 1)))] with q h1 h2
    have hbd_pos : 0 < 2 * (c + 1) := by positivity
    have hS₀_pos : 0 < S₀ q := lt_of_lt_of_le hbd_pos h2
    change Real.log (S₁ q) / S₀ q < c + 1 at h1
    have hlog_le : Real.log (S₁ q) ≤ (c + 1) * S₀ q := ((div_lt_iff₀ hS₀_pos).1 h1).le
    have hpow := Real.pow_div_factorial_le_exp (S₀ q) hS₀_pos.le 2
    have hsq : (S₀ q) ^ 2 / 2 ≤ Real.exp (S₀ q) := by simpa using hpow
    have hlin_sq : (c + 1) * S₀ q ≤ (S₀ q) ^ 2 / 2 := by nlinarith
    have hlog_exp : Real.log (S₁ q) ≤ Real.exp (S₀ q) := hlog_le.trans (hlin_sq.trans hsq)
    show S₁ q ≤ Real.exp (Real.exp (S₀ q))
    rw [← Real.exp_log (hpos q)]
    exact Real.exp_le_exp.2 hlog_exp
  have hdiv_zero : Tendsto (fun q => S₀ q / S₁ q) atTop (𝓝 0) := by
    set y : ℕ → ℝ := fun q => (c / 2) * S₀ q
    have hy : Tendsto y atTop atTop := hS₀.const_mul_atTop (by positivity)
    have hupper : Tendsto (fun q => (2 / c) * (y q / Real.exp (y q))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_div_exp_atTop_probe hy)
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [hS₀.eventually (eventually_ge_atTop (0 : ℝ))] with q hq
      exact div_nonneg hq (hpos q).le
    · filter_upwards [hlow_ev, hS₀.eventually (eventually_gt_atTop (0 : ℝ))] with q h1 h2
      have hexp_le : Real.exp (y q) ≤ S₁ q := by
        rw [← Real.exp_log (hpos q)]
        exact Real.exp_le_exp.2 h1
      calc S₀ q / S₁ q
          ≤ S₀ q / Real.exp (y q) :=
            div_le_div_of_nonneg_left h2.le (Real.exp_pos _) hexp_le
        _ = (2 / c) * (y q / Real.exp (y q)) := by
            dsimp [y]
            field_simp [hc.ne']
  exact ⟨hS₁_div, hlow_ev, hge_ev, hle_exp2, hdiv_zero⟩

private theorem exists_recomputedFlag_saturated {m k : ℕ} {F : FlagSignature m k}
    (A_ref : FlagSequence F) (hA_ref : Saturated A_ref)
    (B_ref : ℝ) (hB_ref : ∀ q i, |A_ref.background q i| ≤ B_ref)
    (S' : ℕ → Space m) (bg' : Space m)
    (hpos' : ∀ q i, 0 < S' q i)
    (hfree' : ∀ q (l : Fin k), S' q (F.freeNode l) = A_ref.scale q (F.freeNode l))
    (hdep' : ∀ q i, i ∉ Set.range F.freeNode →
      Real.log (S' q i) = ∑ j, F.coefficient i j * S' q j + bg' i) :
    ∃ A' : FlagSequence F, Saturated A' ∧ A'.scale = S' ∧ A'.background = fun _ => bg' := by
  classical
  have hfree_mem : ∀ {i : Fin m}, i ∈ Set.range F.freeNode → ∀ q, S' q i = A_ref.scale q i := by
    rintro i ⟨l, rfl⟩ q
    exact hfree' q l
  let StepProp : Fin m → Prop := fun i =>
    Tendsto (fun q => S' q i) atTop atTop ∧
      (∀ w : Fin m, i < w → Tendsto (fun q => S' q w / S' q i) atTop (𝓝 0)) ∧
      ∃ K_i : ℕ, (∀ᶠ q in atTop, S' q i ≤ (Real.exp^[K_i]) (A_ref.scale q i)) ∧
        (∀ᶠ q in atTop, A_ref.scale q i ≤ (Real.exp^[K_i]) (S' q i))
  have hStep_dist : ∀ d : ℕ, ∀ i : Fin m, m - 1 - i.val = d → StepProp i := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ihd =>
      intro i hd
      have IH : ∀ j : Fin m, i < j → StepProp j := by
        intro j hij
        have hlt_j : j.val < m := j.isLt
        have hij_val : i.val < j.val := hij
        exact ihd (m - 1 - j.val) (by omega) j rfl
      have hdiv_tower : Tendsto (fun q => S' q i) atTop atTop ∧
          ∃ K_i : ℕ, (∀ᶠ q in atTop, S' q i ≤ (Real.exp^[K_i]) (A_ref.scale q i)) ∧
            (∀ᶠ q in atTop, A_ref.scale q i ≤ (Real.exp^[K_i]) (S' q i)) := by
        by_cases hi : i ∈ Set.range F.freeNode
        · refine ⟨(A_ref.diverges i).congr fun q => (hfree_mem hi q).symm, 0,
            Eventually.of_forall fun q => (hfree_mem hi q).le,
            Eventually.of_forall fun q => (hfree_mem hi q).ge⟩
        · obtain ⟨j₀, hij₀, hc₀, hzero⟩ := F.leading i hi
          have hIH₀ := IH j₀ hij₀
          have hlim' : Tendsto (fun q => Real.log (S' q i) / S' q j₀)
              atTop (𝓝 (F.coefficient i j₀)) := by
            refine (tendsto_linear_comb_div_leading (bg := fun _ => bg' i) (B := |bg' i|)
              (fun _ => le_rfl) (F.coefficient i) j₀ hzero hIH₀.1 hIH₀.2.1).congr fun q => ?_
            rw [← hdep' q i hi]
          have hlim_ref : Tendsto (fun q => Real.log (A_ref.scale q i) / A_ref.scale q j₀)
              atTop (𝓝 (F.coefficient i j₀)) := by
            refine (tendsto_linear_comb_div_leading (bg := fun q => A_ref.background q i)
              (B := B_ref) (fun q => hB_ref q i) (F.coefficient i) j₀ hzero
              (A_ref.diverges j₀) (fun l hl => A_ref.hierarchy j₀ l hl)).congr fun q => ?_
            rw [← A_ref.exact_dependency q i hi]
          obtain ⟨hdiv', _, hge', hle_exp2', _⟩ :=
            scale_bounds_of_log_div_tendsto (fun q => hpos' q i) hIH₀.1 hc₀ hlim'
          obtain ⟨_, _, hge_ref, hle_exp2_ref, _⟩ :=
            scale_bounds_of_log_div_tendsto (fun q => A_ref.positive q i)
              (A_ref.diverges j₀) hc₀ hlim_ref
          obtain ⟨K₀, hK₀_1, hK₀_2⟩ := hIH₀.2.2
          refine ⟨hdiv', 2 + K₀, ?_, ?_⟩
          · filter_upwards [hle_exp2', hK₀_1, hge_ref] with q h1 h2 h3
            calc S' q i
                ≤ (Real.exp^[2]) (S' q j₀) := h1
              _ ≤ (Real.exp^[2]) ((Real.exp^[K₀]) (A_ref.scale q j₀)) :=
                  (exp_iter_strictMono 2).monotone h2
              _ = (Real.exp^[2 + K₀]) (A_ref.scale q j₀) :=
                  (Function.iterate_add_apply Real.exp 2 K₀ _).symm
              _ ≤ (Real.exp^[2 + K₀]) (A_ref.scale q i) :=
                  (exp_iter_strictMono (2 + K₀)).monotone h3
          · filter_upwards [hle_exp2_ref, hK₀_2, hge'] with q h1 h2 h3
            calc A_ref.scale q i
                ≤ (Real.exp^[2]) (A_ref.scale q j₀) := h1
              _ ≤ (Real.exp^[2]) ((Real.exp^[K₀]) (S' q j₀)) :=
                  (exp_iter_strictMono 2).monotone h2
              _ = (Real.exp^[2 + K₀]) (S' q j₀) :=
                  (Function.iterate_add_apply Real.exp 2 K₀ _).symm
              _ ≤ (Real.exp^[2 + K₀]) (S' q i) :=
                  (exp_iter_strictMono (2 + K₀)).monotone h3
      have hsucc : ∀ hlt : i.val + 1 < m,
          Tendsto (fun q => S' q ⟨i.val + 1, hlt⟩ / S' q i) atTop (𝓝 0) := by
        intro hlt
        let v : Fin m := ⟨i.val + 1, hlt⟩
        have hiv : i < v := Nat.lt_succ_self i.val
        by_cases hi : i ∈ Set.range F.freeNode <;> by_cases hv : v ∈ Set.range F.freeNode
        · exact (A_ref.hierarchy i v hiv).congr fun q => by
            rw [hfree_mem hv q, hfree_mem hi q]
        · rcases hA_ref.1 i v hiv with hsame | hfar
          · exfalso
            exact absurd hiv (not_lt_of_gt (hA_ref.2 v i hv hi ⟨hsame.2, hsame.1⟩).1)
          · obtain ⟨K_v, hKv_1, _⟩ := (IH v hiv).2.2
            refine tendsto_div_zero_of_exp_le_probe (fun q => hpos' q i) (IH v hiv).1 ?_
            filter_upwards [hKv_1, hfar (1 + K_v)] with q h1 h2
            rw [hfree_mem hi q]
            have h3 : Real.exp (S' q v) ≤ (Real.exp^[1 + K_v]) (A_ref.scale q v) := by
              rw [Function.iterate_add_apply, Function.iterate_one]
              exact Real.exp_le_exp.2 h1
            exact h3.trans h2.le
        · obtain ⟨j₀, hij₀, hc₀, hzero⟩ := F.leading i hi
          have hIH₀ := IH j₀ hij₀
          have hlim' : Tendsto (fun q => Real.log (S' q i) / S' q j₀)
              atTop (𝓝 (F.coefficient i j₀)) := by
            refine (tendsto_linear_comb_div_leading (bg := fun _ => bg' i) (B := |bg' i|)
              (fun _ => le_rfl) (F.coefficient i) j₀ hzero hIH₀.1 hIH₀.2.1).congr fun q => ?_
            rw [← hdep' q i hi]
          obtain ⟨_, hlow', _, _, hdiv_j₀_i⟩ :=
            scale_bounds_of_log_div_tendsto (fun q => hpos' q i) hIH₀.1 hc₀ hlim'
          have hv_le_j₀ : v ≤ j₀ := Nat.succ_le_of_lt hij₀
          rcases eq_or_lt_of_le hv_le_j₀ with hv_eq | hv_lt_j₀
          · change Tendsto (fun q => S' q v / S' q i) atTop (𝓝 0)
            rw [hv_eq]
            exact hdiv_j₀_i
          · have hlim_ref : Tendsto (fun q => Real.log (A_ref.scale q i) / A_ref.scale q j₀)
                atTop (𝓝 (F.coefficient i j₀)) := by
              refine (tendsto_linear_comb_div_leading (bg := fun q => A_ref.background q i)
                (B := B_ref) (fun q => hB_ref q i) (F.coefficient i) j₀ hzero
                (A_ref.diverges j₀) (fun l hl => A_ref.hierarchy j₀ l hl)).congr fun q => ?_
              rw [← A_ref.exact_dependency q i hi]
            obtain ⟨_, _, _, hle_exp2_ref, _⟩ :=
              scale_bounds_of_log_div_tendsto (fun q => A_ref.positive q i)
                (A_ref.diverges j₀) hc₀ hlim_ref
            rcases hA_ref.1 i v hiv with hsame | hfar
            · have hsame_j₀v : SameHeight A_ref j₀ v := by
                refine ⟨⟨0, ?_⟩, ?_⟩
                · have hev := (A_ref.hierarchy v j₀ hv_lt_j₀).eventually
                    (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
                  filter_upwards [hev] with q hq
                  change A_ref.scale q j₀ / A_ref.scale q v < 1 at hq
                  exact ((div_lt_one (A_ref.positive q v)).1 hq).le
                · obtain ⟨M, hM⟩ := hsame.2
                  refine ⟨M + 2, ?_⟩
                  filter_upwards [hM, hle_exp2_ref] with q h1 h2
                  calc A_ref.scale q v
                      ≤ (Real.exp^[M]) (A_ref.scale q i) := h1
                    _ ≤ (Real.exp^[M]) ((Real.exp^[2]) (A_ref.scale q j₀)) :=
                        (exp_iter_strictMono M).monotone h2
                    _ = (Real.exp^[M + 2]) (A_ref.scale q j₀) :=
                        (Function.iterate_add_apply Real.exp M 2 _).symm
              have hj₀_free : j₀ ∈ Set.range F.freeNode := by
                by_contra hj₀_dep
                exact absurd hv_lt_j₀
                  (not_lt_of_gt (hA_ref.2 j₀ v hj₀_dep hv hsame_j₀v).1)
              have hrat_logs : Tendsto (fun q => Real.log (A_ref.scale q i) / Real.log (S' q i))
                  atTop (𝓝 1) := by
                have hq_lim := hlim_ref.div hlim' hc₀.ne'
                rw [div_self hc₀.ne'] at hq_lim
                refine hq_lim.congr' ?_
                filter_upwards [hIH₀.1.eventually (eventually_gt_atTop (0 : ℝ))] with q hq
                have heq : A_ref.scale q j₀ = S' q j₀ := (hfree_mem hj₀_free q).symm
                show (Real.log (A_ref.scale q i) / A_ref.scale q j₀) /
                    (Real.log (S' q i) / S' q j₀) =
                  Real.log (A_ref.scale q i) / Real.log (S' q i)
                rw [heq, div_div_div_cancel_right₀ hq.ne']
              have hrat_v : Tendsto (fun q => Real.log (S' q v) / Real.log (S' q i))
                  atTop (𝓝 0) := by
                have hprod := ((hA_ref.2 i v hi hv hsame).2).mul hrat_logs
                rw [zero_mul] at hprod
                refine hprod.congr' ?_
                filter_upwards [(A_ref.diverges i).eventually (eventually_gt_atTop (1 : ℝ))]
                  with q hq
                have hlog_ne : Real.log (A_ref.scale q i) ≠ 0 :=
                  (Real.log_pos hq).ne'
                rw [hfree_mem hv q, div_mul_div_cancel₀ hlog_ne]
              refine tendsto_div_zero_of_log_sub_atTop_probe
                (fun q => hpos' q v) (fun q => hpos' q i) ?_
              have hlog_i_div : Tendsto (fun q => Real.log (S' q i)) atTop atTop :=
                Real.tendsto_log_atTop.comp hdiv_tower.1
              have hhalf : ∀ᶠ q in atTop,
                  (1 / 2) * Real.log (S' q i) ≤ Real.log (S' q i) - Real.log (S' q v) := by
                filter_upwards [hrat_v.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
                  hlog_i_div.eventually (eventually_gt_atTop (0 : ℝ))] with q h1 h2
                change Real.log (S' q v) / Real.log (S' q i) < 1 / 2 at h1
                have h3 := (div_lt_iff₀ h2).1 h1
                linarith
              exact tendsto_atTop_mono' atTop hhalf (hlog_i_div.const_mul_atTop (by norm_num))
            · obtain ⟨K_i, _, hKi_2⟩ := hdiv_tower.2
              refine tendsto_div_zero_of_exp_le_probe (fun q => hpos' q i) (IH v hiv).1 ?_
              filter_upwards [hKi_2, hfar (K_i + 1)] with q h1 h2
              have h3 : (Real.exp^[K_i]) (Real.exp (S' q v)) < (Real.exp^[K_i]) (S' q i) := by
                have hrew : (Real.exp^[K_i]) (Real.exp (S' q v)) =
                    (Real.exp^[K_i + 1]) (A_ref.scale q v) := by
                  rw [hfree_mem hv q, Function.iterate_add_apply, Function.iterate_one]
                rw [hrew]
                exact lt_of_lt_of_le h2 h1
              exact ((exp_iter_strictMono K_i).lt_iff_lt.1 h3).le
        · let α : Fin m → ℝ := fun l => F.coefficient i l - F.coefficient v l
          let S_diff : Finset (Fin m) := Finset.univ.filter (fun l => α l ≠ 0)
          have hS_ne : S_diff.Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            have hall_zero : ∀ l : Fin m, α l = 0 := by
              intro l
              by_contra hne
              have : l ∈ S_diff := Finset.mem_filter.2 ⟨Finset.mem_univ l, hne⟩
              rw [hempty] at this
              exact Finset.notMem_empty l this
            have hbd_gap : ∀ q, Real.log (A_ref.scale q i) - Real.log (A_ref.scale q v) ≤
                2 * max B_ref 0 := by
              intro q
              rw [A_ref.exact_dependency q i hi, A_ref.exact_dependency q v hv]
              have hsum_eq : ∑ j, F.coefficient i j * A_ref.scale q j =
                  ∑ j, F.coefficient v j * A_ref.scale q j := by
                refine Finset.sum_congr rfl fun j _ => ?_
                have := sub_eq_zero.1 (hall_zero j)
                rw [this]
              rw [hsum_eq]
              have hbi := (le_abs_self _).trans ((hB_ref q i).trans (le_max_left B_ref 0))
              have hbv := (neg_le_abs _).trans ((hB_ref q v).trans (le_max_left B_ref 0))
              linarith
            have hev := (A_ref.hierarchy i v hiv).eventually
              (Iio_mem_nhds (Real.exp_pos (-(2 * max B_ref 0 + 1))))
            obtain ⟨q, hq⟩ := hev.exists
            change A_ref.scale q v / A_ref.scale q i < Real.exp (-(2 * max B_ref 0 + 1)) at hq
            have hrew : A_ref.scale q v / A_ref.scale q i =
                Real.exp (Real.log (A_ref.scale q v) - Real.log (A_ref.scale q i)) := by
              rw [Real.exp_sub, Real.exp_log (A_ref.positive q v),
                Real.exp_log (A_ref.positive q i)]
            rw [hrew] at hq
            have hlt_exp := Real.exp_lt_exp.1 hq
            have hle_exp := hbd_gap q
            linarith
          let j_star : Fin m := S_diff.min' hS_ne
          have hj_star_mem : j_star ∈ S_diff := Finset.min'_mem S_diff hS_ne
          have hα_ne : α j_star ≠ 0 := (Finset.mem_filter.1 hj_star_mem).2
          have hij_star : i < j_star := by
            by_contra hnot
            have hle : j_star ≤ i := not_lt.1 hnot
            have h1 := F.triangular i j_star hle
            have h2 := F.triangular v j_star (hle.trans hiv.le)
            apply hα_ne
            dsimp [α]
            rw [h1, h2, sub_self]
          have hα_zero_lt : ∀ l : Fin m, l < j_star → α l = 0 := by
            intro l hl
            by_contra hne
            have hmem : l ∈ S_diff := Finset.mem_filter.2 ⟨Finset.mem_univ l, hne⟩
            exact not_lt_of_ge (Finset.min'_le S_diff l hmem) hl
          have hlim_ref_diff : Tendsto (fun q =>
              (Real.log (A_ref.scale q i) - Real.log (A_ref.scale q v)) / A_ref.scale q j_star)
              atTop (𝓝 (α j_star)) := by
            refine (tendsto_linear_comb_div_leading
              (bg := fun q => A_ref.background q i - A_ref.background q v)
              (B := 2 * max B_ref 0) (fun q => ?_) α j_star hα_zero_lt
              (A_ref.diverges j_star) (fun l hl => A_ref.hierarchy j_star l hl)).congr fun q => ?_
            · calc |A_ref.background q i - A_ref.background q v|
                  ≤ |A_ref.background q i| + |A_ref.background q v| := abs_sub _ _
                _ ≤ B_ref + B_ref := add_le_add (hB_ref q i) (hB_ref q v)
                _ ≤ 2 * max B_ref 0 := by linarith [le_max_left B_ref 0]
            · rw [A_ref.exact_dependency q i hi, A_ref.exact_dependency q v hv]
              congr 1
              have hsub : (∑ l, F.coefficient i l * A_ref.scale q l) -
                  (∑ l, F.coefficient v l * A_ref.scale q l) =
                  ∑ l, α l * A_ref.scale q l := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun l _ => ?_
                dsimp [α]; ring
              linarith
          have hα_nonneg : 0 ≤ α j_star := by
            refine ge_of_tendsto hlim_ref_diff ?_
            have hev := (A_ref.hierarchy i v hiv).eventually
              (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
            filter_upwards [hev] with q hq
            change A_ref.scale q v / A_ref.scale q i < 1 at hq
            have hlt_sc : A_ref.scale q v < A_ref.scale q i :=
              (div_lt_one (A_ref.positive q i)).1 hq
            have hlog_le : Real.log (A_ref.scale q v) ≤ Real.log (A_ref.scale q i) :=
              Real.log_le_log (A_ref.positive q v) hlt_sc.le
            exact div_nonneg (sub_nonneg.2 hlog_le) (A_ref.positive q j_star).le
          have hα_pos : 0 < α j_star := lt_of_le_of_ne hα_nonneg hα_ne.symm
          have hIH_star := IH j_star hij_star
          have hlim'_diff : Tendsto (fun q =>
              (Real.log (S' q i) - Real.log (S' q v)) / S' q j_star)
              atTop (𝓝 (α j_star)) := by
            refine (tendsto_linear_comb_div_leading
              (bg := fun _ => bg' i - bg' v)
              (B := |bg' i - bg' v|) (fun _ => le_rfl) α j_star hα_zero_lt
              hIH_star.1 hIH_star.2.1).congr fun q => ?_
            rw [hdep' q i hi, hdep' q v hv]
            congr 1
            have hsub : (∑ l, F.coefficient i l * S' q l) -
                (∑ l, F.coefficient v l * S' q l) =
                ∑ l, α l * S' q l := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun l _ => ?_
              dsimp [α]; ring
            linarith
          refine tendsto_div_zero_of_log_sub_atTop_probe
            (fun q => hpos' q v) (fun q => hpos' q i) ?_
          have hlow : ∀ᶠ q in atTop,
              (α j_star / 2) * S' q j_star ≤ Real.log (S' q i) - Real.log (S' q v) := by
            filter_upwards [hlim'_diff.eventually (Ioi_mem_nhds (by linarith : α j_star / 2 < α j_star)),
              hIH_star.1.eventually (eventually_gt_atTop (0 : ℝ))] with q h1 h2
            change α j_star / 2 < (Real.log (S' q i) - Real.log (S' q v)) / S' q j_star at h1
            exact ((lt_div_iff₀ h2).1 h1).le
          exact tendsto_atTop_mono' atTop hlow (hIH_star.1.const_mul_atTop (by positivity))
      refine ⟨hdiv_tower.1, fun w hiw => ?_, hdiv_tower.2⟩
      have hlt : i.val + 1 < m := lt_of_le_of_lt (Nat.succ_le_of_lt hiw) w.isLt
      let v : Fin m := ⟨i.val + 1, hlt⟩
      have hvw_le : v ≤ w := Nat.succ_le_of_lt hiw
      rcases eq_or_lt_of_le hvw_le with rfl | hvw
      · exact hsucc hlt
      · have hprod := ((IH v (Nat.lt_succ_self i.val)).2.1 w hvw).mul (hsucc hlt)
        rw [zero_mul] at hprod
        refine hprod.congr fun q => ?_
        exact div_mul_div_cancel₀ (hpos' q v).ne'
  have hStep : ∀ i : Fin m, StepProp i := fun i => hStep_dist (m - 1 - i.val) i rfl
  let A' : FlagSequence F :=
    { scale := S'
      positive := hpos'
      diverges := fun i => (hStep i).1
      hierarchy := fun i j hij => (hStep i).2.1 j hij
      background := fun _ => bg'
      backgroundLimit := bg'
      background_converges := tendsto_const_nhds
      exact_dependency := hdep' }
  have hSame : ∀ x y : Fin m, SameHeight A' x y ↔ SameHeight A_ref x y := by
    intro x y
    obtain ⟨Kx, hKx1, hKx2⟩ := (hStep x).2.2
    obtain ⟨Ky, hKy1, hKy2⟩ := (hStep y).2.2
    constructor
    · rintro ⟨⟨M, hM⟩, ⟨N, hN⟩⟩
      refine ⟨⟨Kx + M + Ky, ?_⟩, ⟨Ky + N + Kx, ?_⟩⟩
      · filter_upwards [hKx2, hM, hKy1] with q h1 h2 h3
        calc A_ref.scale q x
            ≤ (Real.exp^[Kx]) (S' q x) := h1
          _ ≤ (Real.exp^[Kx]) ((Real.exp^[M]) (S' q y)) :=
              (exp_iter_strictMono Kx).monotone h2
          _ = (Real.exp^[Kx + M]) (S' q y) :=
              (Function.iterate_add_apply Real.exp Kx M _).symm
          _ ≤ (Real.exp^[Kx + M]) ((Real.exp^[Ky]) (A_ref.scale q y)) :=
              (exp_iter_strictMono (Kx + M)).monotone h3
          _ = (Real.exp^[Kx + M + Ky]) (A_ref.scale q y) :=
              (Function.iterate_add_apply Real.exp (Kx + M) Ky _).symm
      · filter_upwards [hKy2, hN, hKx1] with q h1 h2 h3
        calc A_ref.scale q y
            ≤ (Real.exp^[Ky]) (S' q y) := h1
          _ ≤ (Real.exp^[Ky]) ((Real.exp^[N]) (S' q x)) :=
              (exp_iter_strictMono Ky).monotone h2
          _ = (Real.exp^[Ky + N]) (S' q x) :=
              (Function.iterate_add_apply Real.exp Ky N _).symm
          _ ≤ (Real.exp^[Ky + N]) ((Real.exp^[Kx]) (A_ref.scale q x)) :=
              (exp_iter_strictMono (Ky + N)).monotone h3
          _ = (Real.exp^[Ky + N + Kx]) (A_ref.scale q x) :=
              (Function.iterate_add_apply Real.exp (Ky + N) Kx _).symm
    · rintro ⟨⟨M, hM⟩, ⟨N, hN⟩⟩
      refine ⟨⟨Kx + M + Ky, ?_⟩, ⟨Ky + N + Kx, ?_⟩⟩
      · filter_upwards [hKx1, hM, hKy2] with q h1 h2 h3
        calc S' q x
            ≤ (Real.exp^[Kx]) (A_ref.scale q x) := h1
          _ ≤ (Real.exp^[Kx]) ((Real.exp^[M]) (A_ref.scale q y)) :=
              (exp_iter_strictMono Kx).monotone h2
          _ = (Real.exp^[Kx + M]) (A_ref.scale q y) :=
              (Function.iterate_add_apply Real.exp Kx M _).symm
          _ ≤ (Real.exp^[Kx + M]) ((Real.exp^[Ky]) (S' q y)) :=
              (exp_iter_strictMono (Kx + M)).monotone h3
          _ = (Real.exp^[Kx + M + Ky]) (S' q y) :=
              (Function.iterate_add_apply Real.exp (Kx + M) Ky _).symm
      · filter_upwards [hKy1, hN, hKx2] with q h1 h2 h3
        calc S' q y
            ≤ (Real.exp^[Ky]) (A_ref.scale q y) := h1
          _ ≤ (Real.exp^[Ky]) ((Real.exp^[N]) (A_ref.scale q x)) :=
              (exp_iter_strictMono Ky).monotone h2
          _ = (Real.exp^[Ky + N]) (A_ref.scale q x) :=
              (Function.iterate_add_apply Real.exp Ky N _).symm
          _ ≤ (Real.exp^[Ky + N]) ((Real.exp^[Kx]) (S' q x)) :=
              (exp_iter_strictMono (Ky + N)).monotone h3
          _ = (Real.exp^[Ky + N + Kx]) (S' q x) :=
              (Function.iterate_add_apply Real.exp (Ky + N) Kx _).symm
  have hHeightSep : HeightSeparated A' := by
    intro x y hxy
    rcases hA_ref.1 x y hxy with hs | hfar
    · exact Or.inl ((hSame x y).2 hs)
    · refine Or.inr fun N => ?_
      obtain ⟨Kx, _, hKx2⟩ := (hStep x).2.2
      obtain ⟨Ky, hKy1, _⟩ := (hStep y).2.2
      filter_upwards [hKx2, hKy1, hfar (Kx + N + Ky)] with q h1 h2 h3
      have h4 : (Real.exp^[Kx]) ((Real.exp^[N]) (S' q y)) < (Real.exp^[Kx]) (S' q x) := by
        calc (Real.exp^[Kx]) ((Real.exp^[N]) (S' q y))
            = (Real.exp^[Kx + N]) (S' q y) :=
              (Function.iterate_add_apply Real.exp Kx N _).symm
          _ ≤ (Real.exp^[Kx + N]) ((Real.exp^[Ky]) (A_ref.scale q y)) :=
              (exp_iter_strictMono (Kx + N)).monotone h2
          _ = (Real.exp^[Kx + N + Ky]) (A_ref.scale q y) :=
              (Function.iterate_add_apply Real.exp (Kx + N) Ky _).symm
          _ < A_ref.scale q x := h3
          _ ≤ (Real.exp^[Kx]) (S' q x) := h1
      exact (exp_iter_strictMono Kx).lt_iff_lt.1 h4
  refine ⟨A', ⟨hHeightSep, ?_⟩, rfl, rfl⟩
  intro i f hi hf hsame'
  have hsame_ref : SameHeight A_ref i f := (hSame i f).1 hsame'
  obtain ⟨hif, hrat_ref⟩ := hA_ref.2 i f hi hf hsame_ref
  refine ⟨hif, ?_⟩
  obtain ⟨j₀, hij₀, hc₀, hzero⟩ := F.leading i hi
  have hlim' : Tendsto (fun q => Real.log (S' q i) / S' q j₀)
      atTop (𝓝 (F.coefficient i j₀)) := by
    refine (tendsto_linear_comb_div_leading (bg := fun _ => bg' i) (B := |bg' i|)
      (fun _ => le_rfl) (F.coefficient i) j₀ hzero (A'.diverges j₀)
      (fun l hl => A'.hierarchy j₀ l hl)).congr fun q => ?_
    rw [← hdep' q i hi]
  obtain ⟨_, hlow', _, _, _⟩ :=
    scale_bounds_of_log_div_tendsto (fun q => hpos' q i) (A'.diverges j₀) hc₀ hlim'
  rcases le_or_gt j₀ f with hj₀f | hfj₀
  · have hf_le_j₀ : ∀ᶠ q in atTop, S' q f ≤ S' q j₀ := by
      rcases eq_or_lt_of_le hj₀f with rfl | hlt
      · exact Eventually.of_forall fun _ => le_rfl
      · filter_upwards [(A'.hierarchy j₀ f hlt).eventually
          (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with q hq
        change S' q f / S' q j₀ < 1 at hq
        exact ((div_lt_one (hpos' q j₀)).1 hq).le
    have hupper : Tendsto (fun q => (2 / F.coefficient i j₀) * (Real.log (S' q f) / S' q f))
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_log_div_self_probe (A'.diverges f))
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [(A'.diverges f).eventually (eventually_ge_atTop (1 : ℝ)),
        (A'.diverges i).eventually (eventually_ge_atTop (1 : ℝ))] with q hqf hqi
      exact div_nonneg (Real.log_nonneg hqf) (Real.log_nonneg hqi)
    · filter_upwards [(A'.diverges f).eventually (eventually_gt_atTop (1 : ℝ)),
        hf_le_j₀, hlow'] with q hqf hfle hli
      have hpos_f : 0 < S' q f := by linarith
      have hlog_f_nonneg : 0 ≤ Real.log (S' q f) := Real.log_nonneg hqf.le
      have hden_ge : (F.coefficient i j₀ / 2) * S' q f ≤ Real.log (S' q i) := by
        calc (F.coefficient i j₀ / 2) * S' q f
            ≤ (F.coefficient i j₀ / 2) * S' q j₀ :=
              mul_le_mul_of_nonneg_left hfle (by positivity)
          _ ≤ Real.log (S' q i) := hli
      have hden_pos : 0 < (F.coefficient i j₀ / 2) * S' q f := by positivity
      calc Real.log (S' q f) / Real.log (S' q i)
          ≤ Real.log (S' q f) / ((F.coefficient i j₀ / 2) * S' q f) :=
            div_le_div_of_nonneg_left hlog_f_nonneg hden_pos hden_ge
        _ = (2 / F.coefficient i j₀) * (Real.log (S' q f) / S' q f) := by
            field_simp [hc₀.ne', hpos_f.ne']
  · have hlim_ref : Tendsto (fun q => Real.log (A_ref.scale q i) / A_ref.scale q j₀)
        atTop (𝓝 (F.coefficient i j₀)) := by
      refine (tendsto_linear_comb_div_leading (bg := fun q => A_ref.background q i)
        (B := B_ref) (fun q => hB_ref q i) (F.coefficient i) j₀ hzero
        (A_ref.diverges j₀) (fun l hl => A_ref.hierarchy j₀ l hl)).congr fun q => ?_
      rw [← A_ref.exact_dependency q i hi]
    obtain ⟨_, _, _, hle_exp2_ref, _⟩ :=
      scale_bounds_of_log_div_tendsto (fun q => A_ref.positive q i)
        (A_ref.diverges j₀) hc₀ hlim_ref
    have hsame_j₀f : SameHeight A_ref j₀ f := by
      refine ⟨⟨0, ?_⟩, ?_⟩
      · filter_upwards [(A_ref.hierarchy f j₀ hfj₀).eventually
          (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with q hq
        change A_ref.scale q j₀ / A_ref.scale q f < 1 at hq
        exact ((div_lt_one (A_ref.positive q f)).1 hq).le
      · obtain ⟨M, hM⟩ := hsame_ref.2
        refine ⟨M + 2, ?_⟩
        filter_upwards [hM, hle_exp2_ref] with q h1 h2
        calc A_ref.scale q f
            ≤ (Real.exp^[M]) (A_ref.scale q i) := h1
          _ ≤ (Real.exp^[M]) ((Real.exp^[2]) (A_ref.scale q j₀)) :=
              (exp_iter_strictMono M).monotone h2
          _ = (Real.exp^[M + 2]) (A_ref.scale q j₀) :=
              (Function.iterate_add_apply Real.exp M 2 _).symm
    have hj₀_free : j₀ ∈ Set.range F.freeNode := by
      by_contra hj₀_dep
      exact absurd hfj₀ (not_lt_of_gt (hA_ref.2 j₀ f hj₀_dep hf hsame_j₀f).1)
    have hrat_logs : Tendsto (fun q => Real.log (A_ref.scale q i) / Real.log (S' q i))
        atTop (𝓝 1) := by
      have hq_lim := hlim_ref.div hlim' hc₀.ne'
      rw [div_self hc₀.ne'] at hq_lim
      refine hq_lim.congr' ?_
      filter_upwards [(A'.diverges j₀).eventually (eventually_gt_atTop (0 : ℝ))] with q hq
      have heq : A_ref.scale q j₀ = S' q j₀ := (hfree_mem hj₀_free q).symm
      show (Real.log (A_ref.scale q i) / A_ref.scale q j₀) /
          (Real.log (S' q i) / S' q j₀) =
        Real.log (A_ref.scale q i) / Real.log (S' q i)
      rw [heq, div_div_div_cancel_right₀ hq.ne']
    have hprod := hrat_ref.mul hrat_logs
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [(A_ref.diverges i).eventually (eventually_gt_atTop (1 : ℝ))] with q hq
    have hlog_ne : Real.log (A_ref.scale q i) ≠ 0 := (Real.log_pos hq).ne'
    change (Real.log (A_ref.scale q f) / Real.log (A_ref.scale q i)) *
        (Real.log (A_ref.scale q i) / Real.log (S' q i)) =
      Real.log (S' q f) / Real.log (S' q i)
    rw [hfree_mem hf q, div_mul_div_cancel₀ hlog_ne]

private theorem exists_probeTargets_at (X : ChartDispersal A word array E)
    {W : PacketRequest m n k b} (t : Space n)
    (ht_ord : t ∈ X.core.ordinaryDomain)
    (ht_small : (fun j => (t j : ℂ)) ∈ W.ordinary.smaller) :
    ∃ T₀ : PacketTargets X.core W,
      ∀ q j, T₀.point q (Fin.castAdd k j) = t j := by
  have htC : t ∈ C.ordinaryDomain :=
    E.ball_inside (Metric.ball_subset_closedBall ht_ord)
  obtain ⟨q_free, hq_free⟩ := eventually_atTop.1 X.toFlagRawJet.reference_free
  let F_seq : ℕ → Space k := fun q l => C.reference (q + q_free) (Fin.natAdd n l)
  have hF_X : ∀ q, F_seq q ∈ X.freeDomain := fun q => hq_free (q + q_free) (by omega)
  have hF_C : ∀ q, F_seq q ∈ C.freeDomain := fun q => X.toFlagRawJet.freeDomain_inside (hF_X q)
  let point₀ : ℕ → Space (n + k) := fun q => Fin.append t (F_seq q)
  have hpoint₀_ord : ∀ q, (fun j => point₀ q (Fin.castAdd k j)) = t := by
    intro q; funext j; exact Fin.append_left t (F_seq q) j
  have hpoint₀_free : ∀ q, (fun l => point₀ q (Fin.natAdd n l)) = F_seq q := by
    intro q; funext l; exact Fin.append_right t (F_seq q) l
  have hpoint₀_adm : ∀ q, point₀ q ∈ X.core.realDomain := by
    intro q
    rw [X.core.real_domain_product]
    rw [hpoint₀_ord, hpoint₀_free]
    exact ⟨ht_ord, hF_X q⟩
  have hshift_mono : StrictMono (fun q : ℕ => q + q_free) :=
    fun _ _ h => Nat.add_lt_add_right h q_free
  let A_ref : FlagSequence F := subseqFlag C.flag (fun q => q + q_free) hshift_mono
  have hA_ref : Saturated A_ref := saturated_subseq C.flag_saturated hshift_mono
  have hB_ref : ∀ q i, |A_ref.background q i| ≤ C.backgroundBound := by
    intro q i
    change |C.flag.background (q + q_free) i| ≤ C.backgroundBound
    rw [C.reference_background (q + q_free)]
    have hnorm := C.background_bounded _ (C.reference_ordinary (q + q_free))
    have hi := norm_le_pi_norm (C.background (fun j => C.reference (q + q_free) (Fin.castAdd k j))) i
    rw [Real.norm_eq_abs] at hi
    exact hi.trans hnorm
  have href_decomp : ∀ q, C.reference (q + q_free) =
      Fin.append (fun j => C.reference (q + q_free) (Fin.castAdd k j)) (F_seq q) := by
    intro q
    funext r
    refine Fin.addCases (fun j => ?_) (fun l => ?_) r
    · rw [Fin.append_left]
    · rw [Fin.append_right]
  obtain ⟨A', hA'_sat, hA'_sc, hA'_bg⟩ := exists_recomputedFlag_saturated A_ref hA_ref
    C.backgroundBound hB_ref (fun q => C.scale (point₀ q)) (C.background t)
    (fun q i => C.positive t htC (F_seq q) (hF_C q) i)
    (fun q l => by
      change C.scale (Fin.append t (F_seq q)) (F.freeNode l) =
        C.flag.scale (q + q_free) (F.freeNode l)
      rw [C.free_identity t htC (F_seq q) (hF_C q) l, C.reference_scale (q + q_free),
        href_decomp q, C.free_identity _ (C.reference_ordinary (q + q_free)) (F_seq q) (hF_C q) l])
    (fun q i hi => C.dependency t htC (F_seq q) (hF_C q) i hi)
  refine ⟨{
    firstBand := X.core.firstBand
    firstBand_zero := X.core.firstBand_zero
    point := point₀
    point_admissible := hpoint₀_adm
    lift := fun q => X.core.realLift (point₀ q)
    lift_real := fun _ => rfl
    central := fun q => X.core.realCentral (point₀ q) (hpoint₀_adm q)
    logarithm := fun q i => X.core.realLogarithm (point₀ q) (hpoint₀_adm q) i
    background := fun q i => X.core.realBackground (point₀ q) (hpoint₀_adm q) i
    logarithm_real := fun q i => X.core.real_logarithm_values (point₀ q) (hpoint₀_adm q) i
    background_real := fun q i => X.core.real_background_values (point₀ q) (hpoint₀_adm q) i
    ordinary_range := fun q => by simp only [point₀, Fin.append_left]; exact ht_small
    flag := A'
    flag_saturated := hA'_sat
    flag_scale := fun q i => by
      rw [hA'_sc]
      exact X.core.realScale_identity (point₀ q) (hpoint₀_adm q) i
    flag_background := fun q i => by
      rw [hA'_bg]
      have h := X.core.realBackground_identity (point₀ q) (hpoint₀_adm q) i
      change C.background t i = (X.core.realBackground (point₀ q) (hpoint₀_adm q) i).value.re
      rw [h]
      change C.background t i = ((C.background (fun j => point₀ q (Fin.castAdd k j)) i : ℝ) : ℂ).re
      rw [Complex.ofReal_re, hpoint₀_ord] },
    fun q j => Fin.append_left t (F_seq q) j⟩

end ProbeTargets

section ProbeInterpolant

private def probeInterpolant {n : ℕ} (b x : Space n) (δ τ : ℝ) : ℂ → ComplexSpace n :=
  fun z j => (b j : ℂ) + ((x j - b j : ℝ) : ℂ) * Complex.exp (-(δ : ℂ) * (z - (τ : ℂ)))

private lemma probeInterpolant_anchor {n : ℕ} (b x : Space n) (δ τ : ℝ) :
    probeInterpolant b x δ τ (τ : ℂ) = fun j => (x j : ℂ) := by
  funext j
  simp [probeInterpolant]

private lemma probeInterpolant_real {n : ℕ} (b x : Space n) (δ τ u : ℝ) :
    probeInterpolant b x δ τ (u : ℂ) =
      fun j => ((b j + (x j - b j) * Real.exp (-δ * (u - τ)) : ℝ) : ℂ) := by
  funext j
  simp only [probeInterpolant, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_exp]
  congr 2
  push_cast
  ring

private lemma probeInterpolant_star {n : ℕ} (b x : Space n) (δ τ : ℝ) (z : ℂ) :
    probeInterpolant b x δ τ (star z) = fun j => star (probeInterpolant b x δ τ z j) := by
  funext j
  simp only [probeInterpolant, Complex.star_def, map_add, map_mul, map_sub, map_neg,
    Complex.conj_ofReal, ← Complex.exp_conj]

private theorem analyticAt_complex_exp_probe (z : ℂ) : AnalyticAt ℂ Complex.exp z := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ (fun k => ((k.factorial : ℂ)⁻¹))
  have hp : p.radius = ⊤ := by
    apply FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto
    · filter_upwards with k
      exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    · have hlim : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      convert hlim using 1
      funext k
      simp only [norm_inv, Complex.norm_natCast]
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp
  have hsum : p.sum = Complex.exp := by
    funext w
    have hw : w ∈ Metric.eball (0 : ℂ) p.radius := by simp [hp]
    have hs := (p.hasSum hw).tendsto_sum_nat
    have hs' : Tendsto (fun k : ℕ =>
        ∑ i ∈ Finset.range k, w ^ i / (i.factorial : ℂ)) atTop (𝓝 (p.sum w)) := by
      convert hs using 1
      funext k
      apply Finset.sum_congr rfl
      intro i _hi
      simp [p, smul_eq_mul, div_eq_mul_inv]
    have he : Tendsto (fun k : ℕ =>
        ∑ i ∈ Finset.range k, w ^ i / (i.factorial : ℂ)) atTop (𝓝 (Complex.exp w)) := by
      rw [Complex.exp]
      refine Metric.tendsto_atTop.mpr fun ε hε => ?_
      obtain ⟨N, hN⟩ := CauSeq.equiv_lim (Complex.exp' w) ε hε
      refine ⟨N, fun k hk => ?_⟩
      have hn : ‖(Complex.exp' w) k - (Complex.exp' w).lim‖ < ε := hN k hk
      simpa only [Complex.exp', dist_eq_norm] using hn
    exact tendsto_nhds_unique hs' he
  rw [← hsum]
  exact (p.hasFPowerSeriesOnBall (by simp [hp])).analyticAt_of_mem (by simp [hp])

private theorem analyticAt_probeInterpolant {n : ℕ} (b x : Space n) (δ τ : ℝ) (z : ℂ) :
    AnalyticAt ℂ (probeInterpolant b x δ τ) z := by
  apply analyticAt_pi_iff.mpr
  intro j
  change AnalyticAt ℂ (fun w : ℂ =>
    (b j : ℂ) + ((x j - b j : ℝ) : ℂ) * Complex.exp (-(δ : ℂ) * (w - (τ : ℂ)))) z
  have h : AnalyticAt ℂ (fun w : ℂ => -(δ : ℂ) * (w - (τ : ℂ))) z :=
    (analyticAt_const.neg).mul (analyticAt_id.sub analyticAt_const)
  exact analyticAt_const.add (analyticAt_const.mul ((analyticAt_complex_exp_probe _).comp h))

private lemma norm_probeExp_eq (δ τ : ℝ) (z : ℂ) :
    ‖Complex.exp (-(δ : ℂ) * (z - (τ : ℂ)))‖ = Real.exp (-δ * (z.re - τ)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

private lemma tendsto_probeExp_real {δ : ℝ} (hδ : 0 < δ) (τ : ℝ) :
    Tendsto (fun u : ℝ => Real.exp (-δ * (u - τ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => u - τ) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-τ) tendsto_id
  have h2 : Tendsto (fun u : ℝ => -(δ * (u - τ))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (h1.const_mul_atTop hδ)
  refine (Real.tendsto_exp_atBot.comp h2).congr fun u => ?_
  simp [neg_mul]

private theorem tendsto_probeInterpolant {n : ℕ} (b x : Space n) {δ : ℝ} (hδ : 0 < δ) (τ : ℝ) :
    Tendsto (fun u : ℝ => probeInterpolant b x δ τ (u : ℂ)) atTop (𝓝 (fun j => (b j : ℂ))) := by
  rw [tendsto_pi_nhds]
  intro j
  have hreal : Tendsto (fun u : ℝ => b j + (x j - b j) * Real.exp (-δ * (u - τ)))
      atTop (𝓝 (b j)) := by
    simpa using ((tendsto_probeExp_real hδ τ).const_mul (x j - b j)).const_add (b j)
  have hc := (Complex.continuous_ofReal.tendsto (b j)).comp hreal
  refine hc.congr fun u => ?_
  exact (congrFun (probeInterpolant_real b x δ τ u) j).symm

private theorem probeInterpolant_near {n : ℕ} (b x : Space n) {δ : ℝ} (hδ : 0 < δ) (τ : ℝ)
    (U : Set (ComplexSpace n)) (hU : IsOpen U) (hb : (fun j => (b j : ℂ)) ∈ U) :
    ∃ S : ℝ, ∀ z : ℂ, S < z.re → |z.im| < 1 → probeInterpolant b x δ τ z ∈ U := by
  rw [Metric.isOpen_iff] at hU
  obtain ⟨ε, hε, hball⟩ := hU _ hb
  have htend : Tendsto (fun t : ℝ => ‖x - b‖ * Real.exp (-δ * t)) atTop (𝓝 0) := by
    simpa [sub_zero] using (tendsto_probeExp_real hδ 0).const_mul ‖x - b‖
  obtain ⟨T, hT⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds hε))
  refine ⟨τ + max T 0, fun z hz _ => ?_⟩
  have hzT : T ≤ z.re - τ := by linarith [le_max_left T 0]
  have hnorm : ‖probeInterpolant b x δ τ z - (fun j => (b j : ℂ))‖ ≤
      ‖x - b‖ * Real.exp (-δ * (z.re - τ)) := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    change ‖probeInterpolant b x δ τ z j - (b j : ℂ)‖ ≤ _
    have hcomp : probeInterpolant b x δ τ z j - (b j : ℂ) =
        ((x j - b j : ℝ) : ℂ) * Complex.exp (-(δ : ℂ) * (z - (τ : ℂ))) := by
      simp [probeInterpolant]
    rw [hcomp, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_probeExp_eq]
    have h1 : |x j - b j| ≤ ‖x - b‖ := by
      simpa [Pi.sub_apply] using norm_le_pi_norm (x - b) j
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
  have hlt : ‖probeInterpolant b x δ τ z - (fun j => (b j : ℂ))‖ < ε :=
    lt_of_le_of_lt hnorm (hT (z.re - τ) hzT)
  exact hball (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))

private lemma probe_room_coefficient_bound {δ ρ B_eff τ : ℝ} {z : ℂ}
    (hδ : 0 < δ) (hδρ : δ ≤ ρ) (hρ1 : ρ ≤ 1) (_hB : 0 ≤ B_eff) (hδB : δ * B_eff ≤ ρ)
    (hzre : τ - B_eff ≤ z.re) (hzim : |z.im| ≤ 1) :
    ‖Complex.exp (-(δ : ℂ) * (z - (τ : ℂ)))‖ ≤ Real.exp ρ ∧
      ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧
        ‖Complex.exp (-(δ : ℂ) * (z - (τ : ℂ))) - (c : ℂ)‖ ≤
          (Real.exp ρ - 1) + 2 * Real.exp ρ * ρ := by
  let u : ℝ := -δ * (z.re - τ)
  let θ : ℝ := -δ * z.im
  let r : ℝ := Real.exp u
  let E_ρ : ℝ := Real.exp ρ
  have hzlow : -B_eff ≤ z.re - τ := by linarith
  have hu : u ≤ ρ := by
    have h1 : -δ * (z.re - τ) ≤ δ * B_eff := by nlinarith [hδ.le]
    exact h1.trans hδB
  have hrE : r ≤ E_ρ := Real.exp_le_exp.mpr hu
  have hρ0 : 0 ≤ ρ := (hδ.le).trans hδρ
  have hE1 : 1 ≤ E_ρ := Real.one_le_exp_iff.mpr hρ0
  have hrpos : 0 < r := Real.exp_pos _
  have hθ : |θ| ≤ δ := by
    dsimp [θ]
    rw [abs_mul, abs_neg, abs_of_pos hδ]
    calc δ * |z.im| ≤ δ * 1 := mul_le_mul_of_nonneg_left hzim hδ.le
      _ = δ := by ring
  let v : ℂ := (θ : ℂ) * Complex.I
  have hw : -(δ : ℂ) * (z - (τ : ℂ)) = (u : ℂ) + v := by
    apply Complex.ext <;> simp [u, v, θ, Complex.mul_re, Complex.mul_im]
  have hvnorm : ‖v‖ = |θ| := by simp [v]
  have hvsmall : ‖v‖ ≤ 1 := by
    rw [hvnorm]
    exact hθ.trans (hδρ.trans hρ1)
  have hphase : ‖Complex.exp v - 1‖ ≤ 2 * δ := by
    calc ‖Complex.exp v - 1‖ ≤ 2 * ‖v‖ := Complex.norm_exp_sub_one_le hvsmall
      _ ≤ 2 * δ := by rw [hvnorm]; linarith
  have hq : Complex.exp (-(δ : ℂ) * (z - (τ : ℂ))) = (r : ℂ) * Complex.exp v := by
    rw [hw, Complex.exp_add]
    simp [r, u, Complex.ofReal_exp]
  refine ⟨?_, min r 1, le_min hrpos.le zero_le_one, min_le_right _ _, ?_⟩
  · rw [norm_probeExp_eq]
    exact hrE
  · by_cases hr : r ≤ 1
    · have hf : (r : ℂ) * Complex.exp v - (r : ℂ) = (r : ℂ) * (Complex.exp v - 1) := by ring
      calc ‖Complex.exp (-(δ : ℂ) * (z - (τ : ℂ))) - ((min r 1 : ℝ) : ℂ)‖
          = ‖(r : ℂ) * (Complex.exp v - 1)‖ := by rw [min_eq_left hr, hq, hf]
        _ = r * ‖Complex.exp v - 1‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hrpos.le]
        _ ≤ r * (2 * δ) := mul_le_mul_of_nonneg_left hphase hrpos.le
        _ ≤ E_ρ * (2 * ρ) := mul_le_mul hrE (by linarith) (by positivity) (by positivity)
        _ ≤ (E_ρ - 1) + 2 * E_ρ * ρ := by linarith [hE1]
    · have h1r : 1 ≤ r := le_of_not_ge hr
      have hf : (r : ℂ) * Complex.exp v - (1 : ℂ) =
          (r : ℂ) * (Complex.exp v - 1) + ((r - 1 : ℝ) : ℂ) := by
        push_cast; ring
      calc ‖Complex.exp (-(δ : ℂ) * (z - (τ : ℂ))) - ((min r 1 : ℝ) : ℂ)‖
          = ‖(r : ℂ) * Complex.exp v - (1 : ℂ)‖ := by
              rw [min_eq_right h1r, hq, Complex.ofReal_one]
        _ = ‖(r : ℂ) * (Complex.exp v - 1) + ((r - 1 : ℝ) : ℂ)‖ := by rw [hf]
        _ ≤ ‖(r : ℂ) * (Complex.exp v - 1)‖ + ‖((r - 1 : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = r * ‖Complex.exp v - 1‖ + (r - 1) := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hrpos.le,
              Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h1r)]
        _ ≤ E_ρ * (2 * ρ) + (E_ρ - 1) := by
            refine add_le_add ?_ (sub_le_sub_right hrE 1)
            exact (mul_le_mul_of_nonneg_left hphase hrpos.le).trans
              (mul_le_mul hrE (by linarith) (by positivity) (by positivity))
        _ = (E_ρ - 1) + 2 * E_ρ * ρ := by ring

private theorem exists_probeInterpolant_compact {n : ℕ} {b : Space n}
    (room : OrdinaryRoom n b) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ K : Set (ComplexSpace n), IsCompact K ∧ K ⊆ room.larger ∧
      ∀ x : Space n, (fun j => (x j : ℂ)) ∈ room.smaller →
        ∀ δ τ B_eff : ℝ, 0 < δ → δ ≤ ρ → 0 ≤ B_eff → δ * B_eff ≤ ρ →
          ∀ z : ℂ, τ - B_eff ≤ z.re → |z.im| ≤ 1 →
            probeInterpolant b x δ τ z ∈ K := by
  let Cb : ComplexSpace n := fun j => (b j : ℂ)
  have hCb : Cb ∈ room.smaller := room.contains_germ
  have hcontSub : Continuous fun w : ComplexSpace n => w - Cb :=
    continuous_id.sub continuous_const
  obtain ⟨D, hD⟩ := room.compact_closure.exists_bound_of_continuousOn hcontSub.continuousOn
  have hD0 : 0 ≤ D := (norm_nonneg (Cb - Cb)).trans (hD Cb (subset_closure hCb))
  let cost : ℝ → ℝ := fun r => D * ((Real.exp r - 1) + 2 * Real.exp r * r)
  have hcost0 : cost 0 = 0 := by simp [cost]
  have hcostCont : ContinuousAt cost 0 := by dsimp [cost]; fun_prop
  have hcostEventually : {r : ℝ | cost r < room.slack} ∈ 𝓝 (0 : ℝ) :=
    hcostCont.eventually (Iio_mem_nhds (by rw [hcost0]; exact room.slack_positive))
  obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.mp hcostEventually
  let ρ : ℝ := min (ε / 2) 1
  have hρpos : 0 < ρ := lt_min (by positivity) zero_lt_one
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  have hcost : cost ρ < room.slack := by
    apply hεball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hρpos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let B_c : ℝ := (Real.exp ρ - 1) + 2 * Real.exp ρ * ρ
  have hBD : B_c * D < room.slack := by rw [mul_comm]; simpa [cost, B_c] using hcost
  have hBc0 : 0 ≤ B_c := by
    have h1 : 1 ≤ Real.exp ρ := Real.one_le_exp_iff.mpr hρpos.le
    dsimp [B_c]
    nlinarith [Real.exp_pos ρ, hρpos.le]
  let Ω : Set ℂ := Metric.closedBall (0 : ℂ) (Real.exp ρ) ∩
    ((fun p : ℝ × ℂ => (p.1 : ℂ) + p.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) B_c))
  have hΩcompact : IsCompact Ω := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have hT : IsCompact ((fun p : ℝ × ℂ => (p.1 : ℂ) + p.2) ''
          (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) B_c)) :=
        (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) B_c)).image
          ((Complex.continuous_ofReal.comp continuous_fst).add continuous_snd)
      exact Metric.isClosed_closedBall.inter hT.isClosed
    · exact Metric.isBounded_closedBall.subset inter_subset_left
  let Φ : ComplexSpace n × ℂ → ComplexSpace n :=
    fun p j => (b j : ℂ) + (p.1 j - (b j : ℂ)) * p.2
  have hΦcont : Continuous Φ := continuous_pi fun j =>
    continuous_const.add
      ((((continuous_apply j).comp continuous_fst).sub continuous_const).mul continuous_snd)
  let K : Set (ComplexSpace n) := Φ '' (closure room.smaller ×ˢ Ω)
  have hKcompact : IsCompact K := (room.compact_closure.prod hΩcompact).image hΦcont
  have hKsub : K ⊆ room.larger := by
    rintro v ⟨p, ⟨hP, -, ⟨⟨c, d⟩, ⟨hc, hd⟩, heq⟩⟩, rfl⟩
    have hdB : ‖d‖ ≤ B_c := by rwa [Metric.mem_closedBall, dist_zero_right] at hd
    have hy : Cb + c • (p.1 - Cb) ∈ closure room.smaller :=
      Convex.add_smul_sub_mem room.smaller_convex.closure (subset_closure hCb) hP hc
    have heqc : p.2 = (c : ℂ) + d := by simpa using heq.symm
    have hdecomp : Φ p = (Cb + c • (p.1 - Cb)) + d • (p.1 - Cb) := by
      funext j
      simp only [Φ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Cb]
      rw [heqc, Complex.real_smul]; ring
    have hdist : ‖Φ p - (Cb + c • (p.1 - Cb))‖ ≤ B_c * D := by
      rw [hdecomp, add_sub_cancel_left, norm_smul]
      exact mul_le_mul hdB (hD p.1 hP) (norm_nonneg _) hBc0
    refine room.slack_ball _ hy ?_
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt hdist hBD
  refine ⟨ρ, hρpos, hρ1, K, hKcompact, hKsub, ?_⟩
  intro x hx δ τ B_eff hδ hδρ hB hδB z hzre hzim
  obtain ⟨hwnorm, c, hc0, hc1, hcoef⟩ :=
    probe_room_coefficient_bound hδ hδρ hρ1 hB hδB hzre hzim
  let w : ℂ := Complex.exp (-(δ : ℂ) * (z - (τ : ℂ)))
  have hwΩ : w ∈ Ω := by
    refine ⟨by rwa [Metric.mem_closedBall, dist_zero_right],
      ⟨(c, w - (c : ℂ)), ⟨⟨hc0, hc1⟩, ?_⟩, by ring⟩⟩
    rwa [Metric.mem_closedBall, dist_zero_right]
  have hval : probeInterpolant b x δ τ z = Φ ((fun j => (x j : ℂ)), w) := by
    funext j; simp only [probeInterpolant, Φ, w]; push_cast; ring
  rw [hval]
  exact ⟨((fun j => (x j : ℂ)), w), ⟨subset_closure hx, hwΩ⟩, rfl⟩

private def probeRate (W : PacketRequest m n k b) : ℝ :=
  Classical.choose (exists_probeInterpolant_compact (b := b) W.ordinary)

private theorem probeRate_compact (W : PacketRequest m n k b) :
    0 < probeRate W ∧ probeRate W ≤ 1 ∧
      ∃ K : Set (ComplexSpace n), IsCompact K ∧ K ⊆ W.ordinary.larger ∧
        ∀ x : Space n, (fun j => (x j : ℂ)) ∈ W.ordinary.smaller →
          ∀ δ τ B_eff : ℝ, 0 < δ → δ ≤ probeRate W → 0 ≤ B_eff → δ * B_eff ≤ probeRate W →
            ∀ z : ℂ, τ - B_eff ≤ z.re → |z.im| ≤ 1 →
              probeInterpolant b x δ τ z ∈ K :=
  Classical.choose_spec (exists_probeInterpolant_compact (b := b) W.ordinary)

private lemma realJet_succ_probe (r : ℕ) (f : ℝ → ℂ) :
    realJet (r + 1) f = deriv (realJet r f) := by
  rw [realJet, realJet, Function.iterate_succ_apply']

private lemma hasDerivAt_ofReal_probe {f : ℝ → ℝ} {f' u : ℝ} (hf : HasDerivAt f f' u) :
    HasDerivAt (fun v : ℝ => (f v : ℂ)) (f' : ℂ) u := by
  have h := (Complex.ofRealCLM.hasFDerivAt.comp u
    (hasDerivAt_iff_hasFDerivAt.mp hf)).hasDerivAt
  simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    Function.comp_def, Complex.ofRealCLM_apply] using h

private lemma hasDerivAt_real_probeExp (δ τ u : ℝ) :
    HasDerivAt (fun v : ℝ => Real.exp (-δ * (v - τ))) (-δ * Real.exp (-δ * (u - τ))) u := by
  have hsub : HasDerivAt (fun v : ℝ => v - τ) (1 - 0) u :=
    (hasDerivAt_id u).sub (hasDerivAt_const u τ)
  have hlin : HasDerivAt (fun v : ℝ => -δ * (v - τ)) (0 * (u - τ) + (-δ) * (1 - 0)) u :=
    (hasDerivAt_const u (-δ)).mul hsub
  exact hlin.exp.congr_deriv (by ring)

private lemma realJet_probeRef (b₀ d δ τ : ℝ) (r : ℕ) :
    ∀ u : ℝ, realJet (r + 1) (fun v : ℝ => ((b₀ + d * Real.exp (-δ * (v - τ)) : ℝ) : ℂ)) u =
      ((d * (-δ) ^ (r + 1) * Real.exp (-δ * (u - τ)) : ℝ) : ℂ) := by
  induction r with
  | zero =>
    intro u
    rw [realJet_succ_probe, show realJet 0 _ = _ from rfl]
    have hreal : HasDerivAt (fun v : ℝ => b₀ + d * Real.exp (-δ * (v - τ)))
        (d * (-δ) ^ 1 * Real.exp (-δ * (u - τ))) u :=
      ((hasDerivAt_const u b₀).add
        ((hasDerivAt_const u d).mul (hasDerivAt_real_probeExp δ τ u))).congr_deriv (by ring)
    exact (hasDerivAt_ofReal_probe hreal).deriv
  | succ r ih =>
    intro u
    rw [realJet_succ_probe, funext ih]
    have hreal : HasDerivAt (fun v : ℝ => d * (-δ) ^ (r + 1) * Real.exp (-δ * (v - τ)))
        (d * (-δ) ^ (r + 1 + 1) * Real.exp (-δ * (u - τ))) u :=
      ((hasDerivAt_const u (d * (-δ) ^ (r + 1))).mul
        (hasDerivAt_real_probeExp δ τ u)).congr_deriv (by ring)
    exact (hasDerivAt_ofReal_probe hreal).deriv

private theorem exists_probeInterpolant_test_at {n : ℕ} (b x : Space n) {δ : ℝ} (hδ : 0 < δ)
    (τ : ℝ) (N : ℕ) (S : ℝ) :
    ∃ O : OrdinaryTest n b N, O.value = probeInterpolant b x δ τ ∧ O.start = S ∧
      O.halfWidth = 1 ∧ O.domain = {z | S < z.re ∧ |z.im| < 1} ∧
      O.real_reference = fun u j => b j + (x j - b j) * Real.exp (-δ * (u - τ)) := by
  have hre : IsOpen {z : ℂ | S < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have him : IsOpen {z : ℂ | |z.im| < 1} := isOpen_lt (by fun_prop) continuous_const
  refine ⟨{ domain := {z | S < z.re ∧ |z.im| < 1}
            domain_open := hre.inter him
            value := probeInterpolant b x δ τ
            holomorphic := fun z _ => analyticAt_probeInterpolant b x δ τ z
            real_symmetric := fun z _ _ => probeInterpolant_star b x δ τ z
            start := S
            halfWidth := 1
            halfWidth_positive := one_pos
            forward_domain := fun _ h₁ h₂ => ⟨h₁, h₂⟩
            real_reference := fun u j => b j + (x j - b j) * Real.exp (-δ * (u - τ))
            real_agreement := fun u _ => probeInterpolant_real b x δ τ u
            return_to_germ := tendsto_probeInterpolant b x hδ τ
            slow_jets := by
              intro j r hr _
              obtain ⟨m', rfl⟩ : ∃ m', r = m' + 1 := ⟨r - 1, by omega⟩
              rw [funext (realJet_probeRef (b j) (x j - b j) δ τ m')]
              have h1 := (tendsto_probeExp_real hδ τ).const_mul
                ((x j - b j) * (-δ) ^ (m' + 1))
              rw [mul_zero] at h1
              have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
              rw [Complex.ofReal_zero] at h2
              exact h2 },
    rfl, rfl, rfl, rfl, rfl⟩

private theorem probeJet_bounds {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (Kb : ℝ) :
    ∃ (μ : VanishingModulus) (Mj : ℝ), 0 < Mj ∧
      ∀ (b₀ d τ δ : ℝ), 0 < δ → δ ≤ ρ / (1 + |τ|) → |b₀| ≤ Kb → |d| ≤ Kb →
        ∀ (r : ℕ) (u : ℝ), -δ * (u - τ) ≤ 1 →
          ‖realJet r (fun v : ℝ => ((b₀ + d * Real.exp (-δ * (v - τ)) : ℝ) : ℂ)) u‖ ≤ Mj ∧
            (0 < r →
              ‖realJet r (fun v : ℝ => ((b₀ + d * Real.exp (-δ * (v - τ)) : ℝ) : ℂ)) u‖ ≤
                μ.value u) := by
  let K_pos : ℝ := max Kb 0
  have hK0 : 0 ≤ K_pos := le_max_right Kb 0
  let C₁ : ℝ := (K_pos + 1) * (2 * ρ * Real.exp 1 + 2)
  have hC₁ : 0 < C₁ := by positivity
  let Mj : ℝ := (K_pos + 1) * (2 * Real.exp 1 + 2)
  have hMj : 0 < Mj := by positivity
  let μ : VanishingModulus :=
    { value := fun u => C₁ / (1 + max u 0)
      nonnegative := fun u => div_nonneg hC₁.le (by positivity)
      tends_zero := by
        have h1 : Tendsto (fun u : ℝ => 1 + max u 0) atTop atTop := by
          refine tendsto_atTop_mono (fun u => ?_) tendsto_id
          dsimp only [id]
          linarith [le_max_left u 0]
        simpa using tendsto_const_nhds.div_atTop h1 }
  refine ⟨μ, Mj, hMj, fun b₀ d τ δ hδ hδ_tau hb₀ hd r u hexp_arg => ?_⟩
  have hb₀K : |b₀| ≤ K_pos := hb₀.trans (le_max_left Kb 0)
  have hdK : |d| ≤ K_pos := hd.trans (le_max_left Kb 0)
  have htau_den : 1 ≤ 1 + |τ| := by linarith [abs_nonneg τ]
  have hδ_ρ : δ ≤ ρ := hδ_tau.trans (div_le_self hρ0.le htau_den)
  have hδ1 : δ ≤ 1 := hδ_ρ.trans hρ1
  have hexp_le : Real.exp (-δ * (u - τ)) ≤ Real.exp 1 := Real.exp_le_exp.2 hexp_arg
  cases r with
  | zero =>
    refine ⟨?_, fun h => (lt_irrefl 0 h).elim⟩
    show ‖((b₀ + d * Real.exp (-δ * (u - τ)) : ℝ) : ℂ)‖ ≤ Mj
    rw [Complex.norm_real, Real.norm_eq_abs]
    calc |b₀ + d * Real.exp (-δ * (u - τ))|
        ≤ |b₀| + |d * Real.exp (-δ * (u - τ))| := abs_add_le _ _
      _ = |b₀| + |d| * Real.exp (-δ * (u - τ)) := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ K_pos + K_pos * Real.exp 1 :=
          add_le_add hb₀K (mul_le_mul hdK hexp_le (Real.exp_nonneg _) hK0)
      _ ≤ Mj := by dsimp [Mj]; nlinarith [Real.exp_pos 1, hK0]
  | succ m' =>
    rw [realJet_probeRef b₀ d δ τ m' u, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_pow, abs_neg, abs_of_pos hδ, abs_of_pos (Real.exp_pos _)]
    have hpow_le : δ ^ (m' + 1) ≤ δ := pow_le_of_le_one hδ.le hδ1 (Nat.succ_ne_zero m')
    have hterm_le : |d| * δ ^ (m' + 1) * Real.exp (-δ * (u - τ)) ≤
        K_pos * (δ * Real.exp (-δ * (u - τ))) := by
      have h1 : |d| * δ ^ (m' + 1) ≤ K_pos * δ :=
        mul_le_mul hdK hpow_le (by positivity) hK0
      calc |d| * δ ^ (m' + 1) * Real.exp (-δ * (u - τ))
          ≤ (K_pos * δ) * Real.exp (-δ * (u - τ)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
        _ = K_pos * (δ * Real.exp (-δ * (u - τ))) := by ring
    refine ⟨?_, fun _ => ?_⟩
    · calc |d| * δ ^ (m' + 1) * Real.exp (-δ * (u - τ))
          ≤ K_pos * (δ * Real.exp (-δ * (u - τ))) := hterm_le
        _ ≤ K_pos * (1 * Real.exp 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hδ1 hexp_le (Real.exp_nonneg _) zero_le_one) hK0
        _ ≤ Mj := by dsimp [Mj]; nlinarith [Real.exp_pos 1, hK0]
    · have hkey : δ * Real.exp (-δ * (u - τ)) ≤
          (2 * ρ * Real.exp 1 + 2) / (1 + max u 0) := by
        rcases le_or_gt u 1 with hu1 | hu1
        · have hmax : 1 + max u 0 ≤ 2 := by
            have : max u 0 ≤ 1 := max_le hu1 zero_le_one
            linarith
          have hden_pos : 0 < 1 + max u 0 := by positivity
          calc δ * Real.exp (-δ * (u - τ))
              ≤ ρ * Real.exp 1 := mul_le_mul hδ_ρ hexp_le (Real.exp_nonneg _) hρ0.le
            _ = (2 * ρ * Real.exp 1) / 2 := by ring
            _ ≤ (2 * ρ * Real.exp 1 + 2) / 2 := by linarith
            _ ≤ (2 * ρ * Real.exp 1 + 2) / (1 + max u 0) :=
                div_le_div_of_nonneg_left (by positivity) hden_pos hmax
        · have hmax_eq : 1 + max u 0 = 1 + u := by rw [max_eq_left (by linarith : 0 ≤ u)]
          rw [hmax_eq]
          have h1u_pos : 0 < 1 + u := by linarith
          rcases le_or_gt ((1 + u) / 2) (u - τ) with hgap | hgap
          · have hut_pos : 0 < u - τ := by linarith
            have hexp_pos_arg : δ * (u - τ) ≤ Real.exp (δ * (u - τ)) := by
              linarith [Real.add_one_le_exp (δ * (u - τ))]
            have hprod1 : (δ * (u - τ)) * Real.exp (-δ * (u - τ)) ≤ 1 := by
              calc (δ * (u - τ)) * Real.exp (-δ * (u - τ))
                  ≤ Real.exp (δ * (u - τ)) * Real.exp (-δ * (u - τ)) :=
                    mul_le_mul_of_nonneg_right hexp_pos_arg (Real.exp_nonneg _)
                _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
            have hdiv_ut : δ * Real.exp (-δ * (u - τ)) ≤ 1 / (u - τ) := by
              rw [le_div_iff₀ hut_pos]
              linarith
            calc δ * Real.exp (-δ * (u - τ))
                ≤ 1 / (u - τ) := hdiv_ut
              _ ≤ 1 / ((1 + u) / 2) :=
                  div_le_div_of_nonneg_left zero_le_one (by positivity) hgap
              _ = 2 / (1 + u) := by field_simp [h1u_pos.ne']
              _ ≤ (2 * ρ * Real.exp 1 + 2) / (1 + u) :=
                  div_le_div_of_nonneg_right
                    (by have := Real.exp_pos 1; nlinarith : 2 ≤ 2 * ρ * Real.exp 1 + 2)
                    h1u_pos.le
          · have htau_pos : (u - 1) / 2 < τ := by linarith
            have htau_abs : (1 + u) / 2 < 1 + |τ| := by
              have : 0 < τ := by linarith
              rw [abs_of_pos this]
              linarith
            have hδ_le_u : δ ≤ (2 * ρ) / (1 + u) := by
              calc δ ≤ ρ / (1 + |τ|) := hδ_tau
                _ ≤ ρ / ((1 + u) / 2) :=
                    div_le_div_of_nonneg_left hρ0.le (by positivity) htau_abs.le
                _ = (2 * ρ) / (1 + u) := by field_simp [h1u_pos.ne']
            calc δ * Real.exp (-δ * (u - τ))
                ≤ ((2 * ρ) / (1 + u)) * Real.exp 1 :=
                  mul_le_mul hδ_le_u hexp_le (Real.exp_nonneg _) (by positivity)
              _ = (2 * ρ * Real.exp 1) / (1 + u) := by ring
              _ ≤ (2 * ρ * Real.exp 1 + 2) / (1 + u) :=
                  div_le_div_of_nonneg_right (by linarith) h1u_pos.le
      calc |d| * δ ^ (m' + 1) * Real.exp (-δ * (u - τ))
          ≤ K_pos * (δ * Real.exp (-δ * (u - τ))) := hterm_le
        _ ≤ (K_pos + 1) * ((2 * ρ * Real.exp 1 + 2) / (1 + max u 0)) :=
            mul_le_mul (by linarith) hkey (by positivity) (by positivity)
        _ = μ.value u := by dsimp [μ, C₁]; ring

end ProbeInterpolant

section ProbeFamily

/-- Target parameter `anchor + q` at which the `q`-th probe path hits its target scales. -/
private def probeCenter {A' : FlagSequence F} {B : ℝ} (X₀ : ExplicitFlagPaths A' B) (q : ℕ) : ℝ :=
  (X₀.path q).anchor + (q : ℝ)

/-- Exponential decay rate of the `q`-th probe ordinary interpolant, scaled so that both
`1 + |anchor + q|` and `(seedBackstep W + 2 + q) ^ 2` are absorbed. -/
private def probeMemberRate (W : PacketRequest m n k b) {A' : FlagSequence F} {B : ℝ}
    (X₀ : ExplicitFlagPaths A' B) (q : ℕ) : ℝ :=
  probeRate W / (1 + |probeCenter X₀ q| + (seedBackstep W + 2 + (q : ℝ)) ^ 2)

private lemma probeMemberRate_denom_pos (W : PacketRequest m n k b) {A' : FlagSequence F} {B : ℝ}
    (X₀ : ExplicitFlagPaths A' B) (q : ℕ) :
    0 < 1 + |probeCenter X₀ q| + (seedBackstep W + 2 + (q : ℝ)) ^ 2 := by
  have h1 : 0 ≤ |probeCenter X₀ q| := abs_nonneg _
  have h2 : 0 ≤ (seedBackstep W + 2 + (q : ℝ)) ^ 2 := sq_nonneg _
  linarith

private theorem probeMemberRate_pos (W : PacketRequest m n k b) {A' : FlagSequence F} {B : ℝ}
    (X₀ : ExplicitFlagPaths A' B) (q : ℕ) :
    0 < probeMemberRate W X₀ q :=
  div_pos (probeRate_compact W).1 (probeMemberRate_denom_pos W X₀ q)

private theorem probeMemberRate_le (W : PacketRequest m n k b) {A' : FlagSequence F} {B : ℝ}
    (X₀ : ExplicitFlagPaths A' B) (q : ℕ) :
    probeMemberRate W X₀ q ≤ probeRate W :=
  div_le_self (probeRate_compact W).1.le
    (by
      have h1 : 0 ≤ |probeCenter X₀ q| := abs_nonneg _
      have h2 : 0 ≤ (seedBackstep W + 2 + (q : ℝ)) ^ 2 := sq_nonneg _
      linarith)

private theorem probeMemberRate_le_tau (W : PacketRequest m n k b) {A' : FlagSequence F} {B : ℝ}
    (X₀ : ExplicitFlagPaths A' B) (q : ℕ) :
    probeMemberRate W X₀ q ≤ probeRate W / (1 + |probeCenter X₀ q|) :=
  div_le_div_of_nonneg_left (probeRate_compact W).1.le
    (by have := abs_nonneg (probeCenter X₀ q); linarith)
    (by have := sq_nonneg (seedBackstep W + 2 + (q : ℝ)); linarith)

private theorem probeMemberRate_le_sq (W : PacketRequest m n k b) {A' : FlagSequence F} {B : ℝ}
    (X₀ : ExplicitFlagPaths A' B) (q : ℕ) :
    probeMemberRate W X₀ q ≤ probeRate W / ((q : ℝ) + 1) ^ 2 := by
  have hB : 0 < seedBackstep W := seedBackstep_pos W
  have hq : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
  have hbase : (q : ℝ) + 1 ≤ seedBackstep W + 2 + (q : ℝ) := by linarith
  have hsq : ((q : ℝ) + 1) ^ 2 ≤ (seedBackstep W + 2 + (q : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hbase 2
  exact div_le_div_of_nonneg_left (probeRate_compact W).1.le (by positivity)
    (by have := abs_nonneg (probeCenter X₀ q); linarith)

private theorem probeMemberRate_mul_backstep_le (W : PacketRequest m n k b)
    {A' : FlagSequence F} {B : ℝ} (X₀ : ExplicitFlagPaths A' B) (q : ℕ) :
    probeMemberRate W X₀ q * (seedBackstep W + 2 + (q : ℝ)) ≤ probeRate W := by
  have hB : 0 < seedBackstep W := seedBackstep_pos W
  have hq : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
  set M : ℝ := seedBackstep W + 2 + (q : ℝ)
  have hM1 : 1 ≤ M := by dsimp [M]; linarith
  have hM_le_sq : M ≤ M ^ 2 := by nlinarith
  have hM_le_den : M ≤ 1 + |probeCenter X₀ q| + M ^ 2 := by
    have := abs_nonneg (probeCenter X₀ q)
    linarith
  have hden_pos : 0 < 1 + |probeCenter X₀ q| + M ^ 2 := probeMemberRate_denom_pos W X₀ q
  unfold probeMemberRate
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  exact mul_le_mul_of_nonneg_left hM_le_den (probeRate_compact W).1.le

/-- The probe ordinary interpolant of the `q`-th path: centred at `anchor + q` through the
ordinary part of `T.point (σ₀ q)` with rate `probeMemberRate W X₀ q`. -/
private def probeOrdinary {Tag : Type} {Cr : PacketCore Tag F n b} {W : PacketRequest m n k b}
    (T : PacketTargets Cr W) (σ₀ : ℕ → ℕ) {A' : FlagSequence F} {B : ℝ}
    (X₀ : ExplicitFlagPaths A' B) (q : ℕ) : ℂ → ComplexSpace n :=
  probeInterpolant b (fun j => T.point (σ₀ q) (Fin.castAdd k j))
    (probeMemberRate W X₀ q) (probeCenter X₀ q)

/-- Chart paths along the probe ordinary interpolants on `X₀`. -/
private def ProbeChartPaths (X : ChartDispersal A word array E) (R : PacketRequest m n k b)
    (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working))
    (P : ℕ → FreePath F) : Prop :=
  ∀ q, (P q).domain = (X₀.path q).domain ∧
    (P q).start < (X₀.path q).anchor - seedBackstep (X.plan R).working ∧
    (P q).anchor = (X₀.path q).anchor ∧
    (P q).freeLog = (X₀.path q).freeLog ∧
    (P q).uncappedAnchor = (X₀.path q).uncappedAnchor ∧
    (P q).smallestNode = (X₀.path q).smallestNode ∧
    ∀ u, (P q).start < u → ∀ l,
      ((P q).referenceBackground u l : ℂ) = E.background (probeOrdinary T σ₀ X₀ q u) l

private theorem exists_probeChartPaths (X : ChartDispersal A word array E)
    (R : PacketRequest m n k b) (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working)) :
    ∃ P, ProbeChartPaths X R T σ₀ X₀ P := by
  classical
  obtain ⟨_, _, K_c, _, hKL, hKv⟩ := probeRate_compact (X.plan R).working
  have hq : ∀ q, ∃ P : FreePath F, P.domain = (X₀.path q).domain ∧
      P.start < (X₀.path q).anchor - seedBackstep (X.plan R).working ∧
      P.anchor = (X₀.path q).anchor ∧
      P.freeLog = (X₀.path q).freeLog ∧
      P.uncappedAnchor = (X₀.path q).uncappedAnchor ∧
      P.smallestNode = (X₀.path q).smallestNode ∧
      ∀ u, P.start < u → ∀ l,
        (P.referenceBackground u l : ℂ) = E.background (probeOrdinary T σ₀ X₀ q u) l := by
    intro q
    set P₀ := X₀.path q
    have hB0 : 0 < seedBackstep (X.plan R).working := seedBackstep_pos (X.plan R).working
    set c := P₀.anchor - seedBackstep (X.plan R).working - 1
    set s := max P₀.start (P₀.anchor - seedBackstep (X.plan R).working - 1 / 2)
    have hback : P₀.start < P₀.anchor - seedBackstep (X.plan R).working := X₀.backstep q
    have hcs : c < s := lt_of_lt_of_le (by dsimp [c]; linarith) (le_max_right _ _)
    have hsB : s < P₀.anchor - seedBackstep (X.plan R).working := max_lt hback (by linarith)
    have hsa : s < P₀.anchor := by linarith
    set x : Space n := fun j => T.point (σ₀ q) (Fin.castAdd k j)
    set δ := probeMemberRate (X.plan R).working X₀ q
    set τ := probeCenter X₀ q
    have hδpos : 0 < δ := probeMemberRate_pos (X.plan R).working X₀ q
    have hδle : δ ≤ probeRate (X.plan R).working := probeMemberRate_le (X.plan R).working X₀ q
    have hδB : δ * (seedBackstep (X.plan R).working + 2 + (q : ℝ)) ≤
        probeRate (X.plan R).working :=
      probeMemberRate_mul_backstep_le (X.plan R).working X₀ q
    have hBeff0 : 0 ≤ seedBackstep (X.plan R).working + 2 + (q : ℝ) := by
      have := Nat.cast_nonneg (α := ℝ) q; linarith
    have hxs : (fun j => (x j : ℂ)) ∈ (X.plan R).working.ordinary.smaller :=
      T.ordinary_range (σ₀ q)
    have hfq : probeOrdinary T σ₀ X₀ q = probeInterpolant b x δ τ := rfl
    have hlarger : ∀ u : ℝ, c < u →
        probeOrdinary T σ₀ X₀ q u ∈ (X.plan R).working.ordinary.larger := by
      intro u hcu
      rw [hfq]
      refine hKL (hKv x hxs δ τ (seedBackstep (X.plan R).working + 2 + (q : ℝ))
        hδpos hδle hBeff0 hδB (u : ℂ) ?_ (by simp))
      rw [Complex.ofReal_re]
      have hcu' : (X₀.path q).anchor - seedBackstep (X.plan R).working - 1 < u := hcu
      have hτ : τ = (X₀.path q).anchor + (q : ℝ) := rfl
      linarith
    obtain ⟨P, h1, h2, h3, h4, h5, h6, h7⟩ :=
      exists_chartPath_of_Ioi_probe E P₀ (probeOrdinary T σ₀ X₀ q) hcs (le_max_left _ _) hsa
        (fun u hcu => ⟨X.ordinary_chart R (hlarger u hcu), by
          rw [hfq]; exact analyticAt_probeInterpolant b x δ τ u⟩)
        (fun u hsu l => by
          have hcu : c < u := lt_trans hcs hsu
          have hreal := probeInterpolant_real b x δ τ u
          set t : Space n := fun j => b j + (x j - b j) * Real.exp (-δ * (u - τ))
          have hct : probeOrdinary T σ₀ X₀ q u = fun j => (t j : ℂ) := by rw [hfq, hreal]
          have hball := X.ordinary_room R t (by rw [← hct]; exact hlarger u hcu)
          have := E.real_agreement t hball l
          rw [hct]
          change (E.background (complexify t) l).im = 0
          rw [this, Complex.ofReal_im])
    exact ⟨P, h1, h2 ▸ hsB, h3, h4, h5, h6, fun u hu => h7 u (h2 ▸ hu)⟩
  choose P hP using hq
  exact ⟨P, hP⟩

private theorem probe_controlledBackgrounds (X : ChartDispersal A word array E)
    (R : PacketRequest m n k b) (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working))
    (P : ℕ → FreePath F) (hP : ProbeChartPaths X R T σ₀ X₀ P) (J : ℕ) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∀ (q : ℕ) (l : Fin m) (D : Set ℂ), IsOpen D →
      D ⊆ {z | (P q).anchor - seedBackstep (X.plan R).working < z.re ∧ |z.im| < 1 / 2} →
      ∃ c : ControlledBackground J, c.domain = D ∧
        c.value = (fun z => E.background (probeOrdinary T σ₀ X₀ q z) l) ∧
        c.reference = (fun u => ((P q).referenceBackground u l : ℂ)) ∧ c.constant ≤ Cst := by
  obtain ⟨_, _, K_c, hK, hKL, hKv⟩ := probeRate_compact (X.plan R).working
  obtain ⟨Cst, hC, hCst⟩ := controlledBackground_of_compact E hK
    (hKL.trans (X.ordinary_chart R)) J
  refine ⟨Cst, hC, fun q l D hD hDs => ?_⟩
  obtain ⟨_, hstart, hanchor, -, -, -, hbg⟩ := hP q
  have hB0 : 0 < seedBackstep (X.plan R).working := seedBackstep_pos (X.plan R).working
  have hBeff0 : 0 ≤ seedBackstep (X.plan R).working + 2 + (q : ℝ) := by
    have := Nat.cast_nonneg (α := ℝ) q; linarith
  have hδ : 0 < probeMemberRate (X.plan R).working X₀ q :=
    probeMemberRate_pos (X.plan R).working X₀ q
  have hδle : probeMemberRate (X.plan R).working X₀ q ≤ probeRate (X.plan R).working :=
    probeMemberRate_le (X.plan R).working X₀ q
  have hδB : probeMemberRate (X.plan R).working X₀ q *
      (seedBackstep (X.plan R).working + 2 + (q : ℝ)) ≤ probeRate (X.plan R).working :=
    probeMemberRate_mul_backstep_le (X.plan R).working X₀ q
  refine hCst (probeOrdinary T σ₀ X₀ q) ((P q).anchor - seedBackstep (X.plan R).working)
    (fun u => ((P q).referenceBackground u l : ℂ)) l D
    (fun z => analyticAt_probeInterpolant b _ _ _ z) (fun z hzre him => ?_) hD hDs ?_ ?_
  · refine hKv _ (T.ordinary_range _) _ _ (seedBackstep (X.plan R).working + 2 + (q : ℝ))
      hδ hδle hBeff0 hδB z ?_ him
    rw [hanchor] at hzre
    dsimp [probeCenter]
    linarith
  · have h1 : ContDiff ℝ (J + 1) (fun u => (P q).referenceBackground u l) :=
      ((contDiff_apply ℝ ℝ l).comp (P q).referenceBackground_smooth).of_le (by exact_mod_cast le_top)
    exact Complex.ofRealCLM.contDiff.comp h1
  · intro w hw
    show ((P q).referenceBackground w l : ℂ) = E.background (probeOrdinary T σ₀ X₀ q w) l
    exact hbg w (by linarith) l

private theorem probe_ranges_domain (X : ChartDispersal A word array E)
    (R : PacketRequest m n k b) (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working))
    (hX₀_dom : ∀ q, (X₀.path q).domain = {z : ℂ | (X₀.path q).start < z.re})
    (P : ℕ → FreePath F) (hP : ProbeChartPaths X R T σ₀ X₀ P)
    (q : ℕ) (j : Fin m) (width : ℝ) :
    angularRange (P q) j width ((P q).anchor - seedBackstep (X.plan R).working) ⊆
      (P q).domain := by
  obtain ⟨hdom, -, hanchor, -⟩ := hP q
  intro z hz
  rw [hdom, hX₀_dom q]
  refine lt_trans ?_ hz.1
  have h1 := X₀.backstep q
  rw [hanchor]
  linarith

private theorem exists_probeFirst (X : ChartDispersal A word array E)
    (R : PacketRequest m n k b) (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (hA' : Saturated A')
    (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working))
    (hX₀_dom : ∀ q, (X₀.path q).domain = {z : ℂ | (X₀.path q).start < z.re})
    (P : ℕ → FreePath F) (hP : ProbeChartPaths X R T σ₀ X₀ P) :
    ∃ q₀ : ℕ, ∀ q, q₀ ≤ q → ∀ j : Fin m,
      angularRange (P q) j 4 ((P q).anchor - seedBackstep (X.plan R).working) ⊆
        {z | |z.im| < 1 / 2} := by
  obtain ⟨Cst, hC, hCst⟩ := probe_controlledBackgrounds X R T σ₀ X₀ P hP 1
  have hjet : ∀ q (l : Fin m) (r : ℕ), r ≤ 2 → ∀ u : ℝ,
      (P q).anchor - seedBackstep (X.plan R).working < u →
      ‖realJet r (fun t => ((P q).referenceBackground t l : ℂ)) u‖ ≤ Cst := by
    intro q l r hr u hu
    have hDo : IsOpen {z : ℂ |
        (P q).anchor - seedBackstep (X.plan R).working < z.re ∧ |z.im| < 1 / 2} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
    obtain ⟨c, hcd, -, hcr, hcC⟩ := hCst q l _ hDo subset_rfl
    have hmem : (u : ℂ) ∈ c.domain := by
      rw [hcd]; exact ⟨by simpa using hu, by simp⟩
    have h := c.realJetBound_at_real r hr u hmem
    rw [hcr] at h
    exact h.trans hcC
  have hdom : ∀ q,
      {z : ℂ | (P q).anchor - seedBackstep (X.plan R).working < z.re} ⊆ (P q).domain := by
    intro q z hz
    obtain ⟨hd, -, ha, -⟩ := hP q
    rw [hd, hX₀_dom q]
    refine lt_trans ?_ (show (P q).anchor - seedBackstep (X.plan R).working < z.re from hz)
    have h1 := X₀.backstep q
    rw [ha]
    linarith
  obtain ⟨q₀, hq₀⟩ := exists_rate_tail hA' X₀ P
    (fun q => (hP q).2.2.2.1) (fun q => (hP q).2.2.1) (fun q => (hP q).2.2.2.2.1)
    (fun q => by rw [(hP q).2.2.1]; exact (hP q).2.1) hdom Cst hC hjet 8
  refine ⟨q₀, fun q hq j z hz => ?_⟩
  have h8 := hq₀ q hq j z.re hz.1
  have hlt := hz.2
  have hle : 4 / (P q).rate j z.re ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  show |z.im| < 1 / 2
  linarith

private def probeFirst (X : ChartDispersal A word array E)
    (R : PacketRequest m n k b) (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (hA' : Saturated A')
    (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working))
    (hX₀_dom : ∀ q, (X₀.path q).domain = {z : ℂ | (X₀.path q).start < z.re})
    (P : ℕ → FreePath F) (hP : ProbeChartPaths X R T σ₀ X₀ P) : ℕ :=
  Classical.choose (exists_probeFirst X R T σ₀ hA' X₀ hX₀_dom P hP)

private theorem probe_ranges_strip (X : ChartDispersal A word array E)
    (R : PacketRequest m n k b) (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (hA' : Saturated A')
    (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working))
    (hX₀_dom : ∀ q, (X₀.path q).domain = {z : ℂ | (X₀.path q).start < z.re})
    (P : ℕ → FreePath F) (hP : ProbeChartPaths X R T σ₀ X₀ P)
    (q : ℕ) (hq : probeFirst X R T σ₀ hA' X₀ hX₀_dom P hP ≤ q) (j : Fin m) :
    angularRange (P q) j 4 ((P q).anchor - seedBackstep (X.plan R).working) ⊆
      {z | |z.im| < 1 / 2} :=
  Classical.choose_spec (exists_probeFirst X R T σ₀ hA' X₀ hX₀_dom P hP) q hq j

private theorem probe_ranges (X : ChartDispersal A word array E)
    (R : PacketRequest m n k b) (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (hA' : Saturated A')
    (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working))
    (hX₀_dom : ∀ q, (X₀.path q).domain = {z : ℂ | (X₀.path q).start < z.re})
    (P : ℕ → FreePath F) (hP : ProbeChartPaths X R T σ₀ X₀ P)
    (q : ℕ) (hq : probeFirst X R T σ₀ hA' X₀ hX₀_dom P hP ≤ q) (j : Fin m) :
    angularRange (P q) j 4 ((P q).anchor - seedBackstep (X.plan R).working) ⊆
      (P q).domain ∩ {z | |z.im| < 1 / 2} :=
  fun _ hz =>
    ⟨probe_ranges_domain X R T σ₀ X₀ hX₀_dom P hP q j 4 hz,
     probe_ranges_strip X R T σ₀ hA' X₀ hX₀_dom P hP q hq j hz⟩

private theorem chartVariationSupply_of_probePaths (X : ChartDispersal A word array E)
    (R : PacketRequest m n k b) (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (hA' : Saturated A')
    (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working))
    (hX₀_dom : ∀ q, (X₀.path q).domain = {z : ℂ | (X₀.path q).start < z.re})
    (P : ℕ → FreePath F) (hP : ProbeChartPaths X R T σ₀ X₀ P) :
    ∃ S : ChartVariationSupply E X₀ (probeOrdinary T σ₀ X₀), S.path = P := by
  classical
  have hfa : ∀ q, AnalyticOnNhd ℂ (probeOrdinary T σ₀ X₀ q) univ := fun q z _ =>
    analyticAt_probeInterpolant b _ _ _ z
  obtain ⟨_, _, K_c, -, hKL, hKv⟩ := probeRate_compact (X.plan R).working
  set qFirst := probeFirst X R T σ₀ hA' X₀ hX₀_dom P hP
  refine ⟨{ path := P
            region := fun _ => univ
            region_open := fun _ => isOpen_univ
            analytic := hfa
            region_strip := fun _ => subset_univ _
            width := 4
            width_large := le_rfl
            first := qFirst
            variations := fun J => ?_ }, rfl⟩
  obtain ⟨Cst, hC, hCst⟩ := probe_controlledBackgrounds X R T σ₀ X₀ P hP J
  have hc : ∀ (q : ℕ) (_ : Bool) (j l : Fin m), ∃ c : ControlledBackground J,
      c.domain = (if qFirst ≤ q then
        angularRange (P q) j 4 ((P q).anchor - seedBackstep (X.plan R).working) else ∅) ∧
      c.value = (fun z => E.background (probeOrdinary T σ₀ X₀ q z) l) ∧
      c.reference = (fun u => ((P q).referenceBackground u l : ℂ)) ∧ c.constant ≤ Cst := by
    intro q _ j l
    by_cases hq : qFirst ≤ q
    · rw [if_pos hq]
      exact hCst q l _ (isOpen_angularRange _ j _ _ (by norm_num))
        (fun z hz => ⟨hz.1, (probe_ranges X R T σ₀ hA' X₀ hX₀_dom P hP q hq j hz).2⟩)
    · rw [if_neg hq]
      exact hCst q l ∅ isOpen_empty (empty_subset _)
  choose c hcd hcv hcr hcC using hc
  have hval : ∀ q, qFirst ≤ q → ∀ j z, z ∈ angularRange (P q) j 4 ((P q).anchor -
      seedBackstep (X.plan R).working) → probeOrdinary T σ₀ X₀ q z ∈ E.domain := by
    intro q hq j z hz
    have hB0 : 0 < seedBackstep (X.plan R).working := seedBackstep_pos (X.plan R).working
    have hBeff0 : 0 ≤ seedBackstep (X.plan R).working + 2 + (q : ℝ) := by
      have := Nat.cast_nonneg (α := ℝ) q; linarith
    have hδ : 0 < probeMemberRate (X.plan R).working X₀ q :=
      probeMemberRate_pos (X.plan R).working X₀ q
    have hδle : probeMemberRate (X.plan R).working X₀ q ≤ probeRate (X.plan R).working :=
      probeMemberRate_le (X.plan R).working X₀ q
    have hδB : probeMemberRate (X.plan R).working X₀ q *
        (seedBackstep (X.plan R).working + 2 + (q : ℝ)) ≤ probeRate (X.plan R).working :=
      probeMemberRate_mul_backstep_le (X.plan R).working X₀ q
    have hre : (X₀.path q).anchor - seedBackstep (X.plan R).working < z.re := by
      have := hz.1
      rw [(hP q).2.2.1] at this
      exact this
    have him : |z.im| ≤ 1 := by
      have h2 : |z.im| < 1 / 2 := (probe_ranges X R T σ₀ hA' X₀ hX₀_dom P hP q hq j hz).2
      linarith
    exact X.ordinary_chart R (hKL (hKv _ (T.ordinary_range _) _ _
      (seedBackstep (X.plan R).working + 2 + (q : ℝ))
      hδ hδle hBeff0 hδB z (by change (X₀.path q).anchor + (q : ℝ) - _ ≤ _; linarith) him))
  exact ⟨{ path := P
           same_free := fun q => (hP q).2.2.2.1
           same_anchor := fun q => (hP q).2.2.1
           same_exceptional := fun q => (hP q).2.2.2.2.1
           backstep := fun q => by rw [(hP q).2.2.1]; exact (hP q).2.1
           first := qFirst
           width := 4
           width_large := le_rfl
           constant := Cst
           constant_positive := hC
           determination := fun q _ _ =>
             chartDetermination E (P q) (probeOrdinary T σ₀ X₀ q) univ isOpen_univ (hfa q)
           background := c
           path_domain := fun q _ j _ hz => probe_ranges_domain X R T σ₀ X₀ hX₀_dom P hP q j 4 hz
           domain := fun q hq _ j z hz =>
             ⟨probe_ranges_domain X R T σ₀ X₀ hX₀_dom P hP q j 4 hz, mem_univ _, hval q hq j z hz⟩
           background_domain := fun q hq sign j l => by rw [hcd q sign j l, if_pos hq]
           current_background := fun q _ sign j l => by
             rw [hcv q sign j l]
             exact fun _ _ => rfl
           real_background := fun q sign j l u => by rw [hcr q sign j l]
           background_bound := hcC
           background_defect := fun q hq _ j l => ⟨0, fun z hz =>
             chartBackground_defect E (probeOrdinary T σ₀ X₀ q) l z (hval q hq j z hz)
               (hfa q z (mem_univ _))⟩ }, rfl, rfl, rfl, fun _ _ _ => rfl⟩

private def probeCeiling (W : PacketRequest m n k b) (j : Fin m) : ℝ :=
  min (W.maximumJoinEpsilon j) (1 / 2)

private theorem probeCeiling_pos (W : PacketRequest m n k b) (j : Fin m) :
    0 < probeCeiling W j :=
  lt_min (W.maximumJoinEpsilon_positive j) (by norm_num)

private theorem probe_estimates {Tag : Type} {Cr : PacketCore Tag F n b}
    {W : PacketRequest m n k b} {T : PacketTargets Cr W} {σ₀ : ℕ → ℕ}
    {A' : FlagSequence F} (hA' : Saturated A')
    {X₀ : ExplicitFlagPaths A' (seedBackstep W)}
    (Sup : ChartVariationSupply E X₀ (probeOrdinary T σ₀ X₀))
    (q : ℕ) (hq : Sup.first ≤ q) (N' : ℕ) (S₀ : ℝ) :
    ∃ S, S₀ ≤ S ∧ Nonempty (PathEstimates (Sup.path q)
      (fun _ _ => chartDetermination E (Sup.path q) (probeOrdinary T σ₀ X₀ q) (Sup.region q)
        (Sup.region_open q) (Sup.analytic q)) N' Sup.width S) := by
  obtain ⟨J', -, hon⟩ := Packages.flag_path_estimates_on_path_proof hA'
    (seedBackstep_pos W).le X₀ N'
  obtain ⟨V', hV'w, hV'p, hV'f, hV'd⟩ := Sup.variations J'
  obtain ⟨S, -, ⟨H⟩⟩ := hon V' q (by rw [hV'f]; exact hq)
  rw [hV'w] at H
  have key : ∀ (Q : FreePath F), Q = Sup.path q → ∀ D' : Bool → Fin m → BandDetermination Q,
      (∀ sign j, D' sign j = chartDetermination E Q (probeOrdinary T σ₀ X₀ q) (Sup.region q)
        (Sup.region_open q) (Sup.analytic q)) →
      PathEstimates Q D' N' Sup.width S →
      PathEstimates (Sup.path q) (fun _ _ => chartDetermination E (Sup.path q)
        (probeOrdinary T σ₀ X₀ q) (Sup.region q) (Sup.region_open q) (Sup.analytic q))
        N' Sup.width S := by
    rintro Q rfl D' hD' H
    have hD : D' = fun _ _ => chartDetermination E (Sup.path q) (probeOrdinary T σ₀ X₀ q)
        (Sup.region q) (Sup.region_open q) (Sup.analytic q) :=
      funext fun sign => funext fun j => hD' sign j
    subst hD
    exact H
  have H' := key (V'.path q) (by rw [hV'p]) (V'.determination q) (hV'd q) H
  obtain ⟨H''⟩ := pathEstimates_exists_later H' (le_max_left S S₀)
  exact ⟨max S S₀, le_max_right _ _, ⟨H''⟩⟩

private theorem probe_backgrounds {Tag : Type} {Cr : PacketCore Tag F n b}
    {W : PacketRequest m n k b} {T : PacketTargets Cr W} {σ₀ : ℕ → ℕ}
    {A' : FlagSequence F} {X₀ : ExplicitFlagPaths A' (seedBackstep W)}
    (Sup : ChartVariationSupply E X₀ (probeOrdinary T σ₀ X₀))
    (q : ℕ) (hq : Sup.first ≤ q) (N' : ℕ) (S₀ : ℝ) :
    ∃ S, S₀ ≤ S ∧ ∀ (j l : Fin m), ∃ c : ControlledBackground N',
      angularRange (Sup.path q) j Sup.width S ⊆ c.domain ∧
      Set.EqOn c.value (fun z => E.background (probeOrdinary T σ₀ X₀ q z) l)
        (angularRange (Sup.path q) j Sup.width S) ∧
      ∀ u, c.reference u = ((Sup.path q).referenceBackground u l : ℂ) := by
  obtain ⟨V', hV'w, hV'p, hV'f, hV'd⟩ := Sup.variations N'
  refine ⟨max S₀ ((Sup.path q).anchor - seedBackstep W), le_max_left _ _,
    fun j l => ⟨V'.background q true j l, ?_, ?_, ?_⟩⟩
  · have hmono : angularRange (Sup.path q) j Sup.width (max S₀ ((Sup.path q).anchor -
        seedBackstep W)) ⊆ angularRange (V'.path q) j V'.width ((V'.path q).anchor -
          seedBackstep W) := by
      rw [hV'p, hV'w]
      intro z hz
      exact ⟨lt_of_le_of_lt (le_max_right _ _) hz.1, hz.2⟩
    exact hmono.trans (V'.background_domain q (by rw [hV'f]; exact hq) true j l)
  · intro z hz
    have hmono : z ∈ angularRange (V'.path q) j V'.width ((V'.path q).anchor -
        seedBackstep W) := by
      rw [hV'p, hV'w]
      exact ⟨lt_of_le_of_lt (le_max_right _ _) hz.1, hz.2⟩
    rw [V'.current_background q (by rw [hV'f]; exact hq) true j l hmono, hV'd q true j]
    rfl
  · intro u
    rw [V'.real_background q true j l u, hV'p]

private theorem exists_probeContext {Tag : Type} {Cr : PacketCore Tag F n b}
    {W : PacketRequest m n k b} {T : PacketTargets Cr W} {σ₀ : ℕ → ℕ}
    {A' : FlagSequence F} (hA' : Saturated A')
    {X₀ : ExplicitFlagPaths A' (seedBackstep W)}
    (Sup : ChartVariationSupply E X₀ (probeOrdinary T σ₀ X₀))
    (q : ℕ) (hq : Sup.first ≤ q) (hdom : (Sup.path q).domain = (X₀.path q).domain)
    (hfree : (Sup.path q).freeLog = (X₀.path q).freeLog) :
    ∃ Cx : ChartPathContext E (Sup.path q) (probeOrdinary T σ₀ X₀ q),
      Cx.region = Sup.region q := by
  classical
  have hδpos : 0 < probeMemberRate W X₀ q := probeMemberRate_pos W X₀ q
  refine ⟨{ region := Sup.region q
            region_open := Sup.region_open q
            analytic := Sup.analytic q
            width := Sup.width
            width_large := Sup.width_large
            estimates := fun N' S₀ => probe_estimates hA' Sup q hq N' S₀
            backgrounds := fun N' S₀ => probe_backgrounds Sup q hq N' S₀
            ordinary := fun N' S₀ => ?_
            ordinary_near := fun U hU hb => ?_
            smallest_free := explicit_smallestFree X₀ q (Sup.path q) hdom hfree }, rfl⟩
  · obtain ⟨O, hOv, hOs, -, hOd, -⟩ := exists_probeInterpolant_test_at b
      (fun j => T.point (σ₀ q) (Fin.castAdd k j)) hδpos (probeCenter X₀ q) N' S₀
    refine ⟨O, hOv, le_of_eq hOs.symm, ?_⟩
    rw [hOd]
    exact fun z hz => Sup.region_strip q hz.2
  · obtain ⟨S, hS⟩ := probeInterpolant_near b
      (fun j => T.point (σ₀ q) (Fin.castAdd k j)) hδpos (probeCenter X₀ q) U hU hb
    exact ⟨S, 1, one_pos, fun z hz him => ⟨Sup.region_strip q him, hS z hz him⟩⟩

private theorem probe_tail_ready {A' : FlagSequence F} {B : ℝ} {X₀ : ExplicitFlagPaths A' B}
    {J : ℕ} (V : ControlledPathVariations X₀ J) (hA : Saturated A') (hJ : 1 ≤ J)
    (H : RateThreshold m) (hH : ∀ e ∈ H.comparisons, StandardKind e.1) :
    Hilbert16.FlagPaths.Tail (Hilbert16.FlagPaths.startOf V)
      (fun q u => H.Ready (V.path q) u) := by
  have : Finite {e | e ∈ H.comparisons} := (List.finite_toSet H.comparisons).to_subtype
  have h := Hilbert16.FlagPaths.Tail.all (s := Hilbert16.FlagPaths.startOf V)
    (fun e : {e | e ∈ H.comparisons} =>
      standardKind_tail_large V hA hJ (hH e.1 e.2) e.1.2)
  exact h.mono fun q u _ hq e he => hq ⟨e, he⟩

private theorem probeSupply_followsFreeRules
    {A' : FlagSequence F} {B : ℝ} {X₀ : ExplicitFlagPaths A' B} (hX₀_glob : X₀.GlobalRules)
    {f : ℕ → ℂ → ComplexSpace n} (Sup : ChartVariationSupply E X₀ f) (q : ℕ) :
    FollowsFreeRules (Sup.path q) := by
  obtain ⟨V, _, hpath, _, _⟩ := Sup.variations 0
  rw [← hpath]
  exact ExplicitFlagPaths.globalRules_on_variation X₀ hX₀_glob q (V.path q)
    (V.same_free q) (V.same_anchor q) (V.same_exceptional q) (V.backstep q)

/-- The chart-cut geometry of `G` with its rooms cut on the left at a later start `s`. -/
private theorem angularGeometry_exists_chartCut_real_at {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) (s : ℝ) (hs : G.commonStart ≤ s) :
    ∃ G' : AngularGeometry P,
      G'.commonStart = s ∧ G'.determination = G.determination ∧
      G'.sideWeight = G.sideWeight ∧ G'.sidePower = G.sidePower ∧ G'.epsilon = G.epsilon ∧
      G'.constant = G.constant ∧ G'.error = G.error ∧ G'.jetOrder = G.jetOrder ∧
      G'.polylogPower = G.polylogPower ∧ G'.bufferPower = max G.bufferPower 6 ∧
      (∀ sign j, (G'.room sign j).good = (G.room sign j).good ∧
        (G'.room sign j).domain ⊆ (G.room sign j).domain) ∧
      (∀ sign j u, G'.commonStart < u →
        (G'.room sign j).upper u ≤ (G'.room sign j).side u + 2 * (G'.room sign j).sideWidth u ∧
        (G'.room sign j).sideWidth u ≤
          2 / (G'.constant * P.rate j u * (1 + P.referenceLog j u) ^ G'.bufferPower)) ∧
      (∀ sign (j : Fin m), j.val = 0 → ∀ u, G'.commonStart < u →
        -(1 / P.rate j u) ≤ (G'.room sign j).lower u) ∧
      ∀ sign j z, z ∈ (G.room sign j).domain → z.im = 0 → s < z.re →
        z ∈ (G'.room sign j).domain := by
  obtain ⟨G₀, hs₀, hd, hw, hp, he, hc, herr, hj, hpl, hb, hr, hcut, hlow, hreal⟩ :=
    angularGeometry_exists_chartCut_real G
  have hle : G₀.commonStart ≤ s := by rw [hs₀]; exact hs
  refine ⟨G₀.restrictStart s hle, rfl, hd, hw, hp, he, hc, herr, hj, hpl, hb, ?_, ?_, ?_, ?_⟩
  · intro sign j
    exact ⟨(hr sign j).1, fun z hz => (hr sign j).2 (G₀.restrictStart_domain_subset s hle hz)⟩
  · intro sign j u hu
    exact hcut sign j u (lt_of_le_of_lt hle hu)
  · intro sign j hj0 u hu
    exact hlow sign j hj0 u (lt_of_le_of_lt hle hu)
  · intro sign j z hz him hzs
    rw [G₀.restrictStart_domain s hle sign j]
    exact ⟨hreal sign j z hz him, hzs⟩

/-- The original probe test data before choosing a chart evaluation. -/
private structure ProbeTestSpec (X : ChartDispersal A word array E) (R : PacketRequest m n k b)
    (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working))
    {J : ℕ} {V : ControlledPathVariations X₀ J}
    {U : UniformPathEstimates V ((X.plan R).working.jetOrder + (X.plan R).working.taylorOrder)}
    (UC : UniformContourConstruction U (X.plan R).working.minimumSideWeight 2
      (probeCeiling (X.plan R).working))
    (q : ℕ) (t : PacketTest F n b (X.plan R).working) : Prop where
  path_start : t.path.start = (V.path q).anchor - (X.plan R).working.backstep
  path_anchor : t.path.anchor = (V.path q).anchor
  path_freeLog : t.path.freeLog = (V.path q).freeLog
  path_referenceLog : t.path.referenceLog = (V.path q).referenceLog
  path_referenceBackground : t.path.referenceBackground = (V.path q).referenceBackground
  ord_value : t.ordinary.value = probeOrdinary T σ₀ X₀ q
  ord_start : t.ordinary.start = (V.path q).anchor - (X.plan R).working.backstep - 1
  ord_halfWidth : t.ordinary.halfWidth = 1
  ord_domain : t.ordinary.domain =
    {z : ℂ | (V.path q).anchor - (X.plan R).working.backstep - 1 < z.re ∧ |z.im| < 1}
  ord_real_ref : t.ordinary.real_reference = fun u j => b j +
    (T.point (σ₀ q) (Fin.castAdd k j) - b j) *
      Real.exp (-probeMemberRate (X.plan R).working X₀ q * (u - probeCenter X₀ q))
  workingAnchor_eq : t.workingAnchor = (V.path q).anchor
  geom_commonStart : t.geometry.commonStart = (V.path q).anchor - (X.plan R).working.backstep
  geom_constant : t.geometry.constant ≤ UC.constant
  geom_error : ∀ u, t.geometry.error.value u ≤ UC.error.value u
  geom_polylog : t.geometry.polylogPower ≤ UC.polylogPower
  geom_buffer : t.geometry.bufferPower ≤ max UC.bufferPower 6
  geom_sideWeight : t.geometry.sideWeight =
    max (X.plan R).working.minimumSideWeight (AimedContours.dominanceWeight F)
  geom_epsilon : ∀ j, t.geometry.epsilon j = probeCeiling (X.plan R).working j
  room_broad : ∀ sign j, (t.geometry.room sign j).domain ⊆
    angularRange (V.path q) j V.width ((V.path q).anchor - seedBackstep (X.plan R).working)
  det_background : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → ∀ l,
    (t.geometry.determination sign j).background z l = E.background (probeOrdinary T σ₀ X₀ q z) l
  supplied_test : SuppliedTest E t (fun _ j => flagBandLift t.path j)
  follows_free : FollowsFreeRules t.path
  rooms : ChartTestRooms E t

  log_region : ∀ sign j z, z ∈ (t.geometry.room sign j).domain →
    ChartLogRegion t.path j z

private theorem exists_probeTest (X : ChartDispersal A word array E)
    (R : PacketRequest m n k b) (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (hA' : Saturated A')
    (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working))
    (hX₀_glob : X₀.GlobalRules)
    (P : ℕ → FreePath F) (hP : ProbeChartPaths X R T σ₀ X₀ P)
    (Sup : ChartVariationSupply E X₀ (probeOrdinary T σ₀ X₀)) (hSup : Sup.path = P)
    {J : ℕ} (V : ControlledPathVariations X₀ J) (_hVw : V.width = Sup.width)
    (hVp : V.path = Sup.path) (hVf : V.first = Sup.first)
    (hVd : ∀ q sign j, V.determination q sign j =
      chartDetermination E (V.path q) (probeOrdinary T σ₀ X₀ q) (Sup.region q)
        (Sup.region_open q) (Sup.analytic q))
    (U : UniformPathEstimates V ((X.plan R).working.jetOrder + (X.plan R).working.taylorOrder))
    (UC : UniformContourConstruction U (X.plan R).working.minimumSideWeight 2
      (probeCeiling (X.plan R).working))
    (hUC : ∀ q h, (UC.construction q h).geometry.commonStart =
        (V.path q).anchor - seedBackstep (X.plan R).working / 2 ∧
      (UC.construction q h).geometry.sideWeight =
        max (X.plan R).working.minimumSideWeight (AimedContours.dominanceWeight F))
    (q : ℕ) (h : UC.first ≤ q)
    (herr : ∀ u, (V.path q).anchor - seedBackstep (X.plan R).working / 2 < u →
      UC.error.value u < 1 / 4)
    (hexp : 4 ≤ Real.exp ((V.path q).anchor - seedBackstep (X.plan R).working / 2))
    (hthin : UC.constant < Real.exp ((V.path q).anchor - seedBackstep (X.plan R).working / 2))
    : ∃ t : PacketTest F n b (X.plan R).working,
      ProbeTestSpec X R T σ₀ X₀ UC q t := by
  classical
  have hB0 : 0 < seedBackstep (X.plan R).working := seedBackstep_pos (X.plan R).working
  have hB2 : seedBackstep (X.plan R).working / 2 = (X.plan R).working.backstep + 3 := by
    unfold seedBackstep; ring
  have hbs := (X.plan R).working.backstep_nonnegative
  set s := (V.path q).anchor - (X.plan R).working.backstep with hs_def
  have hs : (V.path q).start ≤ s := by have := V.backstep q; linarith
  have hsa : s < (V.path q).anchor := by
    have := (X.plan R).working.backstep_positive; linarith
  have hs0s : (V.path q).anchor - seedBackstep (X.plan R).working / 2 ≤ s := by linarith
  have hes0 : Real.exp ((V.path q).anchor - seedBackstep (X.plan R).working / 2) ≤ Real.exp s := Real.exp_le_exp.2 hs0s
  let CC := UC.construction q h
  have hG₀s : CC.geometry.commonStart ≤ s := by rw [(hUC q h).1]; exact hs0s
  have hG₀w : CC.geometry.sideWeight =
      max (X.plan R).working.minimumSideWeight (AimedContours.dominanceWeight F) := (hUC q h).2
  obtain ⟨G₁, hG₁s, hG₁d, hG₁w, hG₁p, hG₁e, hG₁c, hG₁err, hG₁j, hG₁pl, hG₁b, hG₁r, hG₁cut,
    hG₁low, _⟩ := angularGeometry_exists_chartCut_real_at CC.geometry s hG₀s
  have hsG₁ : s ≤ G₁.commonStart := le_of_eq hG₁s.symm
  let P' := FreePath.withStart (V.path q) s hs hsa
  let G : AngularGeometry P' := AngularGeometry.withStart G₁ hs hsa hsG₁
  have hGcs : G.commonStart = s := by change G₁.commonStart = s; exact hG₁s
  have hG₁det : ∀ sign j, G₁.determination sign j = chartDetermination E (V.path q)
      (probeOrdinary T σ₀ X₀ q) (Sup.region q) (Sup.region_open q) (Sup.analytic q) := by
    intro sign j
    rw [hG₁d]
    exact (CC.determination sign j).trans (hVd q sign j)
  have hGdet : ∀ sign j, G.determination sign j = chartDetermination E P'
      (probeOrdinary T σ₀ X₀ q) (Sup.region q) (Sup.region_open q) (Sup.analytic q) := by
    intro sign j
    change BandDetermination.withStart (G₁.determination sign j) hs hsa = _
    rw [hG₁det sign j]
    rfl
  have hroom_re : ∀ sign j z, z ∈ (G.room sign j).domain → s < z.re := by
    intro sign j z hz
    have h1 := hz.1
    rw [G.common_start, hGcs] at h1
    exact h1
  have hGc : G.constant ≤ UC.constant := by
    change G₁.constant ≤ _; rw [hG₁c]; exact UC.bound q h
  have hthinz : ∀ sign j z, z ∈ (G.room sign j).domain → |z.im| < 1 := by
    intro sign j z hz
    have hre := hroom_re sign j z hz
    have h1 := G.angular_width sign j z hz
    have hr := exp_le_rate G sign j (show G.commonStart < z.re by rw [hGcs]; exact hre)
    have hexpre : Real.exp s ≤ Real.exp z.re := Real.exp_le_exp.2 hre.le
    have hpos : 0 < Real.exp z.re := Real.exp_pos _
    have hG0 := G.constant_positive
    calc |z.im| ≤ G.constant / P'.rate j z.re := h1
      _ ≤ G.constant / Real.exp z.re := div_le_div_of_nonneg_left hG0.le hpos hr
      _ < 1 := by rw [div_lt_one hpos]; linarith
  set x : Space n := fun j => T.point (σ₀ q) (Fin.castAdd k j)
  set δ := probeMemberRate (X.plan R).working X₀ q
  obtain ⟨_, _, K_c, -, hKL, hKv⟩ := probeRate_compact (X.plan R).working
  have hBeff0 : 0 ≤ seedBackstep (X.plan R).working + 2 + (q : ℝ) := by
    have := Nat.cast_nonneg (α := ℝ) q; linarith
  have hδpos : 0 < δ := probeMemberRate_pos (X.plan R).working X₀ q
  have hδle : δ ≤ probeRate (X.plan R).working := probeMemberRate_le (X.plan R).working X₀ q
  have hδB : δ * (seedBackstep (X.plan R).working + 2 + (q : ℝ)) ≤ probeRate (X.plan R).working :=
    probeMemberRate_mul_backstep_le (X.plan R).working X₀ q
  have hxs : (fun j => (x j : ℂ)) ∈ (X.plan R).working.ordinary.smaller := T.ordinary_range _
  obtain ⟨O, hOv, hOs, hOw, hOd, hOr⟩ := exists_probeInterpolant_test_at b x hδpos
    (probeCenter X₀ q) (X.plan R).working.jetOrder (s - 1)
  have hOf : O.value = probeOrdinary T σ₀ X₀ q := hOv
  let t : PacketTest F n b (X.plan R).working :=
    { path := P'
      ordinary := O
      workingAnchor := (V.path q).anchor
      working_anchor_after_tuning := le_rfl
      geometry := G
      geometry_order := by change _ ≤ G₁.jetOrder; rw [hG₁j]; exact CC.order
      side_weight_guard := by change _ ≤ G₁.sideWeight; rw [hG₁w]; exact CC.side_weight
      join_epsilon_guard := fun j => by
        change G₁.epsilon j ≤ _
        rw [hG₁e]
        exact (CC.epsilon_bound j).trans (min_le_left _ _)
      full_ordinary_range := fun sign j z hz _ => by
        have hre := hroom_re sign j z hz
        have him := hthinz sign j z hz
        refine ⟨by rw [hOd]; exact ⟨by linarith, him⟩, ?_⟩
        rw [hOv]
        refine hKL (hKv x hxs δ (probeCenter X₀ q)
          (seedBackstep (X.plan R).working + 2 + (q : ℝ))
          hδpos hδle hBeff0 hδB z ?_ him.le)
        have hanch : (V.path q).anchor = (X₀.path q).anchor := V.same_anchor q
        dsimp [probeCenter, s] at hre ⊢
        rw [hanch] at hre
        linarith
      backstep_room := by rw [hOs]; linarith
      path_backstep := by change s ≤ _; linarith
      geometry_backstep := by change G₁.commonStart = _; exact hG₁s }
  have hrooms : ChartTestRooms E t := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sign j z _ l
      change (G.determination sign j).background z l = E.background (O.value z) l
      rw [hGdet, hOf]
      rfl
    · intro sign j u hu
      change (G₁.room sign j).start < u at hu
      rw [G₁.common_start] at hu
      exact hG₁cut sign j u hu
    · change G₁.sidePower + 2 ≤ (G₁.bufferPower : ℝ)
      rw [hG₁p, CC.side_power, hG₁b]
      have : (6 : ℝ) ≤ ((max CC.geometry.bufferPower 6 : ℕ) : ℝ) := by
        exact_mod_cast le_max_right _ _
      linarith
    · intro sign j hj u hu
      change (G₁.room sign j).start < u at hu
      rw [G₁.common_start] at hu
      exact hG₁low sign j hj u hu
  have hfa : AnalyticOnNhd ℂ t.ordinary.value (Sup.region q) := by
    change AnalyticOnNhd ℂ O.value _
    rw [hOf]
    exact Sup.analytic q
  have hdet' : ∀ sign j, t.geometry.determination sign j =
      chartDetermination E t.path t.ordinary.value (Sup.region q) (Sup.region_open q) hfa := by
    intro sign j
    change G.determination sign j = _
    rw [hGdet sign j]
    exact chartDetermination_congr E P' hOf.symm rfl _ _ _ _
  have hdomX : (V.path q).domain = (X₀.path q).domain := by
    rw [hVp, hSup]; exact (hP q).1
  have hsmall : ∀ z ∈ t.path.domain,
      t.path.freeLog z (pathSmallestFree t.path) = Complex.exp z :=
    explicit_smallestFree X₀ q t.path hdomX (V.same_free q)
  have hlowG : ∀ sign (j : Fin m), j.val = 0 → ∀ u, G.commonStart < u →
      -(1 / P'.rate j u) ≤ (G.room sign j).lower u := fun sign j hj u hu =>
    hG₁low sign j hj u hu
  have hlog : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z := by
    intro sign j z hz
    refine chartRooms_logRegion_of G hGdet hlowG s ?_ sign j z hz (hroom_re sign j z hz)
    intro u hu
    have hcs : G.commonStart < u := by rw [hGcs]; exact hu
    refine ⟨⟨?_, fun j => ?_⟩, hcs⟩
    · change G₁.error.value u < 1 / 4
      rw [hG₁err]
      exact lt_of_le_of_lt (UC.error_bound q h u) (herr u (by linarith))
    · exact le_trans hexp (le_trans (Real.exp_le_exp.2 (by linarith)) (exp_le_rate G true j hcs))
  have hctx : ∃ Cx : ChartPathContext E (V.path q) (probeOrdinary T σ₀ X₀ q),
      Cx.region = Sup.region q := by
    have h1 := exists_probeContext hA' Sup q
      (hVf ▸ (U.first_after.trans (UC.first_after.trans h))) (by rw [← hVp]; exact hdomX)
      (by rw [← hVp]; exact V.same_free q)
    rw [← hVp] at h1
    exact h1
  obtain ⟨Cx₀, hCx₀⟩ := hctx
  obtain ⟨Cx, hCx⟩ := (Cx₀.withStart hs hsa).congr hOf.symm
  have heps : ∀ j, t.geometry.epsilon j = probeCeiling (X.plan R).working j := by
    intro j
    change G₁.epsilon j = _
    rw [hG₁e]
    exact CC.epsilon_eq j (min_le_right _ _)
  have hCxreg : Cx.region = Sup.region q := hCx.trans hCx₀
  have hchart :
      chartDetermination E t.path t.ordinary.value Cx.region Cx.region_open Cx.analytic =
        chartDetermination E t.path t.ordinary.value (Sup.region q)
          (Sup.region_open q) hfa :=
    chartDetermination_congr E t.path rfl hCxreg Cx.region_open (Sup.region_open q)
      Cx.analytic hfa
  have hsupplied : SuppliedTest E t (fun _ j => flagBandLift t.path j) := by
    refine ⟨rfl, ?_, ⟨Cx, ?_⟩⟩
    · intro j
      rw [heps j]
      exact min_le_right _ _
    · intro sign j
      change t.geometry.determination sign j =
        chartDetermination E t.path t.ordinary.value Cx.region Cx.region_open Cx.analytic
      rw [hchart]
      exact hdet' sign j
  have hfree_rules : FollowsFreeRules t.path := by
    have hvar : FollowsFreeRules (V.path q) := by
      rw [hVp]
      exact probeSupply_followsFreeRules hX₀_glob Sup q
    change FollowsFreeRules (FreePath.withStart (V.path q) s hs hsa)
    rw [followsFreeRules_withStart]
    exact hvar
  exact ⟨t, {
    path_start := rfl
    path_anchor := rfl
    path_freeLog := rfl
    path_referenceLog := rfl
    path_referenceBackground := rfl
    ord_value := hOf
    ord_start := by rw [hOs]
    ord_halfWidth := hOw
    ord_domain := hOd
    ord_real_ref := hOr
    workingAnchor_eq := rfl
    geom_commonStart := hGcs
    geom_constant := hGc
    geom_error := fun u => by change G₁.error.value u ≤ _; rw [hG₁err]; exact UC.error_bound q h u
    geom_polylog := by change G₁.polylogPower ≤ _; rw [hG₁pl]; exact UC.polylog_bound q h
    geom_buffer := by change G₁.bufferPower ≤ _; rw [hG₁b]; exact max_le_max (UC.buffer_bound q h) le_rfl
    geom_sideWeight := by change G₁.sideWeight = _; rw [hG₁w]; exact hG₀w
    geom_epsilon := heps
    room_broad := fun sign j z hz => CC.broad_range sign j ((hG₁r sign j).2 hz)
    det_background := fun sign j z _ l => by
      change (G.determination sign j).background z l = _
      rw [hGdet]
      rfl
    supplied_test := hsupplied
    follows_free := hfree_rules
    rooms := hrooms
    log_region := hlog }⟩


/-- Properties recorded for each selected late member of a probe family. -/
private structure ProbeMemberSpec (X : ChartDispersal A word array E) (R : PacketRequest m n k b)
    (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working))
    {J : ℕ} {V : ControlledPathVariations X₀ J}
    {U : UniformPathEstimates V ((X.plan R).working.jetOrder + (X.plan R).working.taylorOrder)}
    (UC : UniformContourConstruction U (X.plan R).working.minimumSideWeight 2
      (probeCeiling (X.plan R).working))
    (q : ℕ) (t : PacketTest F n b (X.plan R).working) (Ev : PacketEvaluation X.core t) : Prop where
  path_start : t.path.start = (V.path q).anchor - (X.plan R).working.backstep
  path_anchor : t.path.anchor = (V.path q).anchor
  path_freeLog : t.path.freeLog = (V.path q).freeLog
  path_referenceLog : t.path.referenceLog = (V.path q).referenceLog
  path_referenceBackground : t.path.referenceBackground = (V.path q).referenceBackground
  ord_value : t.ordinary.value = probeOrdinary T σ₀ X₀ q
  ord_start : t.ordinary.start = (V.path q).anchor - (X.plan R).working.backstep - 1
  ord_halfWidth : t.ordinary.halfWidth = 1
  ord_domain : t.ordinary.domain =
    {z : ℂ | (V.path q).anchor - (X.plan R).working.backstep - 1 < z.re ∧ |z.im| < 1}
  ord_real_ref : t.ordinary.real_reference = fun u j => b j +
    (T.point (σ₀ q) (Fin.castAdd k j) - b j) *
      Real.exp (-probeMemberRate (X.plan R).working X₀ q * (u - probeCenter X₀ q))
  workingAnchor_eq : t.workingAnchor = (V.path q).anchor
  geom_commonStart : t.geometry.commonStart = (V.path q).anchor - (X.plan R).working.backstep
  geom_constant : t.geometry.constant ≤ UC.constant
  geom_error : ∀ u, t.geometry.error.value u ≤ UC.error.value u
  geom_polylog : t.geometry.polylogPower ≤ UC.polylogPower
  geom_buffer : t.geometry.bufferPower ≤ max UC.bufferPower 6
  geom_sideWeight : t.geometry.sideWeight =
    max (X.plan R).working.minimumSideWeight (AimedContours.dominanceWeight F)
  geom_epsilon : ∀ j, t.geometry.epsilon j = probeCeiling (X.plan R).working j
  room_broad : ∀ sign j, (t.geometry.room sign j).domain ⊆
    angularRange (V.path q) j V.width ((V.path q).anchor - seedBackstep (X.plan R).working)
  det_background : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → ∀ l,
    (t.geometry.determination sign j).background z l = E.background (probeOrdinary T σ₀ X₀ q z) l
  ev_lift : Ev.lift = (fun _ j => flagBandLift t.path j)
  chart_bg_eval : ChartBackgroundEvaluation X.toFlagRawJet X.nodes_pos Ev
  supplied_test : SuppliedTest E t Ev.lift
  follows_free : FollowsFreeRules t.path
  rooms : ChartTestRooms E t


end ProbeFamily

/- Proof sketch. Fix a request `R₀` without retained joins whose ordinary room lies in the
interior of `K` (`bounded_refinement_within` about the germ point); `R := R₀`, and the room is the
real part of the smaller ordinary room of `(X.plan R).working` (open, contains `b`). For `t` in it:
receding targets with ordinary part `t` and flag part the scales of explicit free paths
through the targets at `τ_q = a_q + Λ_q`, with path anchors at the working anchors `a_q`;
ordinary tests `b + (t − b) e^{−δ_q (z − τ_q)}` (entire, real-symmetric), `δ_q → 0`,
`Λ_q → ∞`, `δ_q Λ_q → 0`, `δ_q ≤ δ₀` with `δ₀` the seed rate of the room
(`seedRate`, PathSupply/Seeds.lean), so that the values on the strip stay in one compact subset of
the ordinary room. Chart paths, chart variations of every order and the family as for the seed
family (`chartVariationSupply_of_paths`, `exists_chart_seedFamily_of_supply`): uniform estimates
and contours of the working order, the chart cut, evaluations from the chart coverage; clock-free
readiness on forward rays by the uniform path estimates (`standardKind_tail_large`); common
angular controls; rate constant `2` from the path estimates.
Source: 03-separation.tex:1148–1166,1288–1299,1335–1374; 02-flags.tex:288–336;
04-calculus.tex:704–790. -/
/-- Exponential probe families of selected chart tests with explicit free-node paths, at planned
requests inside every compact neighbourhood of the germ point.
Source: 03-separation.tex:1148–1166,1288–1299,1335–1374; 02-flags.tex:288–336;
04-calculus.tex:704–790. -/
theorem suppliedFree_probeTests (X : ChartDispersal A word array E)
    (K : Set (ComplexSpace n)) (hK : IsCompact K) (hKb : K ∈ 𝓝 (fun j => (b j : ℂ))) :
    ∃ (room : Set (Space n)) (deltaBound : ℝ), IsOpen room ∧ b ∈ room ∧ 0 < deltaBound ∧
      ∀ t ∈ room, ∃ (R : PacketRequest m n k b)
        (I : ControlledPacketTests F b (X.plan R).working ℕ)
        (Ev : ∀ q, PacketEvaluation X.core (I.test q))
        (targets : PacketTargets X.core (X.plan R).working) (delta lead : ℕ → ℝ),
        SuppliedFreeFamily X I Ev ∧
        (X.plan R).working.retainedJoins = ∅ ∧ (X.plan R).working.ordinary.larger ⊆ K ∧
        (fun j => (t j : ℂ)) ∈ (X.plan R).working.ordinary.smaller ∧
        (∀ q, 0 < delta q) ∧ Tendsto delta atTop (𝓝 0) ∧ (∀ q, delta q ≤ deltaBound) ∧
        (∀ q, 0 ≤ lead q) ∧ Tendsto lead atTop atTop ∧
        Tendsto (fun q => delta q * lead q) atTop (𝓝 0) ∧
        (∀ q, (I.test q).path.anchor = (I.test q).workingAnchor) ∧
        (∀ q j, targets.point q (Fin.castAdd k j) = t j) ∧
        (∀ q, (I.test q).input (((I.test q).workingAnchor + lead q : ℝ) : ℂ) =
          fun j => (targets.point q j : ℂ)) ∧
        (∀ q, (Ev q).lift true X.core.firstBand = targets.lift q) ∧
        ∀ q z j, (I.test q).ordinary.value z j =
          (b j : ℂ) + ((t j - b j : ℝ) : ℂ) *
            Complex.exp (-(delta q : ℂ) *
              (z - (((I.test q).workingAnchor + lead q : ℝ) : ℂ))) := by
  classical
  have _ := hK
  obtain ⟨R, room, hroom_open, hb_room, hjoins, hlarger_sub_K, ht_small, ht_ord⟩ :=
    exists_probe_working_request X K hKb
  obtain ⟨hρ0, hρ1, -⟩ := probeRate_compact (X.plan R).working
  refine ⟨room, probeRate (X.plan R).working, hroom_open, hb_room, hρ0, fun t ht => ?_⟩
  obtain ⟨T₀, hT₀_ord⟩ := exists_probeTargets_at X t (ht_ord t ht) (ht_small t ht)
  have hB0 : 0 < seedBackstep (X.plan R).working := seedBackstep_pos (X.plan R).working
  have hB2 : seedBackstep (X.plan R).working / 2 = (X.plan R).working.backstep + 3 := by
    unfold seedBackstep; ring
  have hbs := (X.plan R).working.backstep_nonnegative
  obtain ⟨σ₀, A', hA', X₀, hσ₀, _, hX₀_glob, hX₀_dom, hX₀_hit⟩ :=
    exists_aimedPaths T₀.flag T₀.flag_saturated X.nodes_pos (seedBackstep (X.plan R).working) hB0
  obtain ⟨P, hP⟩ := exists_probeChartPaths X R T₀ σ₀ X₀
  obtain ⟨Sup, hSup⟩ := chartVariationSupply_of_probePaths X R T₀ σ₀ hA' X₀ hX₀_dom P hP
  set N := (X.plan R).working.jetOrder + (X.plan R).working.taylorOrder
  obtain ⟨J, hJ, hU⟩ := Packages.flag_path_estimates_proof hA' hB0.le X₀ N
  have hJ1 : 1 ≤ J := by omega
  obtain ⟨V, hVw, hVp, hVf, hVd⟩ := Sup.variations J
  obtain ⟨U⟩ := hU V
  obtain ⟨UC, hUC⟩ := AimedContours.exists_uniformContours_seed U hB0
    (X.plan R).working.minimumSideWeight 2 (X.plan R).working.minimumSideWeight_positive
    ⟨le_rfl, by norm_num⟩ (probeCeiling (X.plan R).working) (probeCeiling_pos (X.plan R).working)
    hA' (by omega)
  obtain ⟨Th₀, hT₀l, hT₀s, hT₀g, hT₀sg, hT₀k⟩ := exists_standardThreshold m
  let Th : RateThreshold m := Th₀
  have hThk : ∀ e ∈ Th.comparisons, StandardKind e.1 := hT₀k
  obtain ⟨Serr, hSerr⟩ := eventually_atTop.1
    ((tendsto_order.1 UC.error.tends_zero).2 (1 / 4) (by norm_num))
  set L := max (max Serr (Real.log 4)) (Real.log (UC.constant + 1)) +
    seedBackstep (X.plan R).working / 2 + 1 with hL_def
  obtain ⟨q₂, hq₂⟩ := eventually_atTop.1
    ((Hilbert16.FlagPaths.tendsto_anchorOf V).eventually_ge_atTop L)
  obtain ⟨Kb, hKb_pos, hKb_room⟩ := ordinaryRoom_bounded (X.plan R).working.ordinary
  obtain ⟨μ, Mj, hMj, hjets⟩ := probeJet_bounds hρ0 hρ1 Kb
  set qbase := max UC.first q₂
  obtain ⟨Tf0, hthreshold0, hstartfloor0, hspec0⟩ :
      ∃ Tf0 : ControlledPacketTests F b (X.plan R).working ℕ,
        Tf0.threshold = Th ∧
        Tf0.startFloor = seedBackstep (X.plan R).working / 2 ∧
        ∀ i, ProbeTestSpec X R T₀ σ₀ X₀ UC (i + qbase) (Tf0.test i) := by
    let q₀ := qbase
    have hfirst : ∀ i, UC.first ≤ i + q₀ := fun _ => by omega
    have hlate : ∀ i, L ≤ (V.path (i + q₀)).anchor := by
      intro i
      simpa [Hilbert16.FlagPaths.anchorOf] using hq₂ (i + q₀) (by omega)
    have hmem : ∀ i, ∃ tst : PacketTest F n b (X.plan R).working,
        ProbeTestSpec X R T₀ σ₀ X₀ UC (i + q₀) tst := by
      intro i
      have hL' := hlate i
      have hmx1 := le_max_left (max Serr (Real.log 4)) (Real.log (UC.constant + 1))
      have hmx2 := le_max_right (max Serr (Real.log 4)) (Real.log (UC.constant + 1))
      have hmx3 := le_max_left Serr (Real.log 4)
      have hmx4 := le_max_right Serr (Real.log 4)
      have hC0 := UC.constant_positive
      refine exists_probeTest X R T₀ σ₀ hA' X₀ hX₀_glob P hP Sup hSup V hVw hVp hVf hVd U UC hUC
        (i + q₀) (hfirst i) ?_ ?_ ?_
      · intro u hu
        exact hSerr u (by linarith)
      · calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
          _ ≤ _ := Real.exp_le_exp.2 (by linarith)
      · calc UC.constant < UC.constant + 1 := by linarith
          _ = Real.exp (Real.log (UC.constant + 1)) := (Real.exp_log (by linarith)).symm
          _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    choose tst htst using hmem
    have hjet : ∀ i j r, r ≤ (X.plan R).working.jetOrder → ∀ u : ℝ,
        (u : ℂ) ∈ (tst i).ordinary.domain →
        ‖realJet r (fun v => ((tst i).ordinary.real_reference v j : ℂ)) u‖ ≤ Mj ∧
        (0 < r → ‖realJet r (fun v => ((tst i).ordinary.real_reference v j : ℂ)) u‖ ≤
          μ.value u) := by
      intro i j r _hr u hu
      rw [(htst i).ord_domain] at hu
      have hu_re : (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working / 2 - 1 < u := by
        have := hu.1; simp only [Complex.ofReal_re] at this; linarith
      have hanch : (V.path (i + q₀)).anchor = (X₀.path (i + q₀)).anchor :=
        V.same_anchor (i + q₀)
      rw [hanch] at hu_re
      set δ := probeMemberRate (X.plan R).working X₀ (i + q₀)
      set τ := probeCenter X₀ (i + q₀)
      have hδpos : 0 < δ := probeMemberRate_pos (X.plan R).working X₀ (i + q₀)
      have hδ_tau : δ ≤ probeRate (X.plan R).working / (1 + |τ|) :=
        probeMemberRate_le_tau (X.plan R).working X₀ (i + q₀)
      have hδB : δ * (seedBackstep (X.plan R).working + 2 + ((i + q₀ : ℕ) : ℝ)) ≤
          probeRate (X.plan R).working :=
        probeMemberRate_mul_backstep_le (X.plan R).working X₀ (i + q₀)
      have hexp_arg : -δ * (u - τ) ≤ 1 := by
        have hgap : -(seedBackstep (X.plan R).working + 2 + ((i + q₀ : ℕ) : ℝ)) < u - τ := by
          dsimp [τ, probeCenter]
          linarith
        have hmul : -δ * (u - τ) ≤ δ * (seedBackstep (X.plan R).working + 2 + ((i + q₀ : ℕ) : ℝ)) := by
          nlinarith [hδpos.le]
        exact hmul.trans (hδB.trans hρ1)
      rw [(htst i).ord_real_ref]
      have hbd := hKb_room _ (T₀.ordinary_range (σ₀ (i + q₀))) j
      exact hjets (b j) (T₀.point (σ₀ (i + q₀)) (Fin.castAdd k j) - b j) τ δ
        hδpos hδ_tau hbd.2 hbd.1 r u hexp_arg
    obtain ⟨VT, hVTw, hVTp, hVTf, hVTd⟩ := Sup.variations (X.plan R).working.taylorOrder
    have hVTV : ∀ q, VT.path q = V.path q := fun q => by rw [hVTp, hVp]
    have hVTw' : VT.width = V.width := by rw [hVTw, hVw]
    have hbgdom : ∀ i sign j l, ((tst i).geometry.room sign j).domain ⊆
        (VT.background (i + q₀) sign j l).domain := by
      intro i sign j l z hz
      have h2 := VT.background_domain (i + q₀)
        ((hVTf.trans hVf.symm).le.trans (U.first_after.trans (UC.first_after.trans (hfirst i))))
        sign j l
      rw [hVTV, hVTw'] at h2
      exact h2 ((htst i).room_broad sign j hz)
    have hbgval : ∀ i sign j l, Set.EqOn (VT.background (i + q₀) sign j l).value
        (fun z => ((tst i).geometry.determination sign j).background z l)
        ((tst i).geometry.room sign j).domain := by
      intro i sign j l z hz
      have hr : z ∈ angularRange (VT.path (i + q₀)) j VT.width
          ((VT.path (i + q₀)).anchor - seedBackstep (X.plan R).working) := by
        rw [hVTV, hVTw']; exact (htst i).room_broad sign j hz
      have h3 : (VT.background (i + q₀) sign j l).value z =
          (VT.determination (i + q₀) sign j).background z l :=
        VT.current_background _
          ((hVTf.trans hVf.symm).le.trans (U.first_after.trans (UC.first_after.trans (hfirst i))))
          sign j l hr
      show (VT.background (i + q₀) sign j l).value z =
        ((tst i).geometry.determination sign j).background z l
      rw [h3, (htst i).det_background sign j z hz l, hVTd]
      rfl
    have hbgref : ∀ i sign j l u, (VT.background (i + q₀) sign j l).reference u =
        ((tst i).path.referenceBackground u l : ℂ) := by
      intro i sign j l u
      rw [VT.real_background, hVTV, (htst i).path_referenceBackground]
    have hret : ∀ W' : Set (Space n), IsOpen W' → b ∈ W' → ∀ i, ∃ start : ℝ, ∀ u, start ≤ u →
        (tst i).ordinary.real_reference u ∈ W' := by
      intro W' hW' hb i
      set δ := probeMemberRate (X.plan R).working X₀ (i + q₀)
      set τ := probeCenter X₀ (i + q₀)
      have hδ0 : 0 < δ := probeMemberRate_pos (X.plan R).working X₀ (i + q₀)
      have hlim : Tendsto (fun u => (tst i).ordinary.real_reference u) atTop (𝓝 b) := by
        rw [(htst i).ord_real_ref]
        refine tendsto_pi_nhds.2 fun j => ?_
        have h2 := tendsto_probeExp_real hδ0 τ
        have h3 := (tendsto_const_nhds (x := b j)).add
          ((tendsto_const_nhds (x := T₀.point (σ₀ (i + q₀))
            (Fin.castAdd k j) - b j)).mul h2)
        simpa using h3
      obtain ⟨S, hS⟩ := eventually_atTop.1 (hlim.eventually (hW'.mem_nhds hb))
      exact ⟨S, hS⟩
    let strips (i : ℕ) : OrdinaryRoomStripData (tst i) :=
      ⟨fun z hz _ hw => by
        rw [(htst i).geom_commonStart] at hz
        rw [(htst i).ord_halfWidth] at hw
        rw [(htst i).ord_domain]
        exact ⟨by linarith, hw⟩,
      fun sign j z hz => by
        have inside := ((tst i).room_ordinary_range hz).1
        rw [(htst i).ord_domain] at inside
        rw [(htst i).ord_halfWidth]
        exact inside.2⟩
    have exp_argument (i : ℕ) (z : ℂ) (hz : z ∈ (tst i).ordinary.domain) :
        -probeMemberRate (X.plan R).working X₀ (i + q₀) *
            (z.re - probeCenter X₀ (i + q₀)) ≤ 1 := by
      rw [(htst i).ord_domain] at hz
      have hz_re : (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working / 2 - 1 < z.re := by have := hz.1; linarith
      rw [V.same_anchor (i + q₀)] at hz_re
      have hδpos := probeMemberRate_pos (X.plan R).working X₀ (i + q₀)
      have hδB := probeMemberRate_mul_backstep_le (X.plan R).working X₀ (i + q₀)
      have hB := seedBackstep_pos (X.plan R).working
      have hgap : -(seedBackstep (X.plan R).working + 2 + ((i + q₀ : ℕ) : ℝ)) <
          z.re - probeCenter X₀ (i + q₀) := by
        simp only [probeCenter]
        linarith
      have hmul : -probeMemberRate (X.plan R).working X₀ (i + q₀) *
            (z.re - probeCenter X₀ (i + q₀)) ≤
          probeMemberRate (X.plan R).working X₀ (i + q₀) *
            (seedBackstep (X.plan R).working + 2 + ((i + q₀ : ℕ) : ℝ)) := by
        nlinarith
      exact hmul.trans (hδB.trans hρ1)
    let Tf : ControlledPacketTests F b (X.plan R).working ℕ :=
      { test := tst
        ordinary_forward_strip := fun i => (strips i).forward
        ordinary_room_width := fun i => (strips i).width
        startFloor := seedBackstep (X.plan R).working / 2
        start_floor := fun i sign j _ => by
          rw [(tst i).geometry.common_start sign j, (htst i).geom_commonStart, (htst i).path_anchor]
          unfold seedBackstep; linarith [(X.plan R).working.backstep_positive]
        anchorFloor := -L
        anchor_floor := fun i => by
          rw [neg_neg, (htst i).path_anchor]
          exact hlate i
        polylogBound := UC.polylogPower
        polylog_bound := fun i => (htst i).geom_polylog
        bufferBound := max UC.bufferPower 6
        buffer_bound := fun i => (htst i).geom_buffer
        free_rules := fun i => (htst i).follows_free
        cap_control := FamilyCapControl.of_variation hA' V tst (fun i => i + q₀)
          (fun i => (htst i).path_freeLog) (fun i => (htst i).path_anchor) (by
            change (X.plan R).working.backstep ≤ 2 * ((X.plan R).working.backstep + 3)
            linarith only [(X.plan R).working.backstep_nonnegative])
        commonBound := max (max Mj UC.constant) VT.constant
        commonBound_positive := lt_of_lt_of_le hMj (le_trans (le_max_left _ _) (le_max_left _ _))
        smallJets := fun _ => μ
        threshold := Th
        logarithm_comparisons := fun j => by
          obtain ⟨e, he, h⟩ := hT₀l j; exact ⟨e, he, h⟩
        speed_comparisons := fun j => by
          obtain ⟨e, he, h⟩ := hT₀s j; exact ⟨e, he, h⟩
        gap_comparisons := fun i j hij => by
          obtain ⟨e, he, h⟩ := hT₀g i j hij; exact ⟨e, he, h⟩
        speed_gap_comparisons := fun i j hij => by
          obtain ⟨e, he, h⟩ := hT₀sg i j hij; exact ⟨e, he, h⟩
        comparisons_diverge := fun i e he => by
          rw [rateExpression_eval_eq_of_referenceLog (htst i).path_referenceLog (htst i).path_anchor]
          exact standardKind_diverges (U.estimate (i + q₀) (UC.first_after.trans (hfirst i)))
            (hThk e he)
        ordinary_jet_bound := fun i j r hr u hu _ =>
          ((hjet i j r hr u hu).1).trans (le_trans (le_max_left _ _) (le_max_left _ _))
        positive_jet_small := fun _ i j r hr0 hr u hu _ _ => (hjet i j r hr u hu).2 hr0
        backgroundControl := fun i sign j l => VT.background (i + q₀) sign j l
        background_domain := fun i sign j l _ hz => hbgdom i sign j l hz.1
        background_value := hbgval
        background_reference := hbgref
        background_bound := fun _ _ _ _ =>
          (VT.background_bound _ _ _ _).trans (le_max_right _ _)
        geometry_bound := fun i =>
          (htst i).geom_constant.trans (le_trans (le_max_right _ _) (le_max_left _ _))
        geometry_error := UC.error
        geometry_error_bound := fun i u _ => (htst i).geom_error u
        individual_return := hret
        ordinary_room_growth := OrdinaryRoomGrowth.of_exp_ordinary tst Th (max UC.bufferPower 6)
          (fun i => (htst i).geom_buffer) (fun i => probeMemberRate (X.plan R).working X₀ (i + q₀))
          (fun i => probeCenter X₀ (i + q₀)) (fun i j => T₀.point (σ₀ (i + q₀)) (Fin.castAdd k j) - b j)
          (probeRate (X.plan R).working) Kb 1 (fun i => (probeMemberRate_pos _ X₀ (i + q₀)).le)
          (fun i => probeMemberRate_le _ X₀ (i + q₀))
          (fun i j => (hKb_room _ (T₀.ordinary_range (σ₀ (i + q₀))) j).1)
          exp_argument
          (fun i z => congrFun (htst i).ord_value z)
        ordinary_room_drift := OrdinaryRoomDrift.of_exp_ordinary tst
          (fun i => probeMemberRate (X.plan R).working X₀ (i + q₀))
          (fun i => probeCenter X₀ (i + q₀)) (fun i j => T₀.point (σ₀ (i + q₀)) (Fin.castAdd k j) - b j)
          (probeRate (X.plan R).working) Kb 1 (fun i => (probeMemberRate_pos _ X₀ (i + q₀)).le)
          (fun i => probeMemberRate_le _ X₀ (i + q₀))
          (fun i j => (hKb_room _ (T₀.ordinary_range (σ₀ (i + q₀))) j).1)
          exp_argument
          (fun i z => congrFun (htst i).ord_value z)
          (fun i => (htst i).ord_real_ref)
        ordinary_derivative_taylor :=
          OrdinaryDerivativeTaylor.of_exponential tst strips
            (fun i => probeMemberRate (X.plan R).working X₀ (i + q₀))
            (fun i => probeCenter X₀ (i + q₀)) (fun i j => T₀.point (σ₀ (i + q₀)) (Fin.castAdd k j) - b j)
            (probeRate (X.plan R).working) Kb 1 hKb_pos
            (fun i => ⟨(probeMemberRate_pos _ X₀ (i + q₀)).le, probeMemberRate_le _ X₀ (i + q₀)⟩)
            (fun i j => (hKb_room _ (T₀.ordinary_range (σ₀ (i + q₀))) j).1)
            exp_argument
            (fun i z j => congrFun (congrFun (htst i).ord_value z) j) _ }
    exact ⟨Tf, rfl, rfl, htst⟩

  obtain ⟨Hc, hHc_cmp, hHc⟩ := X.family_coverage R Tf0
    (fun i => (hspec0 i).rooms)
  obtain ⟨qlate, hqlate⟩ := probe_tail_ready V hA' hJ1 Hc
    (fun e he => standardKind_of_chartComparison (hHc_cmp e he))
  set q₀ := qlate + qbase
  let Tf := Tf0.reindex (fun i => i + qlate)
  let tst := Tf.test
  have hstartfloor : Tf.startFloor = seedBackstep (X.plan R).working / 2 := hstartfloor0
  have hfirst : ∀ i, UC.first ≤ i + q₀ := fun _ => by omega
  have hspec : ∀ i, ProbeTestSpec X R T₀ σ₀ X₀ UC (i + q₀) (tst i) := by
    intro i
    simpa only [tst, Tf, ControlledPacketTests.reindex, q₀, Nat.add_assoc] using hspec0 (i + qlate)

  have hThk : ∀ e ∈ Tf.threshold.comparisons, StandardKind e.1 := by
    intro e he
    change e ∈ Tf0.threshold.comparisons at he
    rw [hthreshold0] at he
    exact hT₀k e he
  have hEv : ∀ i, ∃ Ev : PacketEvaluation X.core (tst i),
      Ev.lift = (fun _ j => flagBandLift (tst i).path j) ∧
        ChartBackgroundEvaluation X.toFlagRawJet X.nodes_pos Ev := by
    intro i
    obtain ⟨_, _, Cx, hdet⟩ := (hspec i).supplied_test
    refine exists_chartEvaluation X (X.ordinary_chart R) (tst i) Cx.region_open Cx.analytic
      Cx.smallest_free hdet (hspec i).log_region Hc (hHc (i + qlate)) ?_
    intro sign j z hz e he
    rw [rateExpression_eval_eq_of_referenceLog (hspec i).path_referenceLog (hspec i).path_anchor]
    refine hqlate (i + q₀) (by omega) z.re ?_ e he
    have hre := hz.1
    rw [(tst i).geometry.common_start sign j, (hspec i).geom_commonStart] at hre
    change (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working < z.re
    linarith
  choose Ev hEvl hEvc using hEv
  have htst : ∀ i, ProbeMemberSpec X R T₀ σ₀ X₀ UC (i + q₀) (tst i) (Ev i) := by
    intro i
    exact {
      path_start := (hspec i).path_start
      path_anchor := (hspec i).path_anchor
      path_freeLog := (hspec i).path_freeLog
      path_referenceLog := (hspec i).path_referenceLog
      path_referenceBackground := (hspec i).path_referenceBackground
      ord_value := (hspec i).ord_value
      ord_start := (hspec i).ord_start
      ord_halfWidth := (hspec i).ord_halfWidth
      ord_domain := (hspec i).ord_domain
      ord_real_ref := (hspec i).ord_real_ref
      workingAnchor_eq := (hspec i).workingAnchor_eq
      geom_commonStart := (hspec i).geom_commonStart
      geom_constant := (hspec i).geom_constant
      geom_error := (hspec i).geom_error
      geom_polylog := (hspec i).geom_polylog
      geom_buffer := (hspec i).geom_buffer
      geom_sideWeight := (hspec i).geom_sideWeight
      geom_epsilon := (hspec i).geom_epsilon
      room_broad := (hspec i).room_broad
      det_background := (hspec i).det_background
      ev_lift := hEvl i
      chart_bg_eval := hEvc i
      supplied_test := by rw [hEvl i]; exact (hspec i).supplied_test
      follows_free := (hspec i).follows_free
      rooms := (hspec i).rooms
    }
  let σ : ℕ → ℕ := fun q => σ₀ (q + q₀)
  have hσ : StrictMono σ := hσ₀.comp (fun _ _ h => Nat.add_lt_add_right h q₀)
  let targets : PacketTargets X.core (X.plan R).working := probeTargets_reindex T₀ σ hσ
  let delta : ℕ → ℝ := fun q => probeMemberRate (X.plan R).working X₀ (q + q₀)
  let lead : ℕ → ℝ := fun q => ((q + q₀ : ℕ) : ℝ)
  have hlead_top : Tendsto lead atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge M
    refine eventually_atTop.2 ⟨N₀, fun q hq => ?_⟩
    have h1 : (N₀ : ℝ) ≤ ((q + q₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ ≤ q + q₀)
    exact hN₀.trans h1
  have hden1_top : Tendsto (fun q : ℕ => ((q + q₀ : ℕ) : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 hlead_top
  have hinv_zero : Tendsto (fun q : ℕ => probeRate (X.plan R).working / (((q + q₀ : ℕ) : ℝ) + 1))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden1_top
  refine ⟨R, Tf, Ev, targets, delta, lead, ?_, hjoins, hlarger_sub_K, ht_small t ht,
    fun q => probeMemberRate_pos (X.plan R).working X₀ (q + q₀), ?_,
    fun q => probeMemberRate_le (X.plan R).working X₀ (q + q₀),
    fun q => Nat.cast_nonneg (q + q₀), hlead_top, ?_,
    fun q => ((htst q).path_anchor).trans ((htst q).workingAnchor_eq).symm,
    fun q j => hT₀_ord (σ q) j, ?_, ?_, ?_⟩
  · -- SuppliedFreeFamily X Tf Ev
    refine ⟨fun q => (htst q).chart_bg_eval, fun q => (htst q).supplied_test,
      fun q => (htst q).follows_free, ?_, ?_, ⟨?_⟩, ?_, ?_, fun q => (htst q).rooms⟩
    · refine ControlledPacketTests.UniformForwardThresholds.clockFree fun H hH bk hbk => ?_
      have hHk : ∀ e ∈ H.comparisons, StandardKind e.1 := by
        intro e he
        obtain ⟨t', ht', heq⟩ := hH e he
        rw [heq]
        exact hThk t' ht'
      obtain ⟨q₃, hq₃⟩ := probe_tail_ready V hA' hJ1 H hHk
      refine ⟨q₃, fun i hi u hu e he => ?_⟩
      change (tst i).workingAnchor - bk ≤ u at hu
      change e.2 ≤ e.1.eval (tst i).path u
      rw [rateExpression_eval_eq_of_referenceLog (htst i).path_referenceLog (htst i).path_anchor]
      rw [(htst i).workingAnchor_eq] at hu
      exact hq₃ (i + q₀) (by omega) u (by
        change (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working < u
        linarith) e he
    · exact fun e he => Or.inl (standardKind_clockFree (hThk e he))
    · exact
        { start := 0
          start_bound := fun i => by
            have hstrong : (tst i).geometry.commonStart ≤ max (tst i).path.start 0 := by
              rw [(htst i).geom_commonStart, (htst i).path_start]
              exact le_max_left _ _
            exact le_trans hstrong (max_le_max (le_max_left _ _) le_rfl)
          path_bound := fun i => by
            change (tst i).path.start ≤ max ((tst i).workingAnchor - (X.plan R).working.backstep) 0
            rw [(htst i).path_start, (htst i).workingAnchor_eq]
            exact le_trans (by linarith) (le_max_left _ _)
          polylogPower := UC.polylogPower
          polylog_bound := fun i => (htst i).geom_polylog
          bufferPower := max UC.bufferPower 6
          buffer_bound := fun i => (htst i).geom_buffer
          sideWeight := max (X.plan R).working.minimumSideWeight (AimedContours.dominanceWeight F)
          side_weight_bound := fun i => le_of_eq (htst i).geom_sideWeight
          epsilon := probeCeiling (X.plan R).working
          epsilon_positive := probeCeiling_pos (X.plan R).working
          epsilon_fixed := fun i j => (htst i).geom_epsilon j }
    · refine tendsto_atTop.2 fun M => ?_
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (X₀.anchors_diverge.eventually_ge_atTop M)
      refine eventually_atTop.2 ⟨N₀, fun q hq => ?_⟩
      change M ≤ (tst q).workingAnchor
      rw [(htst q).workingAnchor_eq, V.same_anchor]
      exact hN₀ (q + q₀) (by omega)
    · intro i j u hu
      change (tst i).geometry.commonStart < u at hu
      rw [(htst i).geom_commonStart] at hu
      have H := U.estimate (i + q₀) (UC.first_after.trans (hfirst i))
      have h1 := (H.first_bounds j u (by linarith)).1
      change (tst i).path.referenceLog j u ≤ 2 * deriv ((tst i).path.referenceLog j) u
      rw [(htst i).path_referenceLog]
      unfold FreePath.rate at h1
      linarith
  · -- Tendsto delta atTop (𝓝 0)
    refine squeeze_zero (fun q => (probeMemberRate_pos (X.plan R).working X₀ (q + q₀)).le)
      (fun q => ?_) hinv_zero
    set x : ℝ := ((q + q₀ : ℕ) : ℝ) + 1
    have hx1 : 1 ≤ x := by dsimp [x]; have := Nat.cast_nonneg (α := ℝ) (q + q₀); linarith
    have hx_le_sq : x ≤ x ^ 2 := by nlinarith
    exact (probeMemberRate_le_sq (X.plan R).working X₀ (q + q₀)).trans
      (div_le_div_of_nonneg_left hρ0.le (by positivity) hx_le_sq)
  · -- Tendsto (fun q => delta q * lead q) atTop (𝓝 0)
    refine squeeze_zero
      (fun q => mul_nonneg (probeMemberRate_pos (X.plan R).working X₀ (q + q₀)).le
        (Nat.cast_nonneg (q + q₀)))
      (fun q => ?_) hinv_zero
    set x : ℝ := ((q + q₀ : ℕ) : ℝ) + 1
    have hx_pos : 0 < x := by dsimp [x]; positivity
    have hlead_le : lead q ≤ x := by dsimp [lead, x]; linarith
    calc delta q * lead q
        ≤ (probeRate (X.plan R).working / x ^ 2) * x :=
          mul_le_mul (probeMemberRate_le_sq (X.plan R).working X₀ (q + q₀)) hlead_le
            (Nat.cast_nonneg _) (by positivity)
      _ = probeRate (X.plan R).working / x := by
          rw [sq]
          field_simp [hx_pos.ne']
  · -- Target hit at workingAnchor + lead q
    intro q
    have hcenter : (tst q).workingAnchor + lead q = probeCenter X₀ (q + q₀) := by
      change (tst q).workingAnchor + ((q + q₀ : ℕ) : ℝ) = _
      rw [(htst q).workingAnchor_eq, V.same_anchor]
      rfl
    funext j
    change (tst q).input (((tst q).workingAnchor + lead q : ℝ) : ℂ) j = (T₀.point (σ q) j : ℂ)
    unfold PacketTest.input
    rw [hcenter, (htst q).ord_value, (htst q).path_freeLog, V.same_free]
    refine Fin.addCases ?_ ?_ j
    · intro j₀
      rw [Fin.append_left]
      unfold probeOrdinary
      rw [probeInterpolant_anchor]
    · intro l
      rw [Fin.append_right]
      let Q := σ₀ (q + q₀)
      have hhit : (X₀.path (q + q₀)).freeLog ((probeCenter X₀ (q + q₀) : ℝ) : ℂ) l =
          ((Real.log (T₀.flag.scale Q (F.freeNode l)) : ℝ) : ℂ) :=
        hX₀_hit (q + q₀) l
      have hlog_eq : ((Real.log (T₀.flag.scale Q (F.freeNode l)) : ℝ) : ℂ) =
          (T₀.logarithm Q (F.freeNode l)).value := by
        apply Complex.ext
        · rw [Complex.ofReal_re, T₀.flag_scale Q (F.freeNode l), Real.log_exp]
        · rw [Complex.ofReal_im, T₀.logarithm_real Q (F.freeNode l)]
      have hflag := (X.core.flag_identity true T₀.firstBand (T₀.lift Q)
        (fun i => (T₀.point Q i : ℂ)) (T₀.logarithm Q) (T₀.background Q)).1 l
      rw [hhit, hlog_eq]
      exact hflag
  · -- Lift identity
    intro q
    rw [(htst q).ev_lift]
    show flagBandLift (tst q).path X.core.firstBand = T₀.lift (σ q)
    rw [T₀.lift_real]
    unfold flagBandLift
    rw [if_pos X.core.firstBand_zero]
    rfl
  · -- Explicit linear exponential formula on ordinary.value
    intro q z j
    have hcenter : (tst q).workingAnchor + lead q = probeCenter X₀ (q + q₀) := by
      change (tst q).workingAnchor + ((q + q₀ : ℕ) : ℝ) = _
      rw [(htst q).workingAnchor_eq, V.same_anchor]
      rfl
    change (tst q).ordinary.value z j = _
    rw [(htst q).ord_value, hcenter]
    change probeInterpolant b (fun j' => T₀.point (σ q) (Fin.castAdd k j'))
      (delta q) (probeCenter X₀ (q + q₀)) z j = _
    unfold probeInterpolant
    dsimp only
    rw [hT₀_ord (σ q) j]


/- Proof sketch. The proof of `suppliedFree_probeTests` above, with the target free coordinates
read from the regime sequence `W` instead of the chart reference. (1) Add
`exists_probeTargets_along`, the copy of `exists_probeTargets_at` (this file, ProbeTargets
section) with `F_seq q := fun l => W.point q (Fin.natAdd n l)` and no tail shift: `W.admissible q`
and `X.core.real_domain_product` put `F_seq q` in `X.freeDomain` for every `q`; the reference flag
is `W.flag` (`W.flag_saturated`), and the chart identities used for `C.reference`
(`C.reference_scale`, `C.reference_background`, `C.reference_ordinary`) are replaced by
`W.flag_scale`, `W.flag_background` with `X.core.realScale_identity` and
`X.core.realBackground_identity` at `W.point q` (free-node scales by `C.free_identity` at the
ordinary part of `W.point q`, which lies in `X.core.ordinaryDomain`); the background bound of the
reference flag comes from `C.background_bounded` at that ordinary part. It returns `T₀` with
`∀ q j, T₀.point q (Fin.castAdd k j) = t j` and
`∀ q, (fun l => T₀.point q (Fin.natAdd n l)) = fun l => W.point q (Fin.natAdd n l)`.
(2) Run the proof of `suppliedFree_probeTests` with this `T₀`; the final targets are
`probeTargets_reindex T₀ σ hσ` with `σ q = σ₀ (q + q₀)` strictly increasing, so the free link
holds with `index := σ`. (3) The equations `M`: the room and `t` are as before (the hypothesis
on `t` is not used for them); the ordinary tests are the exponential returns
`b + (t − b) e^{−δ_q (z − τ_q)}` (the formula conjunct), so every equation
`∑ i, M e i (w i − b i) = 0` holds at their values: it is the equation at `t` times the scalar
`e^{−δ_q (z − τ_q)}`.
Source: 03-separation.tex:1146–1166,1288–1299,1335–1374; 02-flags.tex:288–336;
05-elimination.tex:724–727. -/
/-- Exponential probe families of selected chart tests through targets whose free coordinates
are those of a given regime sequence along a strictly increasing index, at planned requests
inside every compact neighbourhood of the germ point.
Source: 03-separation.tex:1146–1166,1288–1299,1335–1374; 02-flags.tex:288–336;
04-calculus.tex:704–790. -/
private theorem exists_probeTargets_along (X : ChartDispersal A word array E)
    (Reg : PacketRegimeWitness X.core) {R : PacketRequest m n k b} (t : Space n)
    (ht_ord : t ∈ X.core.ordinaryDomain)
    (ht_small : (fun j => (t j : ℂ)) ∈ R.ordinary.smaller) :
    ∃ T₀ : PacketTargets X.core R,
      (∀ q j, T₀.point q (Fin.castAdd k j) = t j) ∧
      (∀ q l, T₀.point q (Fin.natAdd n l) = Reg.point q (Fin.natAdd n l)) := by
  have htC : t ∈ C.ordinaryDomain :=
    E.ball_inside (Metric.ball_subset_closedBall ht_ord)
  let F_seq : ℕ → Space k := fun q l => Reg.point q (Fin.natAdd n l)
  have hF_X : ∀ q, F_seq q ∈ X.core.freeDomain := by
    intro q
    exact ((X.core.real_domain_product (Reg.point q)).mp (Reg.admissible q)).2
  have hF_C : ∀ q, F_seq q ∈ C.freeDomain :=
    fun q => X.toFlagRawJet.freeDomain_inside (hF_X q)
  let point₀ : ℕ → Space (n + k) := fun q => Fin.append t (F_seq q)
  have hpoint₀_ord : ∀ q, (fun j => point₀ q (Fin.castAdd k j)) = t := by
    intro q; funext j; exact Fin.append_left t (F_seq q) j
  have hpoint₀_free : ∀ q, (fun l => point₀ q (Fin.natAdd n l)) = F_seq q := by
    intro q; funext l; exact Fin.append_right t (F_seq q) l
  have hpoint₀_adm : ∀ q, point₀ q ∈ X.core.realDomain := by
    intro q
    rw [X.core.real_domain_product, hpoint₀_ord, hpoint₀_free]
    exact ⟨ht_ord, hF_X q⟩
  let A_ref : FlagSequence F := Reg.flag
  have hA_ref : Saturated A_ref := Reg.flag_saturated
  have hB_ref : ∀ q i, |A_ref.background q i| ≤ C.backgroundBound := by
    intro q i
    change |Reg.flag.background q i| ≤ C.backgroundBound
    rw [Reg.flag_background, X.core.realBackground_identity (Reg.point q)
      (Reg.admissible q) i]
    change |C.background (fun j => Reg.point q (Fin.castAdd k j)) i| ≤ C.backgroundBound
    have hOrd : (fun j => Reg.point q (Fin.castAdd k j)) ∈ C.ordinaryDomain :=
      E.ball_inside (Metric.ball_subset_closedBall
        ((X.core.real_domain_product (Reg.point q)).mp (Reg.admissible q) |>.1))
    have hnorm := C.background_bounded _ hOrd
    have hi := norm_le_pi_norm (C.background (fun j => Reg.point q (Fin.castAdd k j))) i
    rw [Real.norm_eq_abs] at hi
    exact hi.trans hnorm
  have href_decomp : ∀ q, Reg.point q =
      Fin.append (fun j => Reg.point q (Fin.castAdd k j)) (F_seq q) := by
    intro q
    funext r
    refine Fin.addCases (fun j => ?_) (fun l => ?_) r
    · rw [Fin.append_left]
    · rw [Fin.append_right]
  obtain ⟨A', hA'_sat, hA'_sc, hA'_bg⟩ := exists_recomputedFlag_saturated A_ref hA_ref
    C.backgroundBound hB_ref (fun q => C.scale (point₀ q)) (C.background t)
    (fun q i => C.positive t htC (F_seq q) (hF_C q) i)
    (fun q l => by
      change C.scale (Fin.append t (F_seq q)) (F.freeNode l) =
        Reg.flag.scale q (F.freeNode l)
      rw [C.free_identity t htC (F_seq q) (hF_C q) l]
      have hfree : Reg.flag.scale q (F.freeNode l) = F_seq q l := by
        rw [Reg.flag_scale, ← X.core.realScale_identity (Reg.point q) (Reg.admissible q)]
        change C.scale (Reg.point q) (F.freeNode l) = F_seq q l
        rw [href_decomp q]
        have hOrd : (fun j => Reg.point q (Fin.castAdd k j)) ∈ C.ordinaryDomain :=
          E.ball_inside (Metric.ball_subset_closedBall
            ((X.core.real_domain_product (Reg.point q)).mp (Reg.admissible q) |>.1))
        exact C.free_identity _ hOrd _ (hF_C q) l
      exact hfree.symm)
    (fun q i hi => C.dependency t htC (F_seq q) (hF_C q) i hi)
  refine ⟨{
    firstBand := X.core.firstBand
    firstBand_zero := X.core.firstBand_zero
    point := point₀
    point_admissible := hpoint₀_adm
    lift := fun q => X.core.realLift (point₀ q)
    lift_real := fun _ => rfl
    central := fun q => X.core.realCentral (point₀ q) (hpoint₀_adm q)
    logarithm := fun q i => X.core.realLogarithm (point₀ q) (hpoint₀_adm q) i
    background := fun q i => X.core.realBackground (point₀ q) (hpoint₀_adm q) i
    logarithm_real := fun q i => X.core.real_logarithm_values (point₀ q) (hpoint₀_adm q) i
    background_real := fun q i => X.core.real_background_values (point₀ q) (hpoint₀_adm q) i
    ordinary_range := fun q => by simp only [point₀, Fin.append_left]; exact ht_small
    flag := A'
    flag_saturated := hA'_sat
    flag_scale := fun q i => by
      rw [hA'_sc]
      exact X.core.realScale_identity (point₀ q) (hpoint₀_adm q) i
    flag_background := fun q i => by
      rw [hA'_bg]
      have h := X.core.realBackground_identity (point₀ q) (hpoint₀_adm q) i
      change C.background t i = (X.core.realBackground (point₀ q) (hpoint₀_adm q) i).value.re
      rw [h]
      change C.background t i = ((C.background (fun j => point₀ q (Fin.castAdd k j)) i : ℝ) : ℂ).re
      rw [Complex.ofReal_re, hpoint₀_ord] },
    ?_, ?_⟩
  · intro q j
    exact Fin.append_left t (F_seq q) j
  · intro q l
    exact Fin.append_right t (F_seq q) l

theorem suppliedFree_probeTestsAlong (X : ChartDispersal A word array E)
    (W : PacketRegimeWitness X.core) {p : ℕ} (M : Fin p → Fin n → ℝ)
    (K : Set (ComplexSpace n)) (hK : IsCompact K) (hKb : K ∈ 𝓝 (fun j => (b j : ℂ))) :
    ∃ (room : Set (Space n)) (deltaBound : ℝ), IsOpen room ∧ b ∈ room ∧ 0 < deltaBound ∧
      ∀ t ∈ room, OrdinaryConstraint b M (fun j => (t j : ℂ)) → ∃ (R : PacketRequest m n k b)
        (I : ControlledPacketTests F b (X.plan R).working ℕ)
        (Ev : ∀ q, PacketEvaluation X.core (I.test q))
        (targets : PacketTargets X.core (X.plan R).working) (delta lead : ℕ → ℝ),
        SuppliedFreeFamily X I Ev ∧
        (X.plan R).working.retainedJoins = ∅ ∧ (X.plan R).working.ordinary.larger ⊆ K ∧
        (fun j => (t j : ℂ)) ∈ (X.plan R).working.ordinary.smaller ∧
        (∀ q, 0 < delta q) ∧ Tendsto delta atTop (𝓝 0) ∧ (∀ q, delta q ≤ deltaBound) ∧
        (∀ q, 0 ≤ lead q) ∧ Tendsto lead atTop atTop ∧
        Tendsto (fun q => delta q * lead q) atTop (𝓝 0) ∧
        (∀ q, (I.test q).path.anchor = (I.test q).workingAnchor) ∧
        (∀ q j, targets.point q (Fin.castAdd k j) = t j) ∧
        (∀ q, (I.test q).input (((I.test q).workingAnchor + lead q : ℝ) : ℂ) =
          fun j => (targets.point q j : ℂ)) ∧
        (∀ q, (Ev q).lift true X.core.firstBand = targets.lift q) ∧
        (∀ q z j, (I.test q).ordinary.value z j =
          (b j : ℂ) + ((t j - b j : ℝ) : ℂ) *
            Complex.exp (-(delta q : ℂ) *
              (z - (((I.test q).workingAnchor + lead q : ℝ) : ℂ)))) ∧
        (∀ q z, OrdinaryConstraint b M ((I.test q).ordinary.value z)) ∧
        ∃ index : ℕ → ℕ, StrictMono index ∧ ∀ q,
          (fun j => targets.point q (Fin.natAdd n j)) = fun j => W.point (index q) (Fin.natAdd n j) := by
  classical
  have _ := hK
  obtain ⟨R, room, hroom_open, hb_room, hjoins, hlarger_sub_K, ht_small, ht_ord⟩ :=
    exists_probe_working_request X K hKb
  obtain ⟨hρ0, hρ1, -⟩ := probeRate_compact (X.plan R).working
  refine ⟨room, probeRate (X.plan R).working, hroom_open, hb_room, hρ0, fun t ht hM => ?_⟩
  obtain ⟨T₀, hT₀_ord, hT₀_free⟩ := exists_probeTargets_along X W t (ht_ord t ht) (ht_small t ht)
  have hB0 : 0 < seedBackstep (X.plan R).working := seedBackstep_pos (X.plan R).working
  have hB2 : seedBackstep (X.plan R).working / 2 = (X.plan R).working.backstep + 3 := by
    unfold seedBackstep; ring
  have hbs := (X.plan R).working.backstep_nonnegative
  obtain ⟨σ₀, A', hA', X₀, hσ₀, _, hX₀_glob, hX₀_dom, hX₀_hit⟩ :=
    exists_aimedPaths T₀.flag T₀.flag_saturated X.nodes_pos (seedBackstep (X.plan R).working) hB0
  obtain ⟨P, hP⟩ := exists_probeChartPaths X R T₀ σ₀ X₀
  obtain ⟨Sup, hSup⟩ := chartVariationSupply_of_probePaths X R T₀ σ₀ hA' X₀ hX₀_dom P hP
  set N := (X.plan R).working.jetOrder + (X.plan R).working.taylorOrder
  obtain ⟨J, hJ, hU⟩ := Packages.flag_path_estimates_proof hA' hB0.le X₀ N
  have hJ1 : 1 ≤ J := by omega
  obtain ⟨V, hVw, hVp, hVf, hVd⟩ := Sup.variations J
  obtain ⟨U⟩ := hU V
  obtain ⟨UC, hUC⟩ := AimedContours.exists_uniformContours_seed U hB0
    (X.plan R).working.minimumSideWeight 2 (X.plan R).working.minimumSideWeight_positive
    ⟨le_rfl, by norm_num⟩ (probeCeiling (X.plan R).working) (probeCeiling_pos (X.plan R).working)
    hA' (by omega)
  obtain ⟨Th₀, hT₀l, hT₀s, hT₀g, hT₀sg, hT₀k⟩ := exists_standardThreshold m
  let Th : RateThreshold m := Th₀
  have hThk : ∀ e ∈ Th.comparisons, StandardKind e.1 := hT₀k
  obtain ⟨Serr, hSerr⟩ := eventually_atTop.1
    ((tendsto_order.1 UC.error.tends_zero).2 (1 / 4) (by norm_num))
  set L := max (max Serr (Real.log 4)) (Real.log (UC.constant + 1)) +
    seedBackstep (X.plan R).working / 2 + 1 with hL_def
  obtain ⟨q₂, hq₂⟩ := eventually_atTop.1
    ((Hilbert16.FlagPaths.tendsto_anchorOf V).eventually_ge_atTop L)
  obtain ⟨Kb, hKb_pos, hKb_room⟩ := ordinaryRoom_bounded (X.plan R).working.ordinary
  obtain ⟨μ, Mj, hMj, hjets⟩ := probeJet_bounds hρ0 hρ1 Kb
  set qbase := max UC.first q₂
  obtain ⟨Tf0, hthreshold0, hstartfloor0, hspec0⟩ :
      ∃ Tf0 : ControlledPacketTests F b (X.plan R).working ℕ,
        Tf0.threshold = Th ∧
        Tf0.startFloor = seedBackstep (X.plan R).working / 2 ∧
        ∀ i, ProbeTestSpec X R T₀ σ₀ X₀ UC (i + qbase) (Tf0.test i) := by
    let q₀ := qbase
    have hfirst : ∀ i, UC.first ≤ i + q₀ := fun _ => by omega
    have hlate : ∀ i, L ≤ (V.path (i + q₀)).anchor := by
      intro i
      simpa [Hilbert16.FlagPaths.anchorOf] using hq₂ (i + q₀) (by omega)
    have hmem : ∀ i, ∃ tst : PacketTest F n b (X.plan R).working,
        ProbeTestSpec X R T₀ σ₀ X₀ UC (i + q₀) tst := by
      intro i
      have hL' := hlate i
      have hmx1 := le_max_left (max Serr (Real.log 4)) (Real.log (UC.constant + 1))
      have hmx2 := le_max_right (max Serr (Real.log 4)) (Real.log (UC.constant + 1))
      have hmx3 := le_max_left Serr (Real.log 4)
      have hmx4 := le_max_right Serr (Real.log 4)
      have hC0 := UC.constant_positive
      refine exists_probeTest X R T₀ σ₀ hA' X₀ hX₀_glob P hP Sup hSup V hVw hVp hVf hVd U UC hUC
        (i + q₀) (hfirst i) ?_ ?_ ?_
      · intro u hu
        exact hSerr u (by linarith)
      · calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
          _ ≤ _ := Real.exp_le_exp.2 (by linarith)
      · calc UC.constant < UC.constant + 1 := by linarith
          _ = Real.exp (Real.log (UC.constant + 1)) := (Real.exp_log (by linarith)).symm
          _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    choose tst htst using hmem
    have hjet : ∀ i j r, r ≤ (X.plan R).working.jetOrder → ∀ u : ℝ,
        (u : ℂ) ∈ (tst i).ordinary.domain →
        ‖realJet r (fun v => ((tst i).ordinary.real_reference v j : ℂ)) u‖ ≤ Mj ∧
        (0 < r → ‖realJet r (fun v => ((tst i).ordinary.real_reference v j : ℂ)) u‖ ≤
          μ.value u) := by
      intro i j r _hr u hu
      rw [(htst i).ord_domain] at hu
      have hu_re : (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working / 2 - 1 < u := by
        have := hu.1; simp only [Complex.ofReal_re] at this; linarith
      have hanch : (V.path (i + q₀)).anchor = (X₀.path (i + q₀)).anchor :=
        V.same_anchor (i + q₀)
      rw [hanch] at hu_re
      set δ := probeMemberRate (X.plan R).working X₀ (i + q₀)
      set τ := probeCenter X₀ (i + q₀)
      have hδpos : 0 < δ := probeMemberRate_pos (X.plan R).working X₀ (i + q₀)
      have hδ_tau : δ ≤ probeRate (X.plan R).working / (1 + |τ|) :=
        probeMemberRate_le_tau (X.plan R).working X₀ (i + q₀)
      have hδB : δ * (seedBackstep (X.plan R).working + 2 + ((i + q₀ : ℕ) : ℝ)) ≤
          probeRate (X.plan R).working :=
        probeMemberRate_mul_backstep_le (X.plan R).working X₀ (i + q₀)
      have hexp_arg : -δ * (u - τ) ≤ 1 := by
        have hgap : -(seedBackstep (X.plan R).working + 2 + ((i + q₀ : ℕ) : ℝ)) < u - τ := by
          dsimp [τ, probeCenter]
          linarith
        have hmul : -δ * (u - τ) ≤ δ * (seedBackstep (X.plan R).working + 2 + ((i + q₀ : ℕ) : ℝ)) := by
          nlinarith [hδpos.le]
        exact hmul.trans (hδB.trans hρ1)
      rw [(htst i).ord_real_ref]
      have hbd := hKb_room _ (T₀.ordinary_range (σ₀ (i + q₀))) j
      exact hjets (b j) (T₀.point (σ₀ (i + q₀)) (Fin.castAdd k j) - b j) τ δ
        hδpos hδ_tau hbd.2 hbd.1 r u hexp_arg
    obtain ⟨VT, hVTw, hVTp, hVTf, hVTd⟩ := Sup.variations (X.plan R).working.taylorOrder
    have hVTV : ∀ q, VT.path q = V.path q := fun q => by rw [hVTp, hVp]
    have hVTw' : VT.width = V.width := by rw [hVTw, hVw]
    have hbgdom : ∀ i sign j l, ((tst i).geometry.room sign j).domain ⊆
        (VT.background (i + q₀) sign j l).domain := by
      intro i sign j l z hz
      have h2 := VT.background_domain (i + q₀)
        ((hVTf.trans hVf.symm).le.trans (U.first_after.trans (UC.first_after.trans (hfirst i))))
        sign j l
      rw [hVTV, hVTw'] at h2
      exact h2 ((htst i).room_broad sign j hz)
    have hbgval : ∀ i sign j l, Set.EqOn (VT.background (i + q₀) sign j l).value
        (fun z => ((tst i).geometry.determination sign j).background z l)
        ((tst i).geometry.room sign j).domain := by
      intro i sign j l z hz
      have hr : z ∈ angularRange (VT.path (i + q₀)) j VT.width
          ((VT.path (i + q₀)).anchor - seedBackstep (X.plan R).working) := by
        rw [hVTV, hVTw']; exact (htst i).room_broad sign j hz
      have h3 : (VT.background (i + q₀) sign j l).value z =
          (VT.determination (i + q₀) sign j).background z l :=
        VT.current_background _
          ((hVTf.trans hVf.symm).le.trans (U.first_after.trans (UC.first_after.trans (hfirst i))))
          sign j l hr
      show (VT.background (i + q₀) sign j l).value z =
        ((tst i).geometry.determination sign j).background z l
      rw [h3, (htst i).det_background sign j z hz l, hVTd]
      rfl
    have hbgref : ∀ i sign j l u, (VT.background (i + q₀) sign j l).reference u =
        ((tst i).path.referenceBackground u l : ℂ) := by
      intro i sign j l u
      rw [VT.real_background, hVTV, (htst i).path_referenceBackground]
    have hret : ∀ W' : Set (Space n), IsOpen W' → b ∈ W' → ∀ i, ∃ start : ℝ, ∀ u, start ≤ u →
        (tst i).ordinary.real_reference u ∈ W' := by
      intro W' hW' hb i
      set δ := probeMemberRate (X.plan R).working X₀ (i + q₀)
      set τ := probeCenter X₀ (i + q₀)
      have hδ0 : 0 < δ := probeMemberRate_pos (X.plan R).working X₀ (i + q₀)
      have hlim : Tendsto (fun u => (tst i).ordinary.real_reference u) atTop (𝓝 b) := by
        rw [(htst i).ord_real_ref]
        refine tendsto_pi_nhds.2 fun j => ?_
        have h2 := tendsto_probeExp_real hδ0 τ
        have h3 := (tendsto_const_nhds (x := b j)).add
          ((tendsto_const_nhds (x := T₀.point (σ₀ (i + q₀))
            (Fin.castAdd k j) - b j)).mul h2)
        simpa using h3
      obtain ⟨S, hS⟩ := eventually_atTop.1 (hlim.eventually (hW'.mem_nhds hb))
      exact ⟨S, hS⟩
    let strips (i : ℕ) : OrdinaryRoomStripData (tst i) :=
      ⟨fun z hz _ hw => by
        rw [(htst i).geom_commonStart] at hz
        rw [(htst i).ord_halfWidth] at hw
        rw [(htst i).ord_domain]
        exact ⟨by linarith, hw⟩,
      fun sign j z hz => by
        have inside := ((tst i).room_ordinary_range hz).1
        rw [(htst i).ord_domain] at inside
        rw [(htst i).ord_halfWidth]
        exact inside.2⟩
    have exp_argument (i : ℕ) (z : ℂ) (hz : z ∈ (tst i).ordinary.domain) :
        -probeMemberRate (X.plan R).working X₀ (i + q₀) *
            (z.re - probeCenter X₀ (i + q₀)) ≤ 1 := by
      rw [(htst i).ord_domain] at hz
      have hz_re : (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working / 2 - 1 < z.re := by have := hz.1; linarith
      rw [V.same_anchor (i + q₀)] at hz_re
      have hδpos := probeMemberRate_pos (X.plan R).working X₀ (i + q₀)
      have hδB := probeMemberRate_mul_backstep_le (X.plan R).working X₀ (i + q₀)
      have hB := seedBackstep_pos (X.plan R).working
      have hgap : -(seedBackstep (X.plan R).working + 2 + ((i + q₀ : ℕ) : ℝ)) <
          z.re - probeCenter X₀ (i + q₀) := by
        simp only [probeCenter]
        linarith
      have hmul : -probeMemberRate (X.plan R).working X₀ (i + q₀) *
            (z.re - probeCenter X₀ (i + q₀)) ≤
          probeMemberRate (X.plan R).working X₀ (i + q₀) *
            (seedBackstep (X.plan R).working + 2 + ((i + q₀ : ℕ) : ℝ)) := by
        nlinarith
      exact hmul.trans (hδB.trans hρ1)
    let Tf : ControlledPacketTests F b (X.plan R).working ℕ :=
      { test := tst
        ordinary_forward_strip := fun i => (strips i).forward
        ordinary_room_width := fun i => (strips i).width
        startFloor := seedBackstep (X.plan R).working / 2
        start_floor := fun i sign j _ => by
          rw [(tst i).geometry.common_start sign j, (htst i).geom_commonStart, (htst i).path_anchor]
          unfold seedBackstep; linarith [(X.plan R).working.backstep_positive]
        anchorFloor := -L
        anchor_floor := fun i => by
          rw [neg_neg, (htst i).path_anchor]
          exact hlate i
        polylogBound := UC.polylogPower
        polylog_bound := fun i => (htst i).geom_polylog
        bufferBound := max UC.bufferPower 6
        buffer_bound := fun i => (htst i).geom_buffer
        free_rules := fun i => (htst i).follows_free
        cap_control := FamilyCapControl.of_variation hA' V tst (fun i => i + q₀)
          (fun i => (htst i).path_freeLog) (fun i => (htst i).path_anchor) (by
            change (X.plan R).working.backstep ≤ 2 * ((X.plan R).working.backstep + 3)
            linarith only [(X.plan R).working.backstep_nonnegative])
        commonBound := max (max Mj UC.constant) VT.constant
        commonBound_positive := lt_of_lt_of_le hMj (le_trans (le_max_left _ _) (le_max_left _ _))
        smallJets := fun _ => μ
        threshold := Th
        logarithm_comparisons := fun j => by
          obtain ⟨e, he, h⟩ := hT₀l j; exact ⟨e, he, h⟩
        speed_comparisons := fun j => by
          obtain ⟨e, he, h⟩ := hT₀s j; exact ⟨e, he, h⟩
        gap_comparisons := fun i j hij => by
          obtain ⟨e, he, h⟩ := hT₀g i j hij; exact ⟨e, he, h⟩
        speed_gap_comparisons := fun i j hij => by
          obtain ⟨e, he, h⟩ := hT₀sg i j hij; exact ⟨e, he, h⟩
        comparisons_diverge := fun i e he => by
          rw [rateExpression_eval_eq_of_referenceLog (htst i).path_referenceLog (htst i).path_anchor]
          exact standardKind_diverges (U.estimate (i + q₀) (UC.first_after.trans (hfirst i)))
            (hThk e he)
        ordinary_jet_bound := fun i j r hr u hu _ =>
          ((hjet i j r hr u hu).1).trans (le_trans (le_max_left _ _) (le_max_left _ _))
        positive_jet_small := fun _ i j r hr0 hr u hu _ _ => (hjet i j r hr u hu).2 hr0
        backgroundControl := fun i sign j l => VT.background (i + q₀) sign j l
        background_domain := fun i sign j l _ hz => hbgdom i sign j l hz.1
        background_value := hbgval
        background_reference := hbgref
        background_bound := fun _ _ _ _ =>
          (VT.background_bound _ _ _ _).trans (le_max_right _ _)
        geometry_bound := fun i =>
          (htst i).geom_constant.trans (le_trans (le_max_right _ _) (le_max_left _ _))
        geometry_error := UC.error
        geometry_error_bound := fun i u _ => (htst i).geom_error u
        individual_return := hret
        ordinary_room_growth := OrdinaryRoomGrowth.of_exp_ordinary tst Th (max UC.bufferPower 6)
          (fun i => (htst i).geom_buffer) (fun i => probeMemberRate (X.plan R).working X₀ (i + q₀))
          (fun i => probeCenter X₀ (i + q₀)) (fun i j => T₀.point (σ₀ (i + q₀)) (Fin.castAdd k j) - b j)
          (probeRate (X.plan R).working) Kb 1 (fun i => (probeMemberRate_pos _ X₀ (i + q₀)).le)
          (fun i => probeMemberRate_le _ X₀ (i + q₀))
          (fun i j => (hKb_room _ (T₀.ordinary_range (σ₀ (i + q₀))) j).1)
          exp_argument
          (fun i z => congrFun (htst i).ord_value z)
        ordinary_room_drift := OrdinaryRoomDrift.of_exp_ordinary tst
          (fun i => probeMemberRate (X.plan R).working X₀ (i + q₀))
          (fun i => probeCenter X₀ (i + q₀)) (fun i j => T₀.point (σ₀ (i + q₀)) (Fin.castAdd k j) - b j)
          (probeRate (X.plan R).working) Kb 1 (fun i => (probeMemberRate_pos _ X₀ (i + q₀)).le)
          (fun i => probeMemberRate_le _ X₀ (i + q₀))
          (fun i j => (hKb_room _ (T₀.ordinary_range (σ₀ (i + q₀))) j).1)
          exp_argument
          (fun i z => congrFun (htst i).ord_value z)
          (fun i => (htst i).ord_real_ref)
        ordinary_derivative_taylor :=
          OrdinaryDerivativeTaylor.of_exponential tst strips
            (fun i => probeMemberRate (X.plan R).working X₀ (i + q₀))
            (fun i => probeCenter X₀ (i + q₀)) (fun i j => T₀.point (σ₀ (i + q₀)) (Fin.castAdd k j) - b j)
            (probeRate (X.plan R).working) Kb 1 hKb_pos
            (fun i => ⟨(probeMemberRate_pos _ X₀ (i + q₀)).le, probeMemberRate_le _ X₀ (i + q₀)⟩)
            (fun i j => (hKb_room _ (T₀.ordinary_range (σ₀ (i + q₀))) j).1)
            exp_argument
            (fun i z j => congrFun (congrFun (htst i).ord_value z) j) _ }
    exact ⟨Tf, rfl, rfl, htst⟩

  obtain ⟨Hc, hHc_cmp, hHc⟩ := X.family_coverage R Tf0
    (fun i => (hspec0 i).rooms)
  obtain ⟨qlate, hqlate⟩ := probe_tail_ready V hA' hJ1 Hc
    (fun e he => standardKind_of_chartComparison (hHc_cmp e he))
  set q₀ := qlate + qbase
  let Tf := Tf0.reindex (fun i => i + qlate)
  let tst := Tf.test
  have hstartfloor : Tf.startFloor = seedBackstep (X.plan R).working / 2 := hstartfloor0
  have hfirst : ∀ i, UC.first ≤ i + q₀ := fun _ => by omega
  have hspec : ∀ i, ProbeTestSpec X R T₀ σ₀ X₀ UC (i + q₀) (tst i) := by
    intro i
    simpa only [tst, Tf, ControlledPacketTests.reindex, q₀, Nat.add_assoc] using hspec0 (i + qlate)

  have hThk : ∀ e ∈ Tf.threshold.comparisons, StandardKind e.1 := by
    intro e he
    change e ∈ Tf0.threshold.comparisons at he
    rw [hthreshold0] at he
    exact hT₀k e he
  have hEv : ∀ i, ∃ Ev : PacketEvaluation X.core (tst i),
      Ev.lift = (fun _ j => flagBandLift (tst i).path j) ∧
        ChartBackgroundEvaluation X.toFlagRawJet X.nodes_pos Ev := by
    intro i
    obtain ⟨_, _, Cx, hdet⟩ := (hspec i).supplied_test
    refine exists_chartEvaluation X (X.ordinary_chart R) (tst i) Cx.region_open Cx.analytic
      Cx.smallest_free hdet (hspec i).log_region Hc (hHc (i + qlate)) ?_
    intro sign j z hz e he
    rw [rateExpression_eval_eq_of_referenceLog (hspec i).path_referenceLog (hspec i).path_anchor]
    refine hqlate (i + q₀) (by omega) z.re ?_ e he
    have hre := hz.1
    rw [(tst i).geometry.common_start sign j, (hspec i).geom_commonStart] at hre
    change (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working < z.re
    linarith
  choose Ev hEvl hEvc using hEv
  have htst : ∀ i, ProbeMemberSpec X R T₀ σ₀ X₀ UC (i + q₀) (tst i) (Ev i) := by
    intro i
    exact {
      path_start := (hspec i).path_start
      path_anchor := (hspec i).path_anchor
      path_freeLog := (hspec i).path_freeLog
      path_referenceLog := (hspec i).path_referenceLog
      path_referenceBackground := (hspec i).path_referenceBackground
      ord_value := (hspec i).ord_value
      ord_start := (hspec i).ord_start
      ord_halfWidth := (hspec i).ord_halfWidth
      ord_domain := (hspec i).ord_domain
      ord_real_ref := (hspec i).ord_real_ref
      workingAnchor_eq := (hspec i).workingAnchor_eq
      geom_commonStart := (hspec i).geom_commonStart
      geom_constant := (hspec i).geom_constant
      geom_error := (hspec i).geom_error
      geom_polylog := (hspec i).geom_polylog
      geom_buffer := (hspec i).geom_buffer
      geom_sideWeight := (hspec i).geom_sideWeight
      geom_epsilon := (hspec i).geom_epsilon
      room_broad := (hspec i).room_broad
      det_background := (hspec i).det_background
      ev_lift := hEvl i
      chart_bg_eval := hEvc i
      supplied_test := by rw [hEvl i]; exact (hspec i).supplied_test
      follows_free := (hspec i).follows_free
      rooms := (hspec i).rooms
    }
  let σ : ℕ → ℕ := fun q => σ₀ (q + q₀)
  have hσ : StrictMono σ := hσ₀.comp (fun _ _ h => Nat.add_lt_add_right h q₀)
  let targets : PacketTargets X.core (X.plan R).working := probeTargets_reindex T₀ σ hσ
  let delta : ℕ → ℝ := fun q => probeMemberRate (X.plan R).working X₀ (q + q₀)
  let lead : ℕ → ℝ := fun q => ((q + q₀ : ℕ) : ℝ)
  have hlead_top : Tendsto lead atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge M
    refine eventually_atTop.2 ⟨N₀, fun q hq => ?_⟩
    have h1 : (N₀ : ℝ) ≤ ((q + q₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ ≤ q + q₀)
    exact hN₀.trans h1
  have hden1_top : Tendsto (fun q : ℕ => ((q + q₀ : ℕ) : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 hlead_top
  have hinv_zero : Tendsto (fun q : ℕ => probeRate (X.plan R).working / (((q + q₀ : ℕ) : ℝ) + 1))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden1_top
  have hformula : ∀ q z j, (tst q).ordinary.value z j =
      (b j : ℂ) + ((t j - b j : ℝ) : ℂ) *
        Complex.exp (-(delta q : ℂ) *
          (z - (((tst q).workingAnchor + lead q : ℝ) : ℂ))) := by
    intro q z j
    have hcenter : (tst q).workingAnchor + lead q = probeCenter X₀ (q + q₀) := by
      change (tst q).workingAnchor + ((q + q₀ : ℕ) : ℝ) = _
      rw [(htst q).workingAnchor_eq, V.same_anchor]
      rfl
    change (tst q).ordinary.value z j = _
    rw [(htst q).ord_value, hcenter]
    change probeInterpolant b (fun j' => T₀.point (σ q) (Fin.castAdd k j'))
      (delta q) (probeCenter X₀ (q + q₀)) z j = _
    unfold probeInterpolant
    dsimp only
    rw [hT₀_ord (σ q) j]
  refine ⟨R, Tf, Ev, targets, delta, lead, ?_, hjoins, hlarger_sub_K, ht_small t ht,
    fun q => probeMemberRate_pos (X.plan R).working X₀ (q + q₀), ?_,
    fun q => probeMemberRate_le (X.plan R).working X₀ (q + q₀),
    fun q => Nat.cast_nonneg (q + q₀), hlead_top, ?_,
    fun q => ((htst q).path_anchor).trans ((htst q).workingAnchor_eq).symm,
    fun q j => hT₀_ord (σ q) j, ?_, ?_, hformula, ?_, ?_⟩
  · -- SuppliedFreeFamily X Tf Ev
    refine ⟨fun q => (htst q).chart_bg_eval, fun q => (htst q).supplied_test,
      fun q => (htst q).follows_free, ?_, ?_, ⟨?_⟩, ?_, ?_, fun q => (htst q).rooms⟩
    · refine ControlledPacketTests.UniformForwardThresholds.clockFree fun H hH bk hbk => ?_
      have hHk : ∀ e ∈ H.comparisons, StandardKind e.1 := by
        intro e he
        obtain ⟨t', ht', heq⟩ := hH e he
        rw [heq]
        exact hThk t' ht'
      obtain ⟨q₃, hq₃⟩ := probe_tail_ready V hA' hJ1 H hHk
      refine ⟨q₃, fun i hi u hu e he => ?_⟩
      change (tst i).workingAnchor - bk ≤ u at hu
      change e.2 ≤ e.1.eval (tst i).path u
      rw [rateExpression_eval_eq_of_referenceLog (htst i).path_referenceLog (htst i).path_anchor]
      rw [(htst i).workingAnchor_eq] at hu
      exact hq₃ (i + q₀) (by omega) u (by
        change (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working < u
        linarith) e he
    · exact fun e he => Or.inl (standardKind_clockFree (hThk e he))
    · exact
        { start := 0
          start_bound := fun i => by
            have hstrong : (tst i).geometry.commonStart ≤ max (tst i).path.start 0 := by
              rw [(htst i).geom_commonStart, (htst i).path_start]
              exact le_max_left _ _
            exact le_trans hstrong (max_le_max (le_max_left _ _) le_rfl)
          path_bound := fun i => by
            change (tst i).path.start ≤ max ((tst i).workingAnchor - (X.plan R).working.backstep) 0
            rw [(htst i).path_start, (htst i).workingAnchor_eq]
            exact le_trans (by linarith) (le_max_left _ _)
          polylogPower := UC.polylogPower
          polylog_bound := fun i => (htst i).geom_polylog
          bufferPower := max UC.bufferPower 6
          buffer_bound := fun i => (htst i).geom_buffer
          sideWeight := max (X.plan R).working.minimumSideWeight (AimedContours.dominanceWeight F)
          side_weight_bound := fun i => le_of_eq (htst i).geom_sideWeight
          epsilon := probeCeiling (X.plan R).working
          epsilon_positive := probeCeiling_pos (X.plan R).working
          epsilon_fixed := fun i j => (htst i).geom_epsilon j }
    · refine tendsto_atTop.2 fun M => ?_
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (X₀.anchors_diverge.eventually_ge_atTop M)
      refine eventually_atTop.2 ⟨N₀, fun q hq => ?_⟩
      change M ≤ (tst q).workingAnchor
      rw [(htst q).workingAnchor_eq, V.same_anchor]
      exact hN₀ (q + q₀) (by omega)
    · intro i j u hu
      change (tst i).geometry.commonStart < u at hu
      rw [(htst i).geom_commonStart] at hu
      have H := U.estimate (i + q₀) (UC.first_after.trans (hfirst i))
      have h1 := (H.first_bounds j u (by linarith)).1
      change (tst i).path.referenceLog j u ≤ 2 * deriv ((tst i).path.referenceLog j) u
      rw [(htst i).path_referenceLog]
      unfold FreePath.rate at h1
      linarith
  · -- Tendsto delta atTop (𝓝 0)
    refine squeeze_zero (fun q => (probeMemberRate_pos (X.plan R).working X₀ (q + q₀)).le)
      (fun q => ?_) hinv_zero
    set x : ℝ := ((q + q₀ : ℕ) : ℝ) + 1
    have hx1 : 1 ≤ x := by dsimp [x]; have := Nat.cast_nonneg (α := ℝ) (q + q₀); linarith
    have hx_le_sq : x ≤ x ^ 2 := by nlinarith
    exact (probeMemberRate_le_sq (X.plan R).working X₀ (q + q₀)).trans
      (div_le_div_of_nonneg_left hρ0.le (by positivity) hx_le_sq)
  · -- Tendsto (fun q => delta q * lead q) atTop (𝓝 0)
    refine squeeze_zero
      (fun q => mul_nonneg (probeMemberRate_pos (X.plan R).working X₀ (q + q₀)).le
        (Nat.cast_nonneg (q + q₀)))
      (fun q => ?_) hinv_zero
    set x : ℝ := ((q + q₀ : ℕ) : ℝ) + 1
    have hx_pos : 0 < x := by dsimp [x]; positivity
    have hlead_le : lead q ≤ x := by dsimp [lead, x]; linarith
    calc delta q * lead q
        ≤ (probeRate (X.plan R).working / x ^ 2) * x :=
          mul_le_mul (probeMemberRate_le_sq (X.plan R).working X₀ (q + q₀)) hlead_le
            (Nat.cast_nonneg _) (by positivity)
      _ = probeRate (X.plan R).working / x := by
          rw [sq]
          field_simp [hx_pos.ne']
  · -- Target hit at workingAnchor + lead q
    intro q
    have hcenter : (tst q).workingAnchor + lead q = probeCenter X₀ (q + q₀) := by
      change (tst q).workingAnchor + ((q + q₀ : ℕ) : ℝ) = _
      rw [(htst q).workingAnchor_eq, V.same_anchor]
      rfl
    funext j
    change (tst q).input (((tst q).workingAnchor + lead q : ℝ) : ℂ) j = (T₀.point (σ q) j : ℂ)
    unfold PacketTest.input
    rw [hcenter, (htst q).ord_value, (htst q).path_freeLog, V.same_free]
    refine Fin.addCases ?_ ?_ j
    · intro j₀
      rw [Fin.append_left]
      unfold probeOrdinary
      rw [probeInterpolant_anchor]
    · intro l
      rw [Fin.append_right]
      let Q := σ₀ (q + q₀)
      have hhit : (X₀.path (q + q₀)).freeLog ((probeCenter X₀ (q + q₀) : ℝ) : ℂ) l =
          ((Real.log (T₀.flag.scale Q (F.freeNode l)) : ℝ) : ℂ) :=
        hX₀_hit (q + q₀) l
      have hlog_eq : ((Real.log (T₀.flag.scale Q (F.freeNode l)) : ℝ) : ℂ) =
          (T₀.logarithm Q (F.freeNode l)).value := by
        apply Complex.ext
        · rw [Complex.ofReal_re, T₀.flag_scale Q (F.freeNode l), Real.log_exp]
        · rw [Complex.ofReal_im, T₀.logarithm_real Q (F.freeNode l)]
      have hflag := (X.core.flag_identity true T₀.firstBand (T₀.lift Q)
        (fun i => (T₀.point Q i : ℂ)) (T₀.logarithm Q) (T₀.background Q)).1 l
      rw [hhit, hlog_eq]
      exact hflag
  · -- Lift identity
    intro q
    rw [(htst q).ev_lift]
    show flagBandLift (tst q).path X.core.firstBand = T₀.lift (σ q)
    rw [T₀.lift_real]
    unfold flagBandLift
    rw [if_pos X.core.firstBand_zero]
    rfl
  · -- OrdinaryConstraint is preserved by the scalar exponential return.
    intro q z e
    have hMt := hM e
    change ∑ i, (M e i : ℂ) * ((t i : ℂ) - (b i : ℂ)) = 0 at hMt
    change ∑ i, (M e i : ℂ) * ((tst q).ordinary.value z i - (b i : ℂ)) = 0
    calc
      ∑ i, (M e i : ℂ) * ((tst q).ordinary.value z i - (b i : ℂ)) =
          Complex.exp (-(delta q : ℂ) *
            (z - (((tst q).workingAnchor + lead q : ℝ) : ℂ))) *
            ∑ i, (M e i : ℂ) * ((t i : ℂ) - (b i : ℂ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [hformula q z i, Complex.ofReal_sub]
        ring
      _ = 0 := by rw [hMt]; simp
  · refine ⟨σ, hσ, ?_⟩
    intro q
    funext j
    change T₀.point (σ q) (Fin.natAdd n j) = W.point (σ q) (Fin.natAdd n j)
    exact hT₀_free (σ q) j


/-- The rate of the `q`-th probe is at most `1/2` over its backward allowance plus its lead. -/
private theorem probeMemberRate_half_bound (W : PacketRequest m n k b) {A' : FlagSequence F}
    {B : ℝ} (X₀ : ExplicitFlagPaths A' B) (q : ℕ) :
    probeMemberRate W X₀ q * ((q : ℝ) + seedBackstep W / 2 + 1) ≤ 1 / 2 := by
  have hρ := probeRate_compact W
  have hq : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hB : 0 < seedBackstep W := seedBackstep_pos W
  have hD0 := probeMemberRate_denom_pos W X₀ q
  have hs0 : (0 : ℝ) ≤ seedBackstep W + 2 + (q : ℝ) := by linarith
  have hD : 2 * (seedBackstep W + 2 + (q : ℝ)) ≤
      1 + |probeCenter X₀ q| + (seedBackstep W + 2 + (q : ℝ)) ^ 2 := by
    have := abs_nonneg (probeCenter X₀ q)
    nlinarith
  have hX : (q : ℝ) + seedBackstep W / 2 + 1 ≤ seedBackstep W + 2 + (q : ℝ) := by linarith
  have h1 : probeRate W * ((q : ℝ) + seedBackstep W / 2 + 1) ≤
      probeRate W * (seedBackstep W + 2 + (q : ℝ)) :=
    mul_le_mul_of_nonneg_left hX hρ.1.le
  have h2 : probeRate W * (seedBackstep W + 2 + (q : ℝ)) ≤ seedBackstep W + 2 + (q : ℝ) := by
    have := mul_le_mul_of_nonneg_right hρ.2.1 hs0
    linarith
  unfold probeMemberRate
  rw [div_mul_eq_mul_div, div_le_iff₀ hD0]
  linarith

/-- The real jets of the exponential probe `u ↦ exp (-δ (u - c))`. -/
private theorem probe_realJet_eq (δ c : ℝ) (h : ℕ) (u : ℝ) :
    realJet h (fun w : ℝ => ((0 + 1 * Real.exp (-δ * (w - c)) : ℝ) : ℂ)) u =
      (((-δ) ^ h * Real.exp (-δ * (u - c)) : ℝ) : ℂ) := by
  cases h with
  | zero => simp [realJet]
  | succ r =>
    rw [realJet_probeRef 0 1 δ c r u]
    congr 1
    ring

/-- `exp (1 / 2) ≤ 2`. -/
private theorem exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h1 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have h2 := Real.exp_one_lt_d9
  nlinarith [Real.exp_pos (1 / 2)]

/-- Taylor remainder of the exponential probe `e^{-δ (z - c)}` at a real point, in the imaginary
direction: at most `6 |v|^(M+1)` when `δ ≤ 1`, `|v| < 1` and the real exponent is at most `1/2`. -/
private theorem probeExp_taylor_remainder (δ c u v : ℝ) (M : ℕ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hv : |v| < 1) (hE : -δ * (u - c) ≤ 1 / 2) :
    ‖Complex.exp (-(δ : ℂ) * ((u : ℂ) + Complex.I * (v : ℂ) - (c : ℂ))) -
      ∑ h ∈ Finset.range (M + 1), (Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) *
        (((-δ) ^ h * Real.exp (-δ * (u - c)) : ℝ) : ℂ)‖ ≤ 6 * |v| ^ (M + 1) := by
  have hEnn : 0 ≤ Real.exp (-δ * (u - c)) := (Real.exp_pos _).le
  have hE2 : Real.exp (-δ * (u - c)) ≤ 2 :=
    (Real.exp_le_exp.2 hE).trans exp_half_le_two
  set x : ℂ := -(δ : ℂ) * (Complex.I * (v : ℂ)) with hx
  have hxn : ‖x‖ = δ * |v| := by
    rw [hx, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hδ0.le, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hxv : ‖x‖ ≤ |v| := by
    rw [hxn]; exact mul_le_of_le_one_left (abs_nonneg v) hδ1
  have hsplit : -(δ : ℂ) * ((u : ℂ) + Complex.I * (v : ℂ) - (c : ℂ)) =
      ((-δ * (u - c) : ℝ) : ℂ) + x := by
    rw [hx]; push_cast; ring
  have hexp : Complex.exp (-(δ : ℂ) * ((u : ℂ) + Complex.I * (v : ℂ) - (c : ℂ))) =
      ((Real.exp (-δ * (u - c)) : ℝ) : ℂ) * Complex.exp x := by
    rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp]
  have hsum : ∑ h ∈ Finset.range (M + 1), (Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) *
        (((-δ) ^ h * Real.exp (-δ * (u - c)) : ℝ) : ℂ) =
      ((Real.exp (-δ * (u - c)) : ℝ) : ℂ) *
        ∑ h ∈ Finset.range (M + 1), x ^ h / (h.factorial : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [hx, mul_pow]
    push_cast
    ring
  rw [hexp, hsum, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hEnn]
  have hnorm := Complex.norm_exp_sub_sum_le_norm_mul_exp x (M + 1)
  have h1 : ‖x‖ ^ (M + 1) ≤ |v| ^ (M + 1) := pow_le_pow_left₀ (norm_nonneg _) hxv _
  have h2 : Real.exp ‖x‖ ≤ 3 := by
    have h3 : Real.exp ‖x‖ ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
    have h4 := Real.exp_one_lt_d9
    linarith
  calc Real.exp (-δ * (u - c)) *
        ‖Complex.exp x - ∑ h ∈ Finset.range (M + 1), x ^ h / (h.factorial : ℂ)‖
      ≤ Real.exp (-δ * (u - c)) * (‖x‖ ^ (M + 1) * Real.exp ‖x‖) :=
        mul_le_mul_of_nonneg_left hnorm hEnn
    _ ≤ 2 * (|v| ^ (M + 1) * 3) :=
        mul_le_mul hE2 (mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity))
          (by positivity) (by norm_num)
    _ = 6 * |v| ^ (M + 1) := by ring

/-- The window of a probe is a neighbourhood of its own germ: a request that extends a prescribed
request without retained joins, with an open neighbourhood of `b` inside the prescribed smaller
ordinary room and inside `K`. -/
private theorem exists_probe_working_request_at (X : ChartDispersal A word array E)
    (R₀ : PacketRequest m n k b) (hR₀ : R₀.retainedJoins = ∅)
    (K : Set (ComplexSpace n)) (hKb : K ∈ 𝓝 (fun j => (b j : ℂ))) :
    ∃ (R : PacketRequest m n k b) (room : Set (Space n)),
      R₀.GrowthExtension R ∧ IsOpen room ∧ b ∈ room ∧
      (X.plan R).working.retainedJoins = ∅ ∧
      (X.plan R).working.ordinary.larger ⊆ K ∧
      (∀ t ∈ room, (fun j => (t j : ℂ)) ∈ (X.plan R).working.ordinary.smaller) ∧
      ∀ t ∈ room, t ∈ X.core.ordinaryDomain := by
  have hnhds : K ∩ R₀.ordinary.smaller ∈ 𝓝 (fun j => (b j : ℂ)) :=
    Filter.inter_mem hKb (R₀.ordinary.smaller_open.mem_nhds R₀.ordinary.contains_germ)
  obtain ⟨ε, hε, hεK⟩ := Metric.mem_nhds_iff.mp hnhds
  have hr : 0 < ε / 4 := by positivity
  let R : PacketRequest m n k b := { R₀ with ordinary := probeBallOrdinaryRoom hr }
  let room : Set (Space n) :=
    {t | (fun j => (t j : ℂ)) ∈ (X.plan R).working.ordinary.smaller}
  have hcont : Continuous (fun (t : Space n) (j : Fin n) => (t j : ℂ)) :=
    continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
  have hroom_open : IsOpen room :=
    (X.plan R).working.ordinary.smaller_open.preimage hcont
  have hb_room : b ∈ room := (X.plan R).working.ordinary.contains_germ
  have hjoins : (X.plan R).working.retainedJoins = ∅ := by
    rw [X.plan_joins]
    exact hR₀
  have hsm : R.ordinary.smaller ⊆ R₀.ordinary.smaller := fun z hz => by
    change z ∈ Metric.ball (fun j => (b j : ℂ)) (ε / 4) at hz
    have hz' : z ∈ Metric.ball (fun j => (b j : ℂ)) ε :=
      Metric.ball_subset_ball (by linarith) hz
    exact (hεK hz').2
  have hlg : R.ordinary.larger ⊆ R₀.ordinary.larger := fun z hz => by
    change z ∈ Metric.ball (fun j => (b j : ℂ)) (2 * (ε / 4)) at hz
    have hz' : z ∈ Metric.ball (fun j => (b j : ℂ)) ε :=
      Metric.ball_subset_ball (by linarith) hz
    exact R₀.ordinary.closure_inside (subset_closure (hεK hz').2)
  have hR_sub_K : R.ordinary.larger ⊆ K := fun z hz => by
    change z ∈ Metric.ball (fun j => (b j : ℂ)) (2 * (ε / 4)) at hz
    have hz' : z ∈ Metric.ball (fun j => (b j : ℂ)) ε :=
      Metric.ball_subset_ball (by linarith) hz
    exact (hεK hz').1
  have hgrow : R₀.GrowthExtension R := by
    refine ⟨?_, rfl, subset_rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    unfold PacketRequest.Refines
    exact ⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl, fun _ => le_rfl,
      fun _ h => h, subset_rfl, le_rfl, le_rfl, le_rfl, hsm, hlg, fun _ h => h⟩
  have hlarger_sub_K : (X.plan R).working.ordinary.larger ⊆ K :=
    (X.plan R).refines.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hR_sub_K
  refine ⟨R, room, hgrow, hroom_open, hb_room, hjoins, hlarger_sub_K, fun _ ht => ht,
    fun t ht => ?_⟩
  exact X.ordinary_room R t ((X.plan R).working.ordinary.closure_inside (subset_closure ht))

/-- The exponential probe returns of a controlled family have the value-offset profile of the
family: each test is `b + (t - b) e^{-δ_q (z - c_q)}` with centres `c_q = workingAnchor + lead`. -/
private theorem tests_valueOffsetProfile_of_probe {R : PacketRequest m n k b}
    (I : ControlledPacketTests F b R ℕ) (t : Space n) (δ lead : ℕ → ℝ) (ρ : ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hδpos : ∀ q, 0 < δ q)
    (hδτ : ∀ q, δ q ≤ ρ / (1 + |(I.test q).workingAnchor + lead q|))
    (hδS : ∀ q, δ q * (lead q + I.startFloor + 1) ≤ 1 / 2)
    (hS : R.backstep ≤ I.startFloor + 1)
    (hanc : ∀ q, (I.test q).path.anchor = (I.test q).workingAnchor)
    (hhw : ∀ q, (I.test q).ordinary.halfWidth = 1)
    (hre : ∀ q sign j (z : ℂ), z ∈ ((I.test q).geometry.room sign j).domain →
      (I.test q).path.anchor - I.startFloor < z.re)
    (hvalue : ∀ q (z : ℂ) (j : Fin n), (I.test q).ordinary.value z j = (b j : ℂ) +
      ((t j - b j : ℝ) : ℂ) * Complex.exp (-(δ q : ℂ) *
        (z - (((I.test q).workingAnchor + lead q : ℝ) : ℂ)))) :
    Hilbert16.PacketCalculus.TestsValueOffsetProfile I (fun _ => t)
      (fun q => (I.test q).workingAnchor + lead q) := by
  have hδ1 : ∀ q, δ q ≤ 1 := fun q => by
    have h0 : ρ / (1 + |(I.test q).workingAnchor + lead q|) ≤ ρ :=
      div_le_self hρ0.le (by linarith [abs_nonneg ((I.test q).workingAnchor + lead q)])
    linarith [hδτ q]
  have hO := fun q => exists_probeInterpolant_test_at (0 : Space 1) (fun _ => (1 : ℝ)) (hδpos q)
    ((I.test q).workingAnchor + lead q) R.jetOrder ((I.test q).path.anchor - I.startFloor - 1)
  choose φ hφv hφs hφw hφd hφr using hO
  -- the exponent of the probe is at most `1/2` above the start of its window
  have hbound : ∀ q (u : ℝ), (I.test q).path.anchor - I.startFloor - 1 < u →
      -δ q * (u - ((I.test q).workingAnchor + lead q)) ≤ 1 / 2 := by
    intro q u hu
    have hA := hanc q
    have h1 : (I.test q).workingAnchor + lead q - u ≤ lead q + I.startFloor + 1 := by
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (hδpos q).le
    have h3 := hδS q
    nlinarith
  have hval : ∀ q (j : Fin 1) (z : ℂ), (φ q).value z j =
      Complex.exp (-(δ q : ℂ) * (z - (((I.test q).workingAnchor + lead q : ℝ) : ℂ))) := by
    intro q j z
    rw [hφv q]
    simp [probeInterpolant]
  have hfun : ∀ q (j : Fin 1), (fun w : ℝ => (((φ q).real_reference w j : ℝ) : ℂ)) =
      fun w => ((0 + 1 * Real.exp (-δ q * (w - ((I.test q).workingAnchor + lead q))) : ℝ) : ℂ) := by
    intro q j
    funext w
    rw [hφr q]
    simp
  have hdom : ∀ q (u : ℝ), (u : ℂ) ∈ (φ q).domain →
      (I.test q).path.anchor - I.startFloor - 1 < u := by
    intro q u hu
    have h := hu
    rw [hφd q, Set.mem_setOf_eq, Complex.ofReal_re] at h
    exact h.1
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the rooms lie in the domains of the probes
    intro q sign j z hz
    rw [hφd q, Set.mem_setOf_eq]
    have h1 := hre q sign j z hz
    have h2 := I.ordinary_room_width q sign j z hz
    rw [hhw q] at h2
    exact ⟨by linarith, h2⟩
  · -- the probes start before the working anchors
    intro q
    rw [hφs q, hanc q]
    linarith [hS]
  · -- the probes equal one at their centres
    intro q
    rw [hval]
    simp
  · -- the probes are bounded by two on the rooms
    intro q sign j z hz
    have h1 := hre q sign j z hz
    have hbd := hbound q z.re (by linarith)
    have hw : (-(δ q : ℂ) * (z - (((I.test q).workingAnchor + lead q : ℝ) : ℂ))).re =
        -δ q * (z.re - ((I.test q).workingAnchor + lead q)) := by
      simp [Complex.mul_re]
    rw [hval, Complex.norm_exp, hw]
    exact (Real.exp_le_exp.2 hbd).trans exp_half_le_two
  · -- the value identity
    intro q z i
    rw [hvalue q z i, hval]
    dsimp only
    push_cast
    ring
  · refine ⟨?_, ?_, ?_, ?_⟩
    · -- the Taylor controls of the probes
      intro M
      obtain ⟨μ, Mj, hMj, hjets⟩ := probeJet_bounds hρ0 hρ1 1
      have hjets' : ∀ q (u : ℝ), (I.test q).path.anchor - I.startFloor - 1 < u → ∀ r : ℕ,
          ‖realJet r (fun w : ℝ => ((0 + 1 * Real.exp (-δ q * (w - ((I.test q).workingAnchor +
            lead q))) : ℝ) : ℂ)) u‖ ≤ Mj ∧
          (0 < r → ‖realJet r (fun w : ℝ => ((0 + 1 * Real.exp (-δ q * (w - ((I.test q).workingAnchor +
            lead q))) : ℝ) : ℂ)) u‖ ≤ μ.value u) := fun q u hu r =>
        hjets 0 1 ((I.test q).workingAnchor + lead q) (δ q) (hδpos q) (hδτ q) (by norm_num)
          (by norm_num) r u (by linarith [hbound q u hu])
      refine ⟨{ constant := max Mj 6
                constant_positive := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
                smallJets := fun _ => μ
                real_jet_bound := ?_
                positive_jet_small := ?_
                comparison := ?_ }⟩
      · intro q j a _ u hu _
        rw [hfun q j]
        exact ((hjets' q u (hdom q u hu) a).1).trans (le_max_left _ _)
      · intro _ q j a ha _ u hu _ _
        rw [hfun q j]
        exact (hjets' q u (hdom q u hu) a).2 ha
      · intro q sign band j u v hmem _
        have hre' := hre q sign band _ hmem
        have him := I.ordinary_room_width q sign band _ hmem
        rw [hhw q] at him
        have hu2 : ((u : ℂ) + Complex.I * (v : ℂ)).re = u := by simp
        have hv2 : ((u : ℂ) + Complex.I * (v : ℂ)).im = v := by simp
        rw [hu2] at hre'
        rw [hv2] at him
        have hu' : (I.test q).path.anchor - I.startFloor - 1 < u := by linarith
        rw [hval q j]
        unfold realTaylor
        rw [hfun q j]
        simp only [probe_realJet_eq]
        exact (probeExp_taylor_remainder (δ q) ((I.test q).workingAnchor + lead q) u v M
          (hδpos q) (hδ1 q) him (hbound q u hu')).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    · -- Real jets and Taylor errors on the full scalar domain.
      intro M
      obtain ⟨μ, Mj, hMj, hjets⟩ := probeJet_bounds hρ0 hρ1 1
      have hjets' : ∀ q (u : ℝ), (I.test q).path.anchor - I.startFloor - 1 < u → ∀ r : ℕ,
          ‖realJet r (fun w : ℝ => ((0 + 1 * Real.exp (-δ q * (w - ((I.test q).workingAnchor +
            lead q))) : ℝ) : ℂ)) u‖ ≤ Mj ∧
          (0 < r → ‖realJet r (fun w : ℝ => ((0 + 1 * Real.exp (-δ q * (w - ((I.test q).workingAnchor +
            lead q))) : ℝ) : ℂ)) u‖ ≤ μ.value u) := fun q u hu r =>
        hjets 0 1 ((I.test q).workingAnchor + lead q) (δ q) (hδpos q) (hδτ q) (by norm_num)
          (by norm_num) r u (by linarith [hbound q u hu])
      refine ⟨{ constant := max Mj 6
                constant_positive := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
                smallJets := μ
                real_jet_bound := ?_
                positive_jet_small := ?_
                comparison := ?_ }⟩
      · intro q a _ u hu _
        rw [hfun q 0]
        exact ((hjets' q u (hdom q u hu) a).1).trans (le_max_left _ _)
      · intro q a ha _ u hu _
        rw [hfun q 0]
        exact (hjets' q u (hdom q u hu) a).2 ha
      · intro q u v hmem _
        have hpoint := hmem
        rw [hφd q, Set.mem_setOf_eq] at hpoint
        have hu2 : ((u : ℂ) + Complex.I * (v : ℂ)).re = u := by simp
        have hv2 : ((u : ℂ) + Complex.I * (v : ℂ)).im = v := by simp
        rw [hu2, hv2] at hpoint
        have hu' : (I.test q).path.anchor - I.startFloor - 1 < u := hpoint.1
        have him : |v| < 1 := hpoint.2
        rw [hval q 0]
        unfold realTaylor
        rw [hfun q 0]
        simp only [probe_realJet_eq]
        exact (probeExp_taylor_remainder (δ q) ((I.test q).workingAnchor + lead q) u v M
          (hδpos q) (hδ1 q) him (hbound q u hu')).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    · refine ⟨{ forward_strip := ?_, room_width := ?_ }, 2, ?_⟩
      · intro q z hrez him
        have hstart := Hilbert16.OrdinaryPacketPackages.angularRooms_real_lower_le_commonStart
          (I.test q).geometry ((I.test q).path.anchor - I.startFloor) (hre q)
        rw [hφd q, Set.mem_setOf_eq]
        rw [hφw q] at him
        exact ⟨by linarith, him⟩
      · intro q sign j z hz
        rw [hφw q]
        have him := I.ordinary_room_width q sign j z hz
        rwa [hhw q] at him
      · intro q sign j z hz _
        have hf : (φ q).value = (fun w : ℂ => fun _ : Fin 1 =>
            Complex.exp (-(δ q : ℂ) *
              (w - (((I.test q).workingAnchor + lead q : ℝ) : ℂ)))) := by
          funext w j
          exact hval q j w
        rw [hf]
        exact Hilbert16.OneRateLayers.probeScalar_derivative_le_two
          (δ q) ((I.test q).workingAnchor + lead q) z (hδpos q).le (hδ1 q)
          (hbound q z.re (by linarith [hre q sign j z hz]))
    · intro M
      refine OrdinaryDerivativeTaylor.of_exponentialOnRooms φ
        (fun q sign j => ((I.test q).geometry.room sign j).domain)
        δ (fun q => (I.test q).workingAnchor + lead q) (fun _ => 1)
        1 1 (1 / 2) zero_le_one
        (fun q => ⟨(hδpos q).le, hδ1 q⟩) (fun _ _ => by simp)
        (fun q z hz => ?_) (fun q z j => by simpa using hval q j z) ?_ M
      · rw [hφd q, Set.mem_setOf_eq] at hz
        exact hbound q z.re hz.1
      · intro q sign j u v inside t ht
        have hreal := hre q sign j _ inside
        have hheight := I.ordinary_room_width q sign j _ inside
        rw [hhw q] at hheight
        have hreal' : (I.test q).path.anchor - I.startFloor - 1 < u := by
          simp at hreal
          linarith
        have hheight' : |v| < 1 := by simpa using hheight
        rw [hφd q, Set.mem_setOf_eq]
        refine ⟨by simpa using hreal', ?_⟩
        have him : ((u : ℂ) + (t : ℂ) * (Complex.I * v)).im = t * v := by simp
        rw [him, abs_mul, abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (abs_nonneg v) ht.2).trans_lt hheight'

/-- `suppliedFree_probeTestsAlong` at a prescribed request: the probe families are selected for a
request `R` that keeps the controls of a prescribed request `R₀` without retained joins, with its
ordinary room shrunk into `K`.
Source: 03-separation.tex:91–98,1146–1166,1288–1299,1335–1374; 02-flags.tex:288–291,305–320. -/
theorem suppliedFree_probeTestsAt (X : ChartDispersal A word array E)
    (W : PacketRegimeWitness X.core) {p : ℕ} (M : Fin p → Fin n → ℝ)
    (R₀ : PacketRequest m n k b) (hR₀ : R₀.retainedJoins = ∅)
    (K : Set (ComplexSpace n)) (hK : IsCompact K) (hKb : K ∈ 𝓝 (fun j => (b j : ℂ))) :
    ∃ (room : Set (Space n)) (deltaBound : ℝ), IsOpen room ∧ b ∈ room ∧ 0 < deltaBound ∧
      ∀ t ∈ room, OrdinaryConstraint b M (fun j => (t j : ℂ)) → ∃ (R : PacketRequest m n k b)
        (I : ControlledPacketTests F b (X.plan R).working ℕ)
        (Ev : ∀ q, PacketEvaluation X.core (I.test q))
        (targets : PacketTargets X.core (X.plan R).working) (delta lead : ℕ → ℝ),
        R₀.GrowthExtension R ∧
        SuppliedFreeFamily X I Ev ∧
        (X.plan R).working.retainedJoins = ∅ ∧ (X.plan R).working.ordinary.larger ⊆ K ∧
        (fun j => (t j : ℂ)) ∈ (X.plan R).working.ordinary.smaller ∧
        (∀ q, 0 < delta q) ∧ Tendsto delta atTop (𝓝 0) ∧ (∀ q, delta q ≤ deltaBound) ∧
        (∀ q, 0 ≤ lead q) ∧ Tendsto lead atTop atTop ∧
        Tendsto (fun q => delta q * lead q) atTop (𝓝 0) ∧
        (∀ q, (I.test q).path.anchor = (I.test q).workingAnchor) ∧
        (∀ q j, targets.point q (Fin.castAdd k j) = t j) ∧
        (∀ q, (I.test q).input (((I.test q).workingAnchor + lead q : ℝ) : ℂ) =
          fun j => (targets.point q j : ℂ)) ∧
        (∀ q, (Ev q).lift true X.core.firstBand = targets.lift q) ∧
        (∀ q z j, (I.test q).ordinary.value z j =
          (b j : ℂ) + ((t j - b j : ℝ) : ℂ) *
            Complex.exp (-(delta q : ℂ) *
              (z - (((I.test q).workingAnchor + lead q : ℝ) : ℂ)))) ∧
        (∀ q z, OrdinaryConstraint b M ((I.test q).ordinary.value z)) ∧
        Hilbert16.PacketCalculus.TestsValueOffsetProfile I (fun _ => t)
          (fun q => (I.test q).workingAnchor + lead q) ∧
        ∃ index : ℕ → ℕ, StrictMono index ∧ ∀ q,
          (fun j => targets.point q (Fin.natAdd n j)) = fun j => W.point (index q) (Fin.natAdd n j) := by
  classical
  have _ := hK
  obtain ⟨R, room, hgrowth, hroom_open, hb_room, hjoins, hlarger_sub_K, ht_small, ht_ord⟩ :=
    exists_probe_working_request_at X R₀ hR₀ K hKb
  obtain ⟨hρ0, hρ1, -⟩ := probeRate_compact (X.plan R).working
  refine ⟨room, probeRate (X.plan R).working, hroom_open, hb_room, hρ0, fun t ht hM => ?_⟩
  obtain ⟨T₀, hT₀_ord, hT₀_free⟩ := exists_probeTargets_along X W t (ht_ord t ht) (ht_small t ht)
  have hB0 : 0 < seedBackstep (X.plan R).working := seedBackstep_pos (X.plan R).working
  have hB2 : seedBackstep (X.plan R).working / 2 = (X.plan R).working.backstep + 3 := by
    unfold seedBackstep; ring
  have hbs := (X.plan R).working.backstep_nonnegative
  obtain ⟨σ₀, A', hA', X₀, hσ₀, _, hX₀_glob, hX₀_dom, hX₀_hit⟩ :=
    exists_aimedPaths T₀.flag T₀.flag_saturated X.nodes_pos (seedBackstep (X.plan R).working) hB0
  obtain ⟨P, hP⟩ := exists_probeChartPaths X R T₀ σ₀ X₀
  obtain ⟨Sup, hSup⟩ := chartVariationSupply_of_probePaths X R T₀ σ₀ hA' X₀ hX₀_dom P hP
  set N := (X.plan R).working.jetOrder + (X.plan R).working.taylorOrder
  obtain ⟨J, hJ, hU⟩ := Packages.flag_path_estimates_proof hA' hB0.le X₀ N
  have hJ1 : 1 ≤ J := by omega
  obtain ⟨V, hVw, hVp, hVf, hVd⟩ := Sup.variations J
  obtain ⟨U⟩ := hU V
  obtain ⟨UC, hUC⟩ := AimedContours.exists_uniformContours_seed U hB0
    (X.plan R).working.minimumSideWeight 2 (X.plan R).working.minimumSideWeight_positive
    ⟨le_rfl, by norm_num⟩ (probeCeiling (X.plan R).working) (probeCeiling_pos (X.plan R).working)
    hA' (by omega)
  obtain ⟨Th₀, hT₀l, hT₀s, hT₀g, hT₀sg, hT₀k⟩ := exists_standardThreshold m
  let Th : RateThreshold m := Th₀
  have hThk : ∀ e ∈ Th.comparisons, StandardKind e.1 := hT₀k
  obtain ⟨Serr, hSerr⟩ := eventually_atTop.1
    ((tendsto_order.1 UC.error.tends_zero).2 (1 / 4) (by norm_num))
  set L := max (max Serr (Real.log 4)) (Real.log (UC.constant + 1)) +
    seedBackstep (X.plan R).working / 2 + 1 with hL_def
  obtain ⟨q₂, hq₂⟩ := eventually_atTop.1
    ((Hilbert16.FlagPaths.tendsto_anchorOf V).eventually_ge_atTop L)
  obtain ⟨Kb, hKb_pos, hKb_room⟩ := ordinaryRoom_bounded (X.plan R).working.ordinary
  obtain ⟨μ, Mj, hMj, hjets⟩ := probeJet_bounds hρ0 hρ1 Kb
  set qbase := max UC.first q₂
  obtain ⟨Tf0, hthreshold0, hstartfloor0, hspec0⟩ :
      ∃ Tf0 : ControlledPacketTests F b (X.plan R).working ℕ,
        Tf0.threshold = Th ∧
        Tf0.startFloor = seedBackstep (X.plan R).working / 2 ∧
        ∀ i, ProbeTestSpec X R T₀ σ₀ X₀ UC (i + qbase) (Tf0.test i) := by
    let q₀ := qbase
    have hfirst : ∀ i, UC.first ≤ i + q₀ := fun _ => by omega
    have hlate : ∀ i, L ≤ (V.path (i + q₀)).anchor := by
      intro i
      simpa [Hilbert16.FlagPaths.anchorOf] using hq₂ (i + q₀) (by omega)
    have hmem : ∀ i, ∃ tst : PacketTest F n b (X.plan R).working,
        ProbeTestSpec X R T₀ σ₀ X₀ UC (i + q₀) tst := by
      intro i
      have hL' := hlate i
      have hmx1 := le_max_left (max Serr (Real.log 4)) (Real.log (UC.constant + 1))
      have hmx2 := le_max_right (max Serr (Real.log 4)) (Real.log (UC.constant + 1))
      have hmx3 := le_max_left Serr (Real.log 4)
      have hmx4 := le_max_right Serr (Real.log 4)
      have hC0 := UC.constant_positive
      refine exists_probeTest X R T₀ σ₀ hA' X₀ hX₀_glob P hP Sup hSup V hVw hVp hVf hVd U UC hUC
        (i + q₀) (hfirst i) ?_ ?_ ?_
      · intro u hu
        exact hSerr u (by linarith)
      · calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
          _ ≤ _ := Real.exp_le_exp.2 (by linarith)
      · calc UC.constant < UC.constant + 1 := by linarith
          _ = Real.exp (Real.log (UC.constant + 1)) := (Real.exp_log (by linarith)).symm
          _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    choose tst htst using hmem
    have hjet : ∀ i j r, r ≤ (X.plan R).working.jetOrder → ∀ u : ℝ,
        (u : ℂ) ∈ (tst i).ordinary.domain →
        ‖realJet r (fun v => ((tst i).ordinary.real_reference v j : ℂ)) u‖ ≤ Mj ∧
        (0 < r → ‖realJet r (fun v => ((tst i).ordinary.real_reference v j : ℂ)) u‖ ≤
          μ.value u) := by
      intro i j r _hr u hu
      rw [(htst i).ord_domain] at hu
      have hu_re : (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working / 2 - 1 < u := by
        have := hu.1; simp only [Complex.ofReal_re] at this; linarith
      have hanch : (V.path (i + q₀)).anchor = (X₀.path (i + q₀)).anchor :=
        V.same_anchor (i + q₀)
      rw [hanch] at hu_re
      set δ := probeMemberRate (X.plan R).working X₀ (i + q₀)
      set τ := probeCenter X₀ (i + q₀)
      have hδpos : 0 < δ := probeMemberRate_pos (X.plan R).working X₀ (i + q₀)
      have hδ_tau : δ ≤ probeRate (X.plan R).working / (1 + |τ|) :=
        probeMemberRate_le_tau (X.plan R).working X₀ (i + q₀)
      have hδB : δ * (seedBackstep (X.plan R).working + 2 + ((i + q₀ : ℕ) : ℝ)) ≤
          probeRate (X.plan R).working :=
        probeMemberRate_mul_backstep_le (X.plan R).working X₀ (i + q₀)
      have hexp_arg : -δ * (u - τ) ≤ 1 := by
        have hgap : -(seedBackstep (X.plan R).working + 2 + ((i + q₀ : ℕ) : ℝ)) < u - τ := by
          dsimp [τ, probeCenter]
          linarith
        have hmul : -δ * (u - τ) ≤ δ * (seedBackstep (X.plan R).working + 2 + ((i + q₀ : ℕ) : ℝ)) := by
          nlinarith [hδpos.le]
        exact hmul.trans (hδB.trans hρ1)
      rw [(htst i).ord_real_ref]
      have hbd := hKb_room _ (T₀.ordinary_range (σ₀ (i + q₀))) j
      exact hjets (b j) (T₀.point (σ₀ (i + q₀)) (Fin.castAdd k j) - b j) τ δ
        hδpos hδ_tau hbd.2 hbd.1 r u hexp_arg
    obtain ⟨VT, hVTw, hVTp, hVTf, hVTd⟩ := Sup.variations (X.plan R).working.taylorOrder
    have hVTV : ∀ q, VT.path q = V.path q := fun q => by rw [hVTp, hVp]
    have hVTw' : VT.width = V.width := by rw [hVTw, hVw]
    have hbgdom : ∀ i sign j l, ((tst i).geometry.room sign j).domain ⊆
        (VT.background (i + q₀) sign j l).domain := by
      intro i sign j l z hz
      have h2 := VT.background_domain (i + q₀)
        ((hVTf.trans hVf.symm).le.trans (U.first_after.trans (UC.first_after.trans (hfirst i))))
        sign j l
      rw [hVTV, hVTw'] at h2
      exact h2 ((htst i).room_broad sign j hz)
    have hbgval : ∀ i sign j l, Set.EqOn (VT.background (i + q₀) sign j l).value
        (fun z => ((tst i).geometry.determination sign j).background z l)
        ((tst i).geometry.room sign j).domain := by
      intro i sign j l z hz
      have hr : z ∈ angularRange (VT.path (i + q₀)) j VT.width
          ((VT.path (i + q₀)).anchor - seedBackstep (X.plan R).working) := by
        rw [hVTV, hVTw']; exact (htst i).room_broad sign j hz
      have h3 : (VT.background (i + q₀) sign j l).value z =
          (VT.determination (i + q₀) sign j).background z l :=
        VT.current_background _
          ((hVTf.trans hVf.symm).le.trans (U.first_after.trans (UC.first_after.trans (hfirst i))))
          sign j l hr
      show (VT.background (i + q₀) sign j l).value z =
        ((tst i).geometry.determination sign j).background z l
      rw [h3, (htst i).det_background sign j z hz l, hVTd]
      rfl
    have hbgref : ∀ i sign j l u, (VT.background (i + q₀) sign j l).reference u =
        ((tst i).path.referenceBackground u l : ℂ) := by
      intro i sign j l u
      rw [VT.real_background, hVTV, (htst i).path_referenceBackground]
    have hret : ∀ W' : Set (Space n), IsOpen W' → b ∈ W' → ∀ i, ∃ start : ℝ, ∀ u, start ≤ u →
        (tst i).ordinary.real_reference u ∈ W' := by
      intro W' hW' hb i
      set δ := probeMemberRate (X.plan R).working X₀ (i + q₀)
      set τ := probeCenter X₀ (i + q₀)
      have hδ0 : 0 < δ := probeMemberRate_pos (X.plan R).working X₀ (i + q₀)
      have hlim : Tendsto (fun u => (tst i).ordinary.real_reference u) atTop (𝓝 b) := by
        rw [(htst i).ord_real_ref]
        refine tendsto_pi_nhds.2 fun j => ?_
        have h2 := tendsto_probeExp_real hδ0 τ
        have h3 := (tendsto_const_nhds (x := b j)).add
          ((tendsto_const_nhds (x := T₀.point (σ₀ (i + q₀))
            (Fin.castAdd k j) - b j)).mul h2)
        simpa using h3
      obtain ⟨S, hS⟩ := eventually_atTop.1 (hlim.eventually (hW'.mem_nhds hb))
      exact ⟨S, hS⟩
    let strips (i : ℕ) : OrdinaryRoomStripData (tst i) :=
      ⟨fun z hz _ hw => by
        rw [(htst i).geom_commonStart] at hz
        rw [(htst i).ord_halfWidth] at hw
        rw [(htst i).ord_domain]
        exact ⟨by linarith, hw⟩,
      fun sign j z hz => by
        have inside := ((tst i).room_ordinary_range hz).1
        rw [(htst i).ord_domain] at inside
        rw [(htst i).ord_halfWidth]
        exact inside.2⟩
    have exp_argument (i : ℕ) (z : ℂ) (hz : z ∈ (tst i).ordinary.domain) :
        -probeMemberRate (X.plan R).working X₀ (i + q₀) *
            (z.re - probeCenter X₀ (i + q₀)) ≤ 1 := by
      rw [(htst i).ord_domain] at hz
      have hz_re : (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working / 2 - 1 < z.re := by have := hz.1; linarith
      rw [V.same_anchor (i + q₀)] at hz_re
      have hδpos := probeMemberRate_pos (X.plan R).working X₀ (i + q₀)
      have hδB := probeMemberRate_mul_backstep_le (X.plan R).working X₀ (i + q₀)
      have hB := seedBackstep_pos (X.plan R).working
      have hgap : -(seedBackstep (X.plan R).working + 2 + ((i + q₀ : ℕ) : ℝ)) <
          z.re - probeCenter X₀ (i + q₀) := by
        simp only [probeCenter]
        linarith
      have hmul : -probeMemberRate (X.plan R).working X₀ (i + q₀) *
            (z.re - probeCenter X₀ (i + q₀)) ≤
          probeMemberRate (X.plan R).working X₀ (i + q₀) *
            (seedBackstep (X.plan R).working + 2 + ((i + q₀ : ℕ) : ℝ)) := by
        nlinarith
      exact hmul.trans (hδB.trans hρ1)
    let Tf : ControlledPacketTests F b (X.plan R).working ℕ :=
      { test := tst
        ordinary_forward_strip := fun i => (strips i).forward
        ordinary_room_width := fun i => (strips i).width
        startFloor := seedBackstep (X.plan R).working / 2
        start_floor := fun i sign j _ => by
          rw [(tst i).geometry.common_start sign j, (htst i).geom_commonStart, (htst i).path_anchor]
          unfold seedBackstep; linarith [(X.plan R).working.backstep_positive]
        anchorFloor := -L
        anchor_floor := fun i => by
          rw [neg_neg, (htst i).path_anchor]
          exact hlate i
        polylogBound := UC.polylogPower
        polylog_bound := fun i => (htst i).geom_polylog
        bufferBound := max UC.bufferPower 6
        buffer_bound := fun i => (htst i).geom_buffer
        free_rules := fun i => (htst i).follows_free
        cap_control := FamilyCapControl.of_variation hA' V tst (fun i => i + q₀)
          (fun i => (htst i).path_freeLog) (fun i => (htst i).path_anchor) (by
            change (X.plan R).working.backstep ≤ 2 * ((X.plan R).working.backstep + 3)
            linarith only [(X.plan R).working.backstep_nonnegative])
        commonBound := max (max Mj UC.constant) VT.constant
        commonBound_positive := lt_of_lt_of_le hMj (le_trans (le_max_left _ _) (le_max_left _ _))
        smallJets := fun _ => μ
        threshold := Th
        logarithm_comparisons := fun j => by
          obtain ⟨e, he, h⟩ := hT₀l j; exact ⟨e, he, h⟩
        speed_comparisons := fun j => by
          obtain ⟨e, he, h⟩ := hT₀s j; exact ⟨e, he, h⟩
        gap_comparisons := fun i j hij => by
          obtain ⟨e, he, h⟩ := hT₀g i j hij; exact ⟨e, he, h⟩
        speed_gap_comparisons := fun i j hij => by
          obtain ⟨e, he, h⟩ := hT₀sg i j hij; exact ⟨e, he, h⟩
        comparisons_diverge := fun i e he => by
          rw [rateExpression_eval_eq_of_referenceLog (htst i).path_referenceLog (htst i).path_anchor]
          exact standardKind_diverges (U.estimate (i + q₀) (UC.first_after.trans (hfirst i)))
            (hThk e he)
        ordinary_jet_bound := fun i j r hr u hu _ =>
          ((hjet i j r hr u hu).1).trans (le_trans (le_max_left _ _) (le_max_left _ _))
        positive_jet_small := fun _ i j r hr0 hr u hu _ _ => (hjet i j r hr u hu).2 hr0
        backgroundControl := fun i sign j l => VT.background (i + q₀) sign j l
        background_domain := fun i sign j l _ hz => hbgdom i sign j l hz.1
        background_value := hbgval
        background_reference := hbgref
        background_bound := fun _ _ _ _ =>
          (VT.background_bound _ _ _ _).trans (le_max_right _ _)
        geometry_bound := fun i =>
          (htst i).geom_constant.trans (le_trans (le_max_right _ _) (le_max_left _ _))
        geometry_error := UC.error
        geometry_error_bound := fun i u _ => (htst i).geom_error u
        individual_return := hret
        ordinary_room_growth := OrdinaryRoomGrowth.of_exp_ordinary tst Th (max UC.bufferPower 6)
          (fun i => (htst i).geom_buffer) (fun i => probeMemberRate (X.plan R).working X₀ (i + q₀))
          (fun i => probeCenter X₀ (i + q₀)) (fun i j => T₀.point (σ₀ (i + q₀)) (Fin.castAdd k j) - b j)
          (probeRate (X.plan R).working) Kb 1 (fun i => (probeMemberRate_pos _ X₀ (i + q₀)).le)
          (fun i => probeMemberRate_le _ X₀ (i + q₀))
          (fun i j => (hKb_room _ (T₀.ordinary_range (σ₀ (i + q₀))) j).1)
          exp_argument
          (fun i z => congrFun (htst i).ord_value z)
        ordinary_room_drift := OrdinaryRoomDrift.of_exp_ordinary tst
          (fun i => probeMemberRate (X.plan R).working X₀ (i + q₀))
          (fun i => probeCenter X₀ (i + q₀)) (fun i j => T₀.point (σ₀ (i + q₀)) (Fin.castAdd k j) - b j)
          (probeRate (X.plan R).working) Kb 1 (fun i => (probeMemberRate_pos _ X₀ (i + q₀)).le)
          (fun i => probeMemberRate_le _ X₀ (i + q₀))
          (fun i j => (hKb_room _ (T₀.ordinary_range (σ₀ (i + q₀))) j).1)
          exp_argument
          (fun i z => congrFun (htst i).ord_value z)
          (fun i => (htst i).ord_real_ref)
        ordinary_derivative_taylor :=
          OrdinaryDerivativeTaylor.of_exponential tst strips
            (fun i => probeMemberRate (X.plan R).working X₀ (i + q₀))
            (fun i => probeCenter X₀ (i + q₀)) (fun i j => T₀.point (σ₀ (i + q₀)) (Fin.castAdd k j) - b j)
            (probeRate (X.plan R).working) Kb 1 hKb_pos
            (fun i => ⟨(probeMemberRate_pos _ X₀ (i + q₀)).le, probeMemberRate_le _ X₀ (i + q₀)⟩)
            (fun i j => (hKb_room _ (T₀.ordinary_range (σ₀ (i + q₀))) j).1)
            exp_argument
            (fun i z j => congrFun (congrFun (htst i).ord_value z) j) _ }
    exact ⟨Tf, rfl, rfl, htst⟩

  obtain ⟨Hc, hHc_cmp, hHc⟩ := X.family_coverage R Tf0
    (fun i => (hspec0 i).rooms)
  obtain ⟨qlate, hqlate⟩ := probe_tail_ready V hA' hJ1 Hc
    (fun e he => standardKind_of_chartComparison (hHc_cmp e he))
  set q₀ := qlate + qbase
  let Tf := Tf0.reindex (fun i => i + qlate)
  let tst := Tf.test
  have hstartfloor : Tf.startFloor = seedBackstep (X.plan R).working / 2 := hstartfloor0
  have hfirst : ∀ i, UC.first ≤ i + q₀ := fun _ => by omega
  have hspec : ∀ i, ProbeTestSpec X R T₀ σ₀ X₀ UC (i + q₀) (tst i) := by
    intro i
    simpa only [tst, Tf, ControlledPacketTests.reindex, q₀, Nat.add_assoc] using hspec0 (i + qlate)

  have hThk : ∀ e ∈ Tf.threshold.comparisons, StandardKind e.1 := by
    intro e he
    change e ∈ Tf0.threshold.comparisons at he
    rw [hthreshold0] at he
    exact hT₀k e he
  have hEv : ∀ i, ∃ Ev : PacketEvaluation X.core (tst i),
      Ev.lift = (fun _ j => flagBandLift (tst i).path j) ∧
        ChartBackgroundEvaluation X.toFlagRawJet X.nodes_pos Ev := by
    intro i
    obtain ⟨_, _, Cx, hdet⟩ := (hspec i).supplied_test
    refine exists_chartEvaluation X (X.ordinary_chart R) (tst i) Cx.region_open Cx.analytic
      Cx.smallest_free hdet (hspec i).log_region Hc (hHc (i + qlate)) ?_
    intro sign j z hz e he
    rw [rateExpression_eval_eq_of_referenceLog (hspec i).path_referenceLog (hspec i).path_anchor]
    refine hqlate (i + q₀) (by omega) z.re ?_ e he
    have hre := hz.1
    rw [(tst i).geometry.common_start sign j, (hspec i).geom_commonStart] at hre
    change (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working < z.re
    linarith
  choose Ev hEvl hEvc using hEv
  have htst : ∀ i, ProbeMemberSpec X R T₀ σ₀ X₀ UC (i + q₀) (tst i) (Ev i) := by
    intro i
    exact {
      path_start := (hspec i).path_start
      path_anchor := (hspec i).path_anchor
      path_freeLog := (hspec i).path_freeLog
      path_referenceLog := (hspec i).path_referenceLog
      path_referenceBackground := (hspec i).path_referenceBackground
      ord_value := (hspec i).ord_value
      ord_start := (hspec i).ord_start
      ord_halfWidth := (hspec i).ord_halfWidth
      ord_domain := (hspec i).ord_domain
      ord_real_ref := (hspec i).ord_real_ref
      workingAnchor_eq := (hspec i).workingAnchor_eq
      geom_commonStart := (hspec i).geom_commonStart
      geom_constant := (hspec i).geom_constant
      geom_error := (hspec i).geom_error
      geom_polylog := (hspec i).geom_polylog
      geom_buffer := (hspec i).geom_buffer
      geom_sideWeight := (hspec i).geom_sideWeight
      geom_epsilon := (hspec i).geom_epsilon
      room_broad := (hspec i).room_broad
      det_background := (hspec i).det_background
      ev_lift := hEvl i
      chart_bg_eval := hEvc i
      supplied_test := by rw [hEvl i]; exact (hspec i).supplied_test
      follows_free := (hspec i).follows_free
      rooms := (hspec i).rooms
    }
  let σ : ℕ → ℕ := fun q => σ₀ (q + q₀)
  have hσ : StrictMono σ := hσ₀.comp (fun _ _ h => Nat.add_lt_add_right h q₀)
  let targets : PacketTargets X.core (X.plan R).working := probeTargets_reindex T₀ σ hσ
  let delta : ℕ → ℝ := fun q => probeMemberRate (X.plan R).working X₀ (q + q₀)
  let lead : ℕ → ℝ := fun q => ((q + q₀ : ℕ) : ℝ)
  have hlead_top : Tendsto lead atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge M
    refine eventually_atTop.2 ⟨N₀, fun q hq => ?_⟩
    have h1 : (N₀ : ℝ) ≤ ((q + q₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ ≤ q + q₀)
    exact hN₀.trans h1
  have hden1_top : Tendsto (fun q : ℕ => ((q + q₀ : ℕ) : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 hlead_top
  have hinv_zero : Tendsto (fun q : ℕ => probeRate (X.plan R).working / (((q + q₀ : ℕ) : ℝ) + 1))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden1_top
  have hformula : ∀ q z j, (tst q).ordinary.value z j =
      (b j : ℂ) + ((t j - b j : ℝ) : ℂ) *
        Complex.exp (-(delta q : ℂ) *
          (z - (((tst q).workingAnchor + lead q : ℝ) : ℂ))) := by
    intro q z j
    have hcenter : (tst q).workingAnchor + lead q = probeCenter X₀ (q + q₀) := by
      change (tst q).workingAnchor + ((q + q₀ : ℕ) : ℝ) = _
      rw [(htst q).workingAnchor_eq, V.same_anchor]
      rfl
    change (tst q).ordinary.value z j = _
    rw [(htst q).ord_value, hcenter]
    change probeInterpolant b (fun j' => T₀.point (σ q) (Fin.castAdd k j'))
      (delta q) (probeCenter X₀ (q + q₀)) z j = _
    unfold probeInterpolant
    dsimp only
    rw [hT₀_ord (σ q) j]
  have hcen : ∀ q, (tst q).workingAnchor + lead q = probeCenter X₀ (q + q₀) := by
    intro q
    change (tst q).workingAnchor + ((q + q₀ : ℕ) : ℝ) = _
    rw [(htst q).workingAnchor_eq, V.same_anchor]
    rfl
  have hδτ : ∀ q, delta q ≤ probeRate (X.plan R).working /
      (1 + |(tst q).workingAnchor + lead q|) := by
    intro q
    rw [hcen q]
    exact probeMemberRate_le_tau (X.plan R).working X₀ (q + q₀)
  have hδS : ∀ q, delta q * (lead q + seedBackstep (X.plan R).working / 2 + 1) ≤ 1 / 2 :=
    fun q => probeMemberRate_half_bound (X.plan R).working X₀ (q + q₀)
  have hS : (X.plan R).working.backstep ≤ seedBackstep (X.plan R).working / 2 + 1 := by
    linarith [hB2]
  have hanc : ∀ q, (tst q).path.anchor = (tst q).workingAnchor := fun q =>
    ((htst q).path_anchor).trans ((htst q).workingAnchor_eq).symm
  have hhw : ∀ q, (tst q).ordinary.halfWidth = 1 := fun q => (htst q).ord_halfWidth
  have hre : ∀ q sign j (z : ℂ), z ∈ ((tst q).geometry.room sign j).domain →
      (tst q).path.anchor - seedBackstep (X.plan R).working / 2 < z.re := by
    intro q sign j z hz
    have h1 : ((tst q).geometry.room sign j).start < z.re := hz.1
    rw [(tst q).geometry.common_start sign j, (htst q).geom_commonStart] at h1
    rw [(htst q).path_anchor]
    linarith
  have hVO := tests_valueOffsetProfile_of_probe Tf t delta lead (probeRate (X.plan R).working)
    (probeRate_compact (X.plan R).working).1 (probeRate_compact (X.plan R).working).2.1
    (fun q => probeMemberRate_pos (X.plan R).working X₀ (q + q₀)) hδτ (by simpa only [hstartfloor] using hδS) (by simpa only [hstartfloor] using hS) hanc hhw (by simpa only [hstartfloor] using hre)
    hformula
  refine ⟨R, Tf, Ev, targets, delta, lead, hgrowth, ?_, hjoins, hlarger_sub_K, ht_small t ht,
    fun q => probeMemberRate_pos (X.plan R).working X₀ (q + q₀), ?_,
    fun q => probeMemberRate_le (X.plan R).working X₀ (q + q₀),
    fun q => Nat.cast_nonneg (q + q₀), hlead_top, ?_,
    fun q => ((htst q).path_anchor).trans ((htst q).workingAnchor_eq).symm,
    fun q j => hT₀_ord (σ q) j, ?_, ?_, hformula, ?_, hVO, ?_⟩
  · -- SuppliedFreeFamily X Tf Ev
    refine ⟨fun q => (htst q).chart_bg_eval, fun q => (htst q).supplied_test,
      fun q => (htst q).follows_free, ?_, ?_, ⟨?_⟩, ?_, ?_, fun q => (htst q).rooms⟩
    · refine ControlledPacketTests.UniformForwardThresholds.clockFree fun H hH bk hbk => ?_
      have hHk : ∀ e ∈ H.comparisons, StandardKind e.1 := by
        intro e he
        obtain ⟨t', ht', heq⟩ := hH e he
        rw [heq]
        exact hThk t' ht'
      obtain ⟨q₃, hq₃⟩ := probe_tail_ready V hA' hJ1 H hHk
      refine ⟨q₃, fun i hi u hu e he => ?_⟩
      change (tst i).workingAnchor - bk ≤ u at hu
      change e.2 ≤ e.1.eval (tst i).path u
      rw [rateExpression_eval_eq_of_referenceLog (htst i).path_referenceLog (htst i).path_anchor]
      rw [(htst i).workingAnchor_eq] at hu
      exact hq₃ (i + q₀) (by omega) u (by
        change (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working < u
        linarith) e he
    · exact fun e he => Or.inl (standardKind_clockFree (hThk e he))
    · exact
        { start := 0
          start_bound := fun i => by
            have hstrong : (tst i).geometry.commonStart ≤ max (tst i).path.start 0 := by
              rw [(htst i).geom_commonStart, (htst i).path_start]
              exact le_max_left _ _
            exact le_trans hstrong (max_le_max (le_max_left _ _) le_rfl)
          path_bound := fun i => by
            change (tst i).path.start ≤ max ((tst i).workingAnchor - (X.plan R).working.backstep) 0
            rw [(htst i).path_start, (htst i).workingAnchor_eq]
            exact le_trans (by linarith) (le_max_left _ _)
          polylogPower := UC.polylogPower
          polylog_bound := fun i => (htst i).geom_polylog
          bufferPower := max UC.bufferPower 6
          buffer_bound := fun i => (htst i).geom_buffer
          sideWeight := max (X.plan R).working.minimumSideWeight (AimedContours.dominanceWeight F)
          side_weight_bound := fun i => le_of_eq (htst i).geom_sideWeight
          epsilon := probeCeiling (X.plan R).working
          epsilon_positive := probeCeiling_pos (X.plan R).working
          epsilon_fixed := fun i j => (htst i).geom_epsilon j }
    · refine tendsto_atTop.2 fun M => ?_
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (X₀.anchors_diverge.eventually_ge_atTop M)
      refine eventually_atTop.2 ⟨N₀, fun q hq => ?_⟩
      change M ≤ (tst q).workingAnchor
      rw [(htst q).workingAnchor_eq, V.same_anchor]
      exact hN₀ (q + q₀) (by omega)
    · intro i j u hu
      change (tst i).geometry.commonStart < u at hu
      rw [(htst i).geom_commonStart] at hu
      have H := U.estimate (i + q₀) (UC.first_after.trans (hfirst i))
      have h1 := (H.first_bounds j u (by linarith)).1
      change (tst i).path.referenceLog j u ≤ 2 * deriv ((tst i).path.referenceLog j) u
      rw [(htst i).path_referenceLog]
      unfold FreePath.rate at h1
      linarith
  · -- Tendsto delta atTop (𝓝 0)
    refine squeeze_zero (fun q => (probeMemberRate_pos (X.plan R).working X₀ (q + q₀)).le)
      (fun q => ?_) hinv_zero
    set x : ℝ := ((q + q₀ : ℕ) : ℝ) + 1
    have hx1 : 1 ≤ x := by dsimp [x]; have := Nat.cast_nonneg (α := ℝ) (q + q₀); linarith
    have hx_le_sq : x ≤ x ^ 2 := by nlinarith
    exact (probeMemberRate_le_sq (X.plan R).working X₀ (q + q₀)).trans
      (div_le_div_of_nonneg_left hρ0.le (by positivity) hx_le_sq)
  · -- Tendsto (fun q => delta q * lead q) atTop (𝓝 0)
    refine squeeze_zero
      (fun q => mul_nonneg (probeMemberRate_pos (X.plan R).working X₀ (q + q₀)).le
        (Nat.cast_nonneg (q + q₀)))
      (fun q => ?_) hinv_zero
    set x : ℝ := ((q + q₀ : ℕ) : ℝ) + 1
    have hx_pos : 0 < x := by dsimp [x]; positivity
    have hlead_le : lead q ≤ x := by dsimp [lead, x]; linarith
    calc delta q * lead q
        ≤ (probeRate (X.plan R).working / x ^ 2) * x :=
          mul_le_mul (probeMemberRate_le_sq (X.plan R).working X₀ (q + q₀)) hlead_le
            (Nat.cast_nonneg _) (by positivity)
      _ = probeRate (X.plan R).working / x := by
          rw [sq]
          field_simp [hx_pos.ne']
  · -- Target hit at workingAnchor + lead q
    intro q
    have hcenter : (tst q).workingAnchor + lead q = probeCenter X₀ (q + q₀) := by
      change (tst q).workingAnchor + ((q + q₀ : ℕ) : ℝ) = _
      rw [(htst q).workingAnchor_eq, V.same_anchor]
      rfl
    funext j
    change (tst q).input (((tst q).workingAnchor + lead q : ℝ) : ℂ) j = (T₀.point (σ q) j : ℂ)
    unfold PacketTest.input
    rw [hcenter, (htst q).ord_value, (htst q).path_freeLog, V.same_free]
    refine Fin.addCases ?_ ?_ j
    · intro j₀
      rw [Fin.append_left]
      unfold probeOrdinary
      rw [probeInterpolant_anchor]
    · intro l
      rw [Fin.append_right]
      let Q := σ₀ (q + q₀)
      have hhit : (X₀.path (q + q₀)).freeLog ((probeCenter X₀ (q + q₀) : ℝ) : ℂ) l =
          ((Real.log (T₀.flag.scale Q (F.freeNode l)) : ℝ) : ℂ) :=
        hX₀_hit (q + q₀) l
      have hlog_eq : ((Real.log (T₀.flag.scale Q (F.freeNode l)) : ℝ) : ℂ) =
          (T₀.logarithm Q (F.freeNode l)).value := by
        apply Complex.ext
        · rw [Complex.ofReal_re, T₀.flag_scale Q (F.freeNode l), Real.log_exp]
        · rw [Complex.ofReal_im, T₀.logarithm_real Q (F.freeNode l)]
      have hflag := (X.core.flag_identity true T₀.firstBand (T₀.lift Q)
        (fun i => (T₀.point Q i : ℂ)) (T₀.logarithm Q) (T₀.background Q)).1 l
      rw [hhit, hlog_eq]
      exact hflag
  · -- Lift identity
    intro q
    rw [(htst q).ev_lift]
    show flagBandLift (tst q).path X.core.firstBand = T₀.lift (σ q)
    rw [T₀.lift_real]
    unfold flagBandLift
    rw [if_pos X.core.firstBand_zero]
    rfl
  · -- OrdinaryConstraint is preserved by the scalar exponential return.
    intro q z e
    have hMt := hM e
    change ∑ i, (M e i : ℂ) * ((t i : ℂ) - (b i : ℂ)) = 0 at hMt
    change ∑ i, (M e i : ℂ) * ((tst q).ordinary.value z i - (b i : ℂ)) = 0
    calc
      ∑ i, (M e i : ℂ) * ((tst q).ordinary.value z i - (b i : ℂ)) =
          Complex.exp (-(delta q : ℂ) *
            (z - (((tst q).workingAnchor + lead q : ℝ) : ℂ))) *
            ∑ i, (M e i : ℂ) * ((t i : ℂ) - (b i : ℂ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [hformula q z i, Complex.ofReal_sub]
        ring
      _ = 0 := by rw [hMt]; simp
  · refine ⟨σ, hσ, ?_⟩
    intro q
    funext j
    change T₀.point (σ q) (Fin.natAdd n j) = W.point (σ q) (Fin.natAdd n j)
    exact hT₀_free (σ q) j



/-- Path estimates from a start hold from every later start, with the same constants and
moduli. -/
private theorem probe_later_fields {P : FreePath F} {D : Bool → Fin m → BandDetermination P}
    {N : ℕ} {width start : ℝ} (H : PathEstimates P D N width start) {start' : ℝ}
    (h : start ≤ start') :
    ∃ H' : PathEstimates P D N width start', H'.constant = H.constant ∧
      H'.polylogPower = H.polylogPower ∧ (∀ u, H'.error.value u = H.error.value u) ∧
      ∀ (power : ℕ) (u : ℝ), (H'.exceptional_error power).value u =
        (H.exceptional_error power).value u := by
  have hmono (j : Fin m) :
      angularRange P j width start' ⊆ angularRange P j width start := by
    intro z hz
    exact ⟨lt_of_le_of_lt h hz.1, hz.2⟩
  refine ⟨{ H with
    path_domain := fun j => (hmono j).trans (H.path_domain j)
    determination_domain := fun sign j =>
      (hmono j).trans (H.determination_domain sign j)
    positive := fun i u hu => H.positive i u (lt_of_le_of_lt h hu)
    first_bounds := fun i u hu => H.first_bounds i u (lt_of_le_of_lt h hu)
    gaps := fun i j u hij hu => H.gaps i j u hij (lt_of_le_of_lt h hu)
    rate_order := fun i j u hij hu => H.rate_order i j u hij (lt_of_le_of_lt h hu)
    adjacent_speed := fun i hi u hu =>
      H.adjacent_speed i hi u (lt_of_le_of_lt h hu)
    jets := fun i r u hr hrN hu => H.jets i r u hr hrN (lt_of_le_of_lt h hu)
    gap_jets := fun i j r u hij hr hrN hu =>
      H.gap_jets i j r u hij hr hrN (lt_of_le_of_lt h hu)
    second_small := fun i u hu => H.second_small i u (lt_of_le_of_lt h hu)
    angular_real := fun sign j i z hji hz =>
      H.angular_real sign j i z hji (hmono j hz)
    angular_imaginary := fun sign j i z hji hz =>
      H.angular_imaginary sign j i z hji (hmono j hz)
    angular_gap := fun sign j i l z hji hil hz =>
      H.angular_gap sign j i l z hji hil (hmono j hz)
    angular_speed := fun sign j i z hji hz =>
      H.angular_speed sign j i z hji (hmono j hz)
    vertical_real_speed := fun sign j i z hji hz =>
      H.vertical_real_speed sign j i z hji (hmono j hz)
    vertical_jets := fun sign j i r z hji hr hrN hz =>
      H.vertical_jets sign j i r z hji hr hrN (hmono j hz)
    vertical_gap_jets := fun sign j i l r z hji hil hr hrN hz =>
      H.vertical_gap_jets sign j i l r z hji hil hr hrN (hmono j hz)
    free_jets := fun j l r z hj rN hz =>
      H.free_jets j l r z hj rN (hmono j hz)
    exceptional := fun j hj power u hu =>
      H.exceptional j hj power u (lt_of_le_of_lt h hu)
    exceptional_speed := fun j hj u hu hconst =>
      H.exceptional_speed j hj u (lt_of_le_of_lt h hu) hconst
    horizontal_phase := fun sign j => (H.horizontal_phase sign j).imp fun _ =>
      Exists.imp fun _ hb z hz hU => hb z (hmono j hz) hU }, rfl, rfl, fun _ => rfl,
    fun _ _ => rfl⟩

/-- Path estimates of a path `Q`, with the chart determination of `Q`, transported to a path `P0`
equal to `Q`; the width and the start may be replaced by equal numbers, and the constants and
moduli are unchanged. -/
private theorem probe_pathEstimates_transport {P0 Q : FreePath F} (hQ : Q = P0)
    {f : ℂ → ComplexSpace n} {Ucl : Set ℂ} (hUc : IsOpen Ucl) (hfa : AnalyticOnNhd ℂ f Ucl)
    {D : Bool → Fin m → BandDetermination Q}
    (hD : ∀ sign j, D sign j = chartDetermination E Q f Ucl hUc hfa)
    {N : ℕ} {w S : ℝ} (H : PathEstimates Q D N w S) {w' S' : ℝ} (hw : w' = w) (hS : S' = S) :
    ∃ H' : PathEstimates P0 (fun _ _ => chartDetermination E P0 f Ucl hUc hfa) N w' S',
      H'.constant = H.constant ∧ H'.polylogPower = H.polylogPower ∧
      (∀ u, H'.error.value u = H.error.value u) ∧
      ∀ (power : ℕ) (u : ℝ), (H'.exceptional_error power).value u =
        (H.exceptional_error power).value u := by
  subst hQ hw hS
  have hD' : D = fun _ _ => chartDetermination E Q f Ucl hUc hfa :=
    funext fun sign => funext fun j => hD sign j
  subst hD'
  exact ⟨H, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- Path estimates of a path, with the chart determination of a region, moved to a restricted
path `Pt` (the path `P0` started at `s`), a later start, and a region `U` equal to `Ucl`, with
an ordinary function `f'` equal to `f`. -/
private theorem probe_member_pathEstimates {P0 Pt : FreePath F} {s : ℝ}
    {hs : P0.start ≤ s} {hsa : s < P0.anchor} (hPt : Pt = FreePath.withStart P0 s hs hsa)
    {f f' : ℂ → ComplexSpace n} (hff : f' = f) {Ucl U : Set ℂ} (hUc : IsOpen Ucl)
    (hfa : AnalyticOnNhd ℂ f Ucl) (hUU : U = Ucl) (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f' U) {N : ℕ} {w S₁ S₀ : ℝ} (hS : S₁ ≤ S₀)
    (H : PathEstimates P0 (fun _ _ => chartDetermination E P0 f Ucl hUc hfa) N w S₁) :
    ∃ H' : PathEstimates Pt (fun _ _ => chartDetermination E Pt f' U hU hf) N w S₀,
      H'.constant = H.constant ∧ H'.polylogPower = H.polylogPower ∧
      (∀ u, H'.error.value u = H.error.value u) ∧
      ∀ (power : ℕ) (u : ℝ), (H'.exceptional_error power).value u =
        (H.exceptional_error power).value u := by
  subst hPt hff hUU
  obtain ⟨H', h1, h2, h3, h4⟩ := probe_later_fields H hS
  exact ⟨Hilbert16.OneRateLayers.PathSupply.PathEstimates.withStart H' hs hsa, h1, h2, h3, h4⟩

/-- Angular ranges from a later start lie in the angular ranges of the restricted path. -/
private theorem probe_angularRange_withStart (P : FreePath F) (s : ℝ) (hs : P.start ≤ s)
    (hsa : s < P.anchor) (j : Fin m) (w S₁ S₀ : ℝ) (h : S₁ ≤ S₀) :
    angularRange (FreePath.withStart P s hs hsa) j w S₀ ⊆ angularRange P j w S₁ := by
  intro z hz
  exact ⟨lt_of_le_of_lt h hz.1, hz.2⟩

private theorem exists_probeTest_path (X : ChartDispersal A word array E)
    (R : PacketRequest m n k b) (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (hA' : Saturated A')
    (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working))
    (hX₀_glob : X₀.GlobalRules)
    (P : ℕ → FreePath F) (hP : ProbeChartPaths X R T σ₀ X₀ P)
    (Sup : ChartVariationSupply E X₀ (probeOrdinary T σ₀ X₀)) (hSup : Sup.path = P)
    {J : ℕ} (V : ControlledPathVariations X₀ J) (_hVw : V.width = Sup.width)
    (hVp : V.path = Sup.path) (hVf : V.first = Sup.first)
    (hVd : ∀ q sign j, V.determination q sign j =
      chartDetermination E (V.path q) (probeOrdinary T σ₀ X₀ q) (Sup.region q)
        (Sup.region_open q) (Sup.analytic q))
    (U : UniformPathEstimates V ((X.plan R).working.jetOrder + (X.plan R).working.taylorOrder))
    (UC : UniformContourConstruction U (X.plan R).working.minimumSideWeight 2
      (probeCeiling (X.plan R).working))
    (hUC : ∀ q h, (UC.construction q h).geometry.commonStart =
        (V.path q).anchor - seedBackstep (X.plan R).working / 2 ∧
      (UC.construction q h).geometry.sideWeight =
        max (X.plan R).working.minimumSideWeight (AimedContours.dominanceWeight F))
    (q : ℕ) (h : UC.first ≤ q)
    (herr : ∀ u, (V.path q).anchor - seedBackstep (X.plan R).working / 2 < u →
      UC.error.value u < 1 / 4)
    (hexp : 4 ≤ Real.exp ((V.path q).anchor - seedBackstep (X.plan R).working / 2))
    (hthin : UC.constant < Real.exp ((V.path q).anchor - seedBackstep (X.plan R).working / 2))
    : ∃ t : PacketTest F n b (X.plan R).working,
      ProbeTestSpec X R T σ₀ X₀ UC q t ∧
      (∃ (hs' : (V.path q).start ≤ (V.path q).anchor - (X.plan R).working.backstep)
        (hsa' : (V.path q).anchor - (X.plan R).working.backstep < (V.path q).anchor),
        t.path = FreePath.withStart (V.path q)
          ((V.path q).anchor - (X.plan R).working.backstep) hs' hsa') ∧
      ∃ Cx : ChartPathContext E t.path t.ordinary.value, Cx.region = Sup.region q ∧
        ∀ sign j, t.geometry.determination sign j =
          chartDetermination E t.path t.ordinary.value Cx.region Cx.region_open
            Cx.analytic := by
  classical
  have hB0 : 0 < seedBackstep (X.plan R).working := seedBackstep_pos (X.plan R).working
  have hB2 : seedBackstep (X.plan R).working / 2 = (X.plan R).working.backstep + 3 := by
    unfold seedBackstep; ring
  have hbs := (X.plan R).working.backstep_nonnegative
  set s := (V.path q).anchor - (X.plan R).working.backstep with hs_def
  have hs : (V.path q).start ≤ s := by have := V.backstep q; linarith
  have hsa : s < (V.path q).anchor := by
    have := (X.plan R).working.backstep_positive; linarith
  have hs0s : (V.path q).anchor - seedBackstep (X.plan R).working / 2 ≤ s := by linarith
  have hes0 : Real.exp ((V.path q).anchor - seedBackstep (X.plan R).working / 2) ≤ Real.exp s := Real.exp_le_exp.2 hs0s
  let CC := UC.construction q h
  have hG₀s : CC.geometry.commonStart ≤ s := by rw [(hUC q h).1]; exact hs0s
  have hG₀w : CC.geometry.sideWeight =
      max (X.plan R).working.minimumSideWeight (AimedContours.dominanceWeight F) := (hUC q h).2
  obtain ⟨G₁, hG₁s, hG₁d, hG₁w, hG₁p, hG₁e, hG₁c, hG₁err, hG₁j, hG₁pl, hG₁b, hG₁r, hG₁cut,
    hG₁low, _⟩ := angularGeometry_exists_chartCut_real_at CC.geometry s hG₀s
  have hsG₁ : s ≤ G₁.commonStart := le_of_eq hG₁s.symm
  let P' := FreePath.withStart (V.path q) s hs hsa
  let G : AngularGeometry P' := AngularGeometry.withStart G₁ hs hsa hsG₁
  have hGcs : G.commonStart = s := by change G₁.commonStart = s; exact hG₁s
  have hG₁det : ∀ sign j, G₁.determination sign j = chartDetermination E (V.path q)
      (probeOrdinary T σ₀ X₀ q) (Sup.region q) (Sup.region_open q) (Sup.analytic q) := by
    intro sign j
    rw [hG₁d]
    exact (CC.determination sign j).trans (hVd q sign j)
  have hGdet : ∀ sign j, G.determination sign j = chartDetermination E P'
      (probeOrdinary T σ₀ X₀ q) (Sup.region q) (Sup.region_open q) (Sup.analytic q) := by
    intro sign j
    change BandDetermination.withStart (G₁.determination sign j) hs hsa = _
    rw [hG₁det sign j]
    rfl
  have hroom_re : ∀ sign j z, z ∈ (G.room sign j).domain → s < z.re := by
    intro sign j z hz
    have h1 := hz.1
    rw [G.common_start, hGcs] at h1
    exact h1
  have hGc : G.constant ≤ UC.constant := by
    change G₁.constant ≤ _; rw [hG₁c]; exact UC.bound q h
  have hthinz : ∀ sign j z, z ∈ (G.room sign j).domain → |z.im| < 1 := by
    intro sign j z hz
    have hre := hroom_re sign j z hz
    have h1 := G.angular_width sign j z hz
    have hr := exp_le_rate G sign j (show G.commonStart < z.re by rw [hGcs]; exact hre)
    have hexpre : Real.exp s ≤ Real.exp z.re := Real.exp_le_exp.2 hre.le
    have hpos : 0 < Real.exp z.re := Real.exp_pos _
    have hG0 := G.constant_positive
    calc |z.im| ≤ G.constant / P'.rate j z.re := h1
      _ ≤ G.constant / Real.exp z.re := div_le_div_of_nonneg_left hG0.le hpos hr
      _ < 1 := by rw [div_lt_one hpos]; linarith
  set x : Space n := fun j => T.point (σ₀ q) (Fin.castAdd k j)
  set δ := probeMemberRate (X.plan R).working X₀ q
  obtain ⟨_, _, K_c, -, hKL, hKv⟩ := probeRate_compact (X.plan R).working
  have hBeff0 : 0 ≤ seedBackstep (X.plan R).working + 2 + (q : ℝ) := by
    have := Nat.cast_nonneg (α := ℝ) q; linarith
  have hδpos : 0 < δ := probeMemberRate_pos (X.plan R).working X₀ q
  have hδle : δ ≤ probeRate (X.plan R).working := probeMemberRate_le (X.plan R).working X₀ q
  have hδB : δ * (seedBackstep (X.plan R).working + 2 + (q : ℝ)) ≤ probeRate (X.plan R).working :=
    probeMemberRate_mul_backstep_le (X.plan R).working X₀ q
  have hxs : (fun j => (x j : ℂ)) ∈ (X.plan R).working.ordinary.smaller := T.ordinary_range _
  obtain ⟨O, hOv, hOs, hOw, hOd, hOr⟩ := exists_probeInterpolant_test_at b x hδpos
    (probeCenter X₀ q) (X.plan R).working.jetOrder (s - 1)
  have hOf : O.value = probeOrdinary T σ₀ X₀ q := hOv
  let t : PacketTest F n b (X.plan R).working :=
    { path := P'
      ordinary := O
      workingAnchor := (V.path q).anchor
      working_anchor_after_tuning := le_rfl
      geometry := G
      geometry_order := by change _ ≤ G₁.jetOrder; rw [hG₁j]; exact CC.order
      side_weight_guard := by change _ ≤ G₁.sideWeight; rw [hG₁w]; exact CC.side_weight
      join_epsilon_guard := fun j => by
        change G₁.epsilon j ≤ _
        rw [hG₁e]
        exact (CC.epsilon_bound j).trans (min_le_left _ _)
      full_ordinary_range := fun sign j z hz _ => by
        have hre := hroom_re sign j z hz
        have him := hthinz sign j z hz
        refine ⟨by rw [hOd]; exact ⟨by linarith, him⟩, ?_⟩
        rw [hOv]
        refine hKL (hKv x hxs δ (probeCenter X₀ q)
          (seedBackstep (X.plan R).working + 2 + (q : ℝ))
          hδpos hδle hBeff0 hδB z ?_ him.le)
        have hanch : (V.path q).anchor = (X₀.path q).anchor := V.same_anchor q
        dsimp [probeCenter, s] at hre ⊢
        rw [hanch] at hre
        linarith
      backstep_room := by rw [hOs]; linarith
      path_backstep := by change s ≤ _; linarith
      geometry_backstep := by change G₁.commonStart = _; exact hG₁s }
  have hrooms : ChartTestRooms E t := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sign j z _ l
      change (G.determination sign j).background z l = E.background (O.value z) l
      rw [hGdet, hOf]
      rfl
    · intro sign j u hu
      change (G₁.room sign j).start < u at hu
      rw [G₁.common_start] at hu
      exact hG₁cut sign j u hu
    · change G₁.sidePower + 2 ≤ (G₁.bufferPower : ℝ)
      rw [hG₁p, CC.side_power, hG₁b]
      have : (6 : ℝ) ≤ ((max CC.geometry.bufferPower 6 : ℕ) : ℝ) := by
        exact_mod_cast le_max_right _ _
      linarith
    · intro sign j hj u hu
      change (G₁.room sign j).start < u at hu
      rw [G₁.common_start] at hu
      exact hG₁low sign j hj u hu
  have hfa : AnalyticOnNhd ℂ t.ordinary.value (Sup.region q) := by
    change AnalyticOnNhd ℂ O.value _
    rw [hOf]
    exact Sup.analytic q
  have hdet' : ∀ sign j, t.geometry.determination sign j =
      chartDetermination E t.path t.ordinary.value (Sup.region q) (Sup.region_open q) hfa := by
    intro sign j
    change G.determination sign j = _
    rw [hGdet sign j]
    exact chartDetermination_congr E P' hOf.symm rfl _ _ _ _
  have hdomX : (V.path q).domain = (X₀.path q).domain := by
    rw [hVp, hSup]; exact (hP q).1
  have hsmall : ∀ z ∈ t.path.domain,
      t.path.freeLog z (pathSmallestFree t.path) = Complex.exp z :=
    explicit_smallestFree X₀ q t.path hdomX (V.same_free q)
  have hlowG : ∀ sign (j : Fin m), j.val = 0 → ∀ u, G.commonStart < u →
      -(1 / P'.rate j u) ≤ (G.room sign j).lower u := fun sign j hj u hu =>
    hG₁low sign j hj u hu
  have hlog : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z := by
    intro sign j z hz
    refine chartRooms_logRegion_of G hGdet hlowG s ?_ sign j z hz (hroom_re sign j z hz)
    intro u hu
    have hcs : G.commonStart < u := by rw [hGcs]; exact hu
    refine ⟨⟨?_, fun j => ?_⟩, hcs⟩
    · change G₁.error.value u < 1 / 4
      rw [hG₁err]
      exact lt_of_le_of_lt (UC.error_bound q h u) (herr u (by linarith))
    · exact le_trans hexp (le_trans (Real.exp_le_exp.2 (by linarith)) (exp_le_rate G true j hcs))
  have hctx : ∃ Cx : ChartPathContext E (V.path q) (probeOrdinary T σ₀ X₀ q),
      Cx.region = Sup.region q := by
    have h1 := exists_probeContext hA' Sup q
      (hVf ▸ (U.first_after.trans (UC.first_after.trans h))) (by rw [← hVp]; exact hdomX)
      (by rw [← hVp]; exact V.same_free q)
    rw [← hVp] at h1
    exact h1
  obtain ⟨Cx₀, hCx₀⟩ := hctx
  obtain ⟨Cx, hCx⟩ := (Cx₀.withStart hs hsa).congr hOf.symm
  have heps : ∀ j, t.geometry.epsilon j = probeCeiling (X.plan R).working j := by
    intro j
    change G₁.epsilon j = _
    rw [hG₁e]
    exact CC.epsilon_eq j (min_le_right _ _)
  have hCxreg : Cx.region = Sup.region q := hCx.trans hCx₀
  have hchart :
      chartDetermination E t.path t.ordinary.value Cx.region Cx.region_open Cx.analytic =
        chartDetermination E t.path t.ordinary.value (Sup.region q)
          (Sup.region_open q) hfa :=
    chartDetermination_congr E t.path rfl hCxreg Cx.region_open (Sup.region_open q)
      Cx.analytic hfa
  have hsupplied : SuppliedTest E t (fun _ j => flagBandLift t.path j) := by
    refine ⟨rfl, ?_, ⟨Cx, ?_⟩⟩
    · intro j
      rw [heps j]
      exact min_le_right _ _
    · intro sign j
      change t.geometry.determination sign j =
        chartDetermination E t.path t.ordinary.value Cx.region Cx.region_open Cx.analytic
      rw [hchart]
      exact hdet' sign j
  have hfree_rules : FollowsFreeRules t.path := by
    have hvar : FollowsFreeRules (V.path q) := by
      rw [hVp]
      exact probeSupply_followsFreeRules hX₀_glob Sup q
    change FollowsFreeRules (FreePath.withStart (V.path q) s hs hsa)
    rw [followsFreeRules_withStart]
    exact hvar
  have hdetAll : ∀ sign j, t.geometry.determination sign j =
      chartDetermination E t.path t.ordinary.value Cx.region Cx.region_open Cx.analytic :=
    fun sign j => by
      rw [hchart]
      exact hdet' sign j
  exact ⟨t, {
    path_start := rfl
    path_anchor := rfl
    path_freeLog := rfl
    path_referenceLog := rfl
    path_referenceBackground := rfl
    ord_value := hOf
    ord_start := by rw [hOs]
    ord_halfWidth := hOw
    ord_domain := hOd
    ord_real_ref := hOr
    workingAnchor_eq := rfl
    geom_commonStart := hGcs
    geom_constant := hGc
    geom_error := fun u => by change G₁.error.value u ≤ _; rw [hG₁err]; exact UC.error_bound q h u
    geom_polylog := by change G₁.polylogPower ≤ _; rw [hG₁pl]; exact UC.polylog_bound q h
    geom_buffer := by change G₁.bufferPower ≤ _; rw [hG₁b]; exact max_le_max (UC.buffer_bound q h) le_rfl
    geom_sideWeight := by change G₁.sideWeight = _; rw [hG₁w]; exact hG₀w
    geom_epsilon := heps
    room_broad := fun sign j z hz => CC.broad_range sign j ((hG₁r sign j).2 hz)
    det_background := fun sign j z _ l => by
      change (G.determination sign j).background z l = _
      rw [hGdet]
      rfl
    supplied_test := hsupplied
    follows_free := hfree_rules
    rooms := hrooms
    log_region := hlog }, ⟨hs, hsa, rfl⟩, ⟨Cx, hCxreg, hdetAll⟩⟩

/- Proof sketch (it sits at the end of this file so that its private lemmas are visible).
source: 02-flags.tex:338–407; 03-separation.tex:91–112,1211–1218,1237,1277–1284,1335–1374.
idea: the proof of `suppliedFree_probeTestsAt` above, verbatim, with one more conjunct,
`ChartFamilyStarts E I.test` (PathSupply/FamilyStarts.lean). Fix the order `N`. Take `J` with
`N + 2 ≤ J` and the uniform estimates `U_N` from `Packages.flag_path_estimates hA' hB0.le X₀ N`, and the
variation `V_N` of `Sup.variations J` (same paths `Sup.path`, width `Sup.width`, first index `Sup.first`,
chart determinations on `Sup.region`). The members are `tst i` at the index `i + q₀`, on
`FreePath.withStart (V.path (i + q₀)) s` (same domain, free logarithms, reference logarithms and
backgrounds; anchor = working anchor, `ProbeMemberSpec`), with the chart context `Cx` of
`exists_probeMember` (`Cx.region = Sup.region (i + q₀)`, `hCxreg`) whose chart determination is the
test's. For `i + q₀ ≥ U_N.first`: the estimates of `U_N` hold on the angular ranges from
`(V_N.path (i + q₀)).anchor − B` with the common constant, polylog power, error and exceptional
errors; move them to the test path (the chart determination reads the free logarithms and the domain,
both equal) and to every later start (`PathEstimates.exists_later`), as `seed_estimates`
(SeedFamilyData.lean:62) does per member. Backgrounds of order `J`: `V_N.background` on the same
ranges, as `seed_backgrounds`, with constants at most the variation's. The finitely many members with
`i + q₀ < U_N.first`: from their contexts at orders `N` and `J` (`Cx.estimates`, `Cx.backgrounds`) at
one later start; enlarge `M` and the constants to the finite maxima. Ordinary tests of order `N`: the
probe returns `b + (t − b) e^{−δ_q (z − c_q)}` with `δ_q ≤ deltaBound` on the strip of half width
one inside the chart region (`Sup.region_strip`), started at `S₀` (the start may lie at most one unit
after `S₀`); their real jets of every positive order are bounded by one vanishing modulus
(`probeJet_bounds`). For the finitely many members below `U_N.first`, `OrdinaryTest.exists_late` from
one fixed order-`N` test of each (`Cx.ordinary N 0`, its start below `S₀` once `M` exceeds it) gives
the start `S₀ + 1` and one modulus for every `S₀` (the cut domains decrease in `S₀`).
`M := max (offsets) 0`, width `Sup.width`.
constants: as in `suppliedFree_probeTestsAt`. -/
set_option maxHeartbeats 800000 in
/-- `suppliedFree_probeTestsAt` whose probe families also have the later-order chart controls from
common starts (`ChartFamilyStarts`).
Source: 02-flags.tex:338–407; 03-separation.tex:91–112,1146–1166,1211–1218,1288–1299,1335–1374. -/
theorem suppliedFree_probeTestsAt_starts (X : ChartDispersal A word array E)
    (W : PacketRegimeWitness X.core) {p : ℕ} (M : Fin p → Fin n → ℝ)
    (R₀ : PacketRequest m n k b) (hR₀ : R₀.retainedJoins = ∅)
    (K : Set (ComplexSpace n)) (hK : IsCompact K) (hKb : K ∈ 𝓝 (fun j => (b j : ℂ))) :
    ∃ (room : Set (Space n)) (deltaBound : ℝ), IsOpen room ∧ b ∈ room ∧ 0 < deltaBound ∧
      ∀ t ∈ room, OrdinaryConstraint b M (fun j => (t j : ℂ)) → ∃ (R : PacketRequest m n k b)
        (I : ControlledPacketTests F b (X.plan R).working ℕ)
        (Ev : ∀ q, PacketEvaluation X.core (I.test q))
        (targets : PacketTargets X.core (X.plan R).working) (delta lead : ℕ → ℝ),
        R₀.GrowthExtension R ∧
        SuppliedFreeFamily X I Ev ∧
        (X.plan R).working.retainedJoins = ∅ ∧ (X.plan R).working.ordinary.larger ⊆ K ∧
        (fun j => (t j : ℂ)) ∈ (X.plan R).working.ordinary.smaller ∧
        (∀ q, 0 < delta q) ∧ Tendsto delta atTop (𝓝 0) ∧ (∀ q, delta q ≤ deltaBound) ∧
        (∀ q, 0 ≤ lead q) ∧ Tendsto lead atTop atTop ∧
        Tendsto (fun q => delta q * lead q) atTop (𝓝 0) ∧
        (∀ q, (I.test q).path.anchor = (I.test q).workingAnchor) ∧
        (∀ q j, targets.point q (Fin.castAdd k j) = t j) ∧
        (∀ q, (I.test q).input (((I.test q).workingAnchor + lead q : ℝ) : ℂ) =
          fun j => (targets.point q j : ℂ)) ∧
        (∀ q, (Ev q).lift true X.core.firstBand = targets.lift q) ∧
        (∀ q z j, (I.test q).ordinary.value z j =
          (b j : ℂ) + ((t j - b j : ℝ) : ℂ) *
            Complex.exp (-(delta q : ℂ) *
              (z - (((I.test q).workingAnchor + lead q : ℝ) : ℂ)))) ∧
        (∀ q z, OrdinaryConstraint b M ((I.test q).ordinary.value z)) ∧
        Hilbert16.PacketCalculus.TestsValueOffsetProfile I (fun _ => t)
          (fun q => (I.test q).workingAnchor + lead q) ∧
        ChartFamilyStarts E I.test ∧
        ∃ index : ℕ → ℕ, StrictMono index ∧ ∀ q,
          (fun j => targets.point q (Fin.natAdd n j)) = fun j => W.point (index q) (Fin.natAdd n j) := by
  classical
  have _ := hK
  obtain ⟨R, room, hgrowth, hroom_open, hb_room, hjoins, hlarger_sub_K, ht_small, ht_ord⟩ :=
    exists_probe_working_request_at X R₀ hR₀ K hKb
  obtain ⟨hρ0, hρ1, -⟩ := probeRate_compact (X.plan R).working
  refine ⟨room, probeRate (X.plan R).working, hroom_open, hb_room, hρ0, fun t ht hM => ?_⟩
  obtain ⟨T₀, hT₀_ord, hT₀_free⟩ := exists_probeTargets_along X W t (ht_ord t ht) (ht_small t ht)
  have hB0 : 0 < seedBackstep (X.plan R).working := seedBackstep_pos (X.plan R).working
  have hB2 : seedBackstep (X.plan R).working / 2 = (X.plan R).working.backstep + 3 := by
    unfold seedBackstep; ring
  have hbs := (X.plan R).working.backstep_nonnegative
  obtain ⟨σ₀, A', hA', X₀, hσ₀, _, hX₀_glob, hX₀_dom, hX₀_hit⟩ :=
    exists_aimedPaths T₀.flag T₀.flag_saturated X.nodes_pos (seedBackstep (X.plan R).working) hB0
  obtain ⟨P, hP⟩ := exists_probeChartPaths X R T₀ σ₀ X₀
  obtain ⟨Sup, hSup⟩ := chartVariationSupply_of_probePaths X R T₀ σ₀ hA' X₀ hX₀_dom P hP
  set N := (X.plan R).working.jetOrder + (X.plan R).working.taylorOrder
  obtain ⟨J, hJ, hU⟩ := Packages.flag_path_estimates_proof hA' hB0.le X₀ N
  have hJ1 : 1 ≤ J := by omega
  obtain ⟨V, hVw, hVp, hVf, hVd⟩ := Sup.variations J
  obtain ⟨U⟩ := hU V
  obtain ⟨UC, hUC⟩ := AimedContours.exists_uniformContours_seed U hB0
    (X.plan R).working.minimumSideWeight 2 (X.plan R).working.minimumSideWeight_positive
    ⟨le_rfl, by norm_num⟩ (probeCeiling (X.plan R).working) (probeCeiling_pos (X.plan R).working)
    hA' (by omega)
  obtain ⟨Th₀, hT₀l, hT₀s, hT₀g, hT₀sg, hT₀k⟩ := exists_standardThreshold m
  let Th : RateThreshold m := Th₀
  have hThk : ∀ e ∈ Th.comparisons, StandardKind e.1 := hT₀k
  obtain ⟨Serr, hSerr⟩ := eventually_atTop.1
    ((tendsto_order.1 UC.error.tends_zero).2 (1 / 4) (by norm_num))
  set L := max (max Serr (Real.log 4)) (Real.log (UC.constant + 1)) +
    seedBackstep (X.plan R).working / 2 + 1 with hL_def
  obtain ⟨q₂, hq₂⟩ := eventually_atTop.1
    ((Hilbert16.FlagPaths.tendsto_anchorOf V).eventually_ge_atTop L)
  obtain ⟨Kb, hKb_pos, hKb_room⟩ := ordinaryRoom_bounded (X.plan R).working.ordinary
  obtain ⟨μ, Mj, hMj, hjets⟩ := probeJet_bounds hρ0 hρ1 Kb
  set qbase := max UC.first q₂
  obtain ⟨Tf0, hthreshold0, hstartfloor0, hspec0⟩ :
      ∃ Tf0 : ControlledPacketTests F b (X.plan R).working ℕ,
        Tf0.threshold = Th ∧
        Tf0.startFloor = seedBackstep (X.plan R).working / 2 ∧
        ∀ i, ProbeTestSpec X R T₀ σ₀ X₀ UC (i + qbase) (Tf0.test i) ∧
      (∃ (hs' : (V.path (i + qbase)).start ≤
          (V.path (i + qbase)).anchor - (X.plan R).working.backstep)
        (hsa' : (V.path (i + qbase)).anchor - (X.plan R).working.backstep <
          (V.path (i + qbase)).anchor),
        (Tf0.test i).path = FreePath.withStart (V.path (i + qbase))
          ((V.path (i + qbase)).anchor - (X.plan R).working.backstep) hs' hsa') ∧
      ∃ Cx : ChartPathContext E (Tf0.test i).path (Tf0.test i).ordinary.value,
        Cx.region = Sup.region (i + qbase) ∧
        ∀ sign j, (Tf0.test i).geometry.determination sign j =
          chartDetermination E (Tf0.test i).path (Tf0.test i).ordinary.value Cx.region Cx.region_open
            Cx.analytic := by
    let q₀ := qbase
    have hfirst : ∀ i, UC.first ≤ i + q₀ := fun _ => by omega
    have hlate : ∀ i, L ≤ (V.path (i + q₀)).anchor := by
      intro i
      simpa [Hilbert16.FlagPaths.anchorOf] using hq₂ (i + q₀) (by omega)
    have hmem : ∀ i, ∃ tst : PacketTest F n b (X.plan R).working,
        ProbeTestSpec X R T₀ σ₀ X₀ UC (i + q₀) tst ∧
        (∃ (hs' : (V.path (i + q₀)).start ≤
            (V.path (i + q₀)).anchor - (X.plan R).working.backstep)
          (hsa' : (V.path (i + q₀)).anchor - (X.plan R).working.backstep <
            (V.path (i + q₀)).anchor),
          tst.path = FreePath.withStart (V.path (i + q₀))
            ((V.path (i + q₀)).anchor - (X.plan R).working.backstep) hs' hsa') ∧
        ∃ Cx : ChartPathContext E tst.path tst.ordinary.value,
          Cx.region = Sup.region (i + q₀) ∧
          ∀ sign j, tst.geometry.determination sign j =
            chartDetermination E tst.path tst.ordinary.value Cx.region Cx.region_open
              Cx.analytic := by
      intro i
      have hL' := hlate i
      have hmx1 := le_max_left (max Serr (Real.log 4)) (Real.log (UC.constant + 1))
      have hmx2 := le_max_right (max Serr (Real.log 4)) (Real.log (UC.constant + 1))
      have hmx3 := le_max_left Serr (Real.log 4)
      have hmx4 := le_max_right Serr (Real.log 4)
      have hC0 := UC.constant_positive
      refine exists_probeTest_path X R T₀ σ₀ hA' X₀ hX₀_glob P hP Sup hSup V hVw hVp hVf hVd U UC hUC
        (i + q₀) (hfirst i) ?_ ?_ ?_
      · intro u hu
        exact hSerr u (by linarith)
      · calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
          _ ≤ _ := Real.exp_le_exp.2 (by linarith)
      · calc UC.constant < UC.constant + 1 := by linarith
          _ = Real.exp (Real.log (UC.constant + 1)) := (Real.exp_log (by linarith)).symm
          _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    choose tst htst hpathx hCxx using hmem
    have hjet : ∀ i j r, r ≤ (X.plan R).working.jetOrder → ∀ u : ℝ,
        (u : ℂ) ∈ (tst i).ordinary.domain →
        ‖realJet r (fun v => ((tst i).ordinary.real_reference v j : ℂ)) u‖ ≤ Mj ∧
        (0 < r → ‖realJet r (fun v => ((tst i).ordinary.real_reference v j : ℂ)) u‖ ≤
          μ.value u) := by
      intro i j r _hr u hu
      rw [(htst i).ord_domain] at hu
      have hu_re : (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working / 2 - 1 < u := by
        have := hu.1; simp only [Complex.ofReal_re] at this; linarith
      have hanch : (V.path (i + q₀)).anchor = (X₀.path (i + q₀)).anchor :=
        V.same_anchor (i + q₀)
      rw [hanch] at hu_re
      set δ := probeMemberRate (X.plan R).working X₀ (i + q₀)
      set τ := probeCenter X₀ (i + q₀)
      have hδpos : 0 < δ := probeMemberRate_pos (X.plan R).working X₀ (i + q₀)
      have hδ_tau : δ ≤ probeRate (X.plan R).working / (1 + |τ|) :=
        probeMemberRate_le_tau (X.plan R).working X₀ (i + q₀)
      have hδB : δ * (seedBackstep (X.plan R).working + 2 + ((i + q₀ : ℕ) : ℝ)) ≤
          probeRate (X.plan R).working :=
        probeMemberRate_mul_backstep_le (X.plan R).working X₀ (i + q₀)
      have hexp_arg : -δ * (u - τ) ≤ 1 := by
        have hgap : -(seedBackstep (X.plan R).working + 2 + ((i + q₀ : ℕ) : ℝ)) < u - τ := by
          dsimp [τ, probeCenter]
          linarith
        have hmul : -δ * (u - τ) ≤ δ * (seedBackstep (X.plan R).working + 2 + ((i + q₀ : ℕ) : ℝ)) := by
          nlinarith [hδpos.le]
        exact hmul.trans (hδB.trans hρ1)
      rw [(htst i).ord_real_ref]
      have hbd := hKb_room _ (T₀.ordinary_range (σ₀ (i + q₀))) j
      exact hjets (b j) (T₀.point (σ₀ (i + q₀)) (Fin.castAdd k j) - b j) τ δ
        hδpos hδ_tau hbd.2 hbd.1 r u hexp_arg
    obtain ⟨VT, hVTw, hVTp, hVTf, hVTd⟩ := Sup.variations (X.plan R).working.taylorOrder
    have hVTV : ∀ q, VT.path q = V.path q := fun q => by rw [hVTp, hVp]
    have hVTw' : VT.width = V.width := by rw [hVTw, hVw]
    have hbgdom : ∀ i sign j l, ((tst i).geometry.room sign j).domain ⊆
        (VT.background (i + q₀) sign j l).domain := by
      intro i sign j l z hz
      have h2 := VT.background_domain (i + q₀)
        ((hVTf.trans hVf.symm).le.trans (U.first_after.trans (UC.first_after.trans (hfirst i))))
        sign j l
      rw [hVTV, hVTw'] at h2
      exact h2 ((htst i).room_broad sign j hz)
    have hbgval : ∀ i sign j l, Set.EqOn (VT.background (i + q₀) sign j l).value
        (fun z => ((tst i).geometry.determination sign j).background z l)
        ((tst i).geometry.room sign j).domain := by
      intro i sign j l z hz
      have hr : z ∈ angularRange (VT.path (i + q₀)) j VT.width
          ((VT.path (i + q₀)).anchor - seedBackstep (X.plan R).working) := by
        rw [hVTV, hVTw']; exact (htst i).room_broad sign j hz
      have h3 : (VT.background (i + q₀) sign j l).value z =
          (VT.determination (i + q₀) sign j).background z l :=
        VT.current_background _
          ((hVTf.trans hVf.symm).le.trans (U.first_after.trans (UC.first_after.trans (hfirst i))))
          sign j l hr
      show (VT.background (i + q₀) sign j l).value z =
        ((tst i).geometry.determination sign j).background z l
      rw [h3, (htst i).det_background sign j z hz l, hVTd]
      rfl
    have hbgref : ∀ i sign j l u, (VT.background (i + q₀) sign j l).reference u =
        ((tst i).path.referenceBackground u l : ℂ) := by
      intro i sign j l u
      rw [VT.real_background, hVTV, (htst i).path_referenceBackground]
    have hret : ∀ W' : Set (Space n), IsOpen W' → b ∈ W' → ∀ i, ∃ start : ℝ, ∀ u, start ≤ u →
        (tst i).ordinary.real_reference u ∈ W' := by
      intro W' hW' hb i
      set δ := probeMemberRate (X.plan R).working X₀ (i + q₀)
      set τ := probeCenter X₀ (i + q₀)
      have hδ0 : 0 < δ := probeMemberRate_pos (X.plan R).working X₀ (i + q₀)
      have hlim : Tendsto (fun u => (tst i).ordinary.real_reference u) atTop (𝓝 b) := by
        rw [(htst i).ord_real_ref]
        refine tendsto_pi_nhds.2 fun j => ?_
        have h2 := tendsto_probeExp_real hδ0 τ
        have h3 := (tendsto_const_nhds (x := b j)).add
          ((tendsto_const_nhds (x := T₀.point (σ₀ (i + q₀))
            (Fin.castAdd k j) - b j)).mul h2)
        simpa using h3
      obtain ⟨S, hS⟩ := eventually_atTop.1 (hlim.eventually (hW'.mem_nhds hb))
      exact ⟨S, hS⟩
    let strips (i : ℕ) : OrdinaryRoomStripData (tst i) :=
      ⟨fun z hz _ hw => by
        rw [(htst i).geom_commonStart] at hz
        rw [(htst i).ord_halfWidth] at hw
        rw [(htst i).ord_domain]
        exact ⟨by linarith, hw⟩,
      fun sign j z hz => by
        have inside := ((tst i).room_ordinary_range hz).1
        rw [(htst i).ord_domain] at inside
        rw [(htst i).ord_halfWidth]
        exact inside.2⟩
    have exp_argument (i : ℕ) (z : ℂ) (hz : z ∈ (tst i).ordinary.domain) :
        -probeMemberRate (X.plan R).working X₀ (i + q₀) *
            (z.re - probeCenter X₀ (i + q₀)) ≤ 1 := by
      rw [(htst i).ord_domain] at hz
      have hz_re : (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working / 2 - 1 < z.re := by have := hz.1; linarith
      rw [V.same_anchor (i + q₀)] at hz_re
      have hδpos := probeMemberRate_pos (X.plan R).working X₀ (i + q₀)
      have hδB := probeMemberRate_mul_backstep_le (X.plan R).working X₀ (i + q₀)
      have hB := seedBackstep_pos (X.plan R).working
      have hgap : -(seedBackstep (X.plan R).working + 2 + ((i + q₀ : ℕ) : ℝ)) <
          z.re - probeCenter X₀ (i + q₀) := by
        simp only [probeCenter]
        linarith
      have hmul : -probeMemberRate (X.plan R).working X₀ (i + q₀) *
            (z.re - probeCenter X₀ (i + q₀)) ≤
          probeMemberRate (X.plan R).working X₀ (i + q₀) *
            (seedBackstep (X.plan R).working + 2 + ((i + q₀ : ℕ) : ℝ)) := by
        nlinarith
      exact hmul.trans (hδB.trans hρ1)
    let Tf : ControlledPacketTests F b (X.plan R).working ℕ :=
      { test := tst
        ordinary_forward_strip := fun i => (strips i).forward
        ordinary_room_width := fun i => (strips i).width
        startFloor := seedBackstep (X.plan R).working / 2
        start_floor := fun i sign j _ => by
          rw [(tst i).geometry.common_start sign j, (htst i).geom_commonStart, (htst i).path_anchor]
          unfold seedBackstep; linarith [(X.plan R).working.backstep_positive]
        anchorFloor := -L
        anchor_floor := fun i => by
          rw [neg_neg, (htst i).path_anchor]
          exact hlate i
        polylogBound := UC.polylogPower
        polylog_bound := fun i => (htst i).geom_polylog
        bufferBound := max UC.bufferPower 6
        buffer_bound := fun i => (htst i).geom_buffer
        free_rules := fun i => (htst i).follows_free
        cap_control := FamilyCapControl.of_variation hA' V tst (fun i => i + q₀)
          (fun i => (htst i).path_freeLog) (fun i => (htst i).path_anchor) (by
            change (X.plan R).working.backstep ≤ 2 * ((X.plan R).working.backstep + 3)
            linarith only [(X.plan R).working.backstep_nonnegative])
        commonBound := max (max Mj UC.constant) VT.constant
        commonBound_positive := lt_of_lt_of_le hMj (le_trans (le_max_left _ _) (le_max_left _ _))
        smallJets := fun _ => μ
        threshold := Th
        logarithm_comparisons := fun j => by
          obtain ⟨e, he, h⟩ := hT₀l j; exact ⟨e, he, h⟩
        speed_comparisons := fun j => by
          obtain ⟨e, he, h⟩ := hT₀s j; exact ⟨e, he, h⟩
        gap_comparisons := fun i j hij => by
          obtain ⟨e, he, h⟩ := hT₀g i j hij; exact ⟨e, he, h⟩
        speed_gap_comparisons := fun i j hij => by
          obtain ⟨e, he, h⟩ := hT₀sg i j hij; exact ⟨e, he, h⟩
        comparisons_diverge := fun i e he => by
          rw [rateExpression_eval_eq_of_referenceLog (htst i).path_referenceLog (htst i).path_anchor]
          exact standardKind_diverges (U.estimate (i + q₀) (UC.first_after.trans (hfirst i)))
            (hThk e he)
        ordinary_jet_bound := fun i j r hr u hu _ =>
          ((hjet i j r hr u hu).1).trans (le_trans (le_max_left _ _) (le_max_left _ _))
        positive_jet_small := fun _ i j r hr0 hr u hu _ _ => (hjet i j r hr u hu).2 hr0
        backgroundControl := fun i sign j l => VT.background (i + q₀) sign j l
        background_domain := fun i sign j l _ hz => hbgdom i sign j l hz.1
        background_value := hbgval
        background_reference := hbgref
        background_bound := fun _ _ _ _ =>
          (VT.background_bound _ _ _ _).trans (le_max_right _ _)
        geometry_bound := fun i =>
          (htst i).geom_constant.trans (le_trans (le_max_right _ _) (le_max_left _ _))
        geometry_error := UC.error
        geometry_error_bound := fun i u _ => (htst i).geom_error u
        individual_return := hret
        ordinary_room_growth := OrdinaryRoomGrowth.of_exp_ordinary tst Th (max UC.bufferPower 6)
          (fun i => (htst i).geom_buffer) (fun i => probeMemberRate (X.plan R).working X₀ (i + q₀))
          (fun i => probeCenter X₀ (i + q₀)) (fun i j => T₀.point (σ₀ (i + q₀)) (Fin.castAdd k j) - b j)
          (probeRate (X.plan R).working) Kb 1 (fun i => (probeMemberRate_pos _ X₀ (i + q₀)).le)
          (fun i => probeMemberRate_le _ X₀ (i + q₀))
          (fun i j => (hKb_room _ (T₀.ordinary_range (σ₀ (i + q₀))) j).1)
          exp_argument
          (fun i z => congrFun (htst i).ord_value z)
        ordinary_room_drift := OrdinaryRoomDrift.of_exp_ordinary tst
          (fun i => probeMemberRate (X.plan R).working X₀ (i + q₀))
          (fun i => probeCenter X₀ (i + q₀)) (fun i j => T₀.point (σ₀ (i + q₀)) (Fin.castAdd k j) - b j)
          (probeRate (X.plan R).working) Kb 1 (fun i => (probeMemberRate_pos _ X₀ (i + q₀)).le)
          (fun i => probeMemberRate_le _ X₀ (i + q₀))
          (fun i j => (hKb_room _ (T₀.ordinary_range (σ₀ (i + q₀))) j).1)
          exp_argument
          (fun i z => congrFun (htst i).ord_value z)
          (fun i => (htst i).ord_real_ref)
        ordinary_derivative_taylor :=
          OrdinaryDerivativeTaylor.of_exponential tst strips
            (fun i => probeMemberRate (X.plan R).working X₀ (i + q₀))
            (fun i => probeCenter X₀ (i + q₀)) (fun i j => T₀.point (σ₀ (i + q₀)) (Fin.castAdd k j) - b j)
            (probeRate (X.plan R).working) Kb 1 hKb_pos
            (fun i => ⟨(probeMemberRate_pos _ X₀ (i + q₀)).le, probeMemberRate_le _ X₀ (i + q₀)⟩)
            (fun i j => (hKb_room _ (T₀.ordinary_range (σ₀ (i + q₀))) j).1)
            exp_argument
            (fun i z j => congrFun (congrFun (htst i).ord_value z) j) _ }
    exact ⟨Tf, rfl, rfl, fun i => ⟨htst i, hpathx i, hCxx i⟩⟩

  obtain ⟨Hc, hHc_cmp, hHc⟩ := X.family_coverage R Tf0
    (fun i => (hspec0 i).1.rooms)
  obtain ⟨qlate, hqlate⟩ := probe_tail_ready V hA' hJ1 Hc
    (fun e he => standardKind_of_chartComparison (hHc_cmp e he))
  set q₀ := qlate + qbase
  let Tf := Tf0.reindex (fun i => i + qlate)
  let tst := Tf.test
  have hstartfloor : Tf.startFloor = seedBackstep (X.plan R).working / 2 := hstartfloor0
  have hfirst : ∀ i, UC.first ≤ i + q₀ := fun _ => by omega
  have hfullspec : ∀ i, ProbeTestSpec X R T₀ σ₀ X₀ UC (i + q₀) (tst i) ∧
      (∃ (hs' : (V.path (i + q₀)).start ≤
          (V.path (i + q₀)).anchor - (X.plan R).working.backstep)
        (hsa' : (V.path (i + q₀)).anchor - (X.plan R).working.backstep <
          (V.path (i + q₀)).anchor),
        (tst i).path = FreePath.withStart (V.path (i + q₀))
          ((V.path (i + q₀)).anchor - (X.plan R).working.backstep) hs' hsa') ∧
      ∃ Cx : ChartPathContext E (tst i).path (tst i).ordinary.value,
        Cx.region = Sup.region (i + q₀) ∧
        ∀ sign j, (tst i).geometry.determination sign j =
          chartDetermination E (tst i).path (tst i).ordinary.value Cx.region Cx.region_open
            Cx.analytic := by
    intro i
    simpa only [tst, Tf, ControlledPacketTests.reindex, q₀, Nat.add_assoc] using hspec0 (i + qlate)
  have hspec := fun i => (hfullspec i).1
  have hpathx := fun i => (hfullspec i).2.1
  have hCxx := fun i => (hfullspec i).2.2

  have hThk : ∀ e ∈ Tf.threshold.comparisons, StandardKind e.1 := by
    intro e he
    change e ∈ Tf0.threshold.comparisons at he
    rw [hthreshold0] at he
    exact hT₀k e he
  have hEv : ∀ i, ∃ Ev : PacketEvaluation X.core (tst i),
      Ev.lift = (fun _ j => flagBandLift (tst i).path j) ∧
        ChartBackgroundEvaluation X.toFlagRawJet X.nodes_pos Ev := by
    intro i
    obtain ⟨_, _, Cx, hdet⟩ := (hspec i).supplied_test
    refine exists_chartEvaluation X (X.ordinary_chart R) (tst i) Cx.region_open Cx.analytic
      Cx.smallest_free hdet (hspec i).log_region Hc (hHc (i + qlate)) ?_
    intro sign j z hz e he
    rw [rateExpression_eval_eq_of_referenceLog (hspec i).path_referenceLog (hspec i).path_anchor]
    refine hqlate (i + q₀) (by omega) z.re ?_ e he
    have hre := hz.1
    rw [(tst i).geometry.common_start sign j, (hspec i).geom_commonStart] at hre
    change (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working < z.re
    linarith
  choose Ev hEvl hEvc using hEv
  have htst : ∀ i, ProbeMemberSpec X R T₀ σ₀ X₀ UC (i + q₀) (tst i) (Ev i) := by
    intro i
    exact {
      path_start := (hspec i).path_start
      path_anchor := (hspec i).path_anchor
      path_freeLog := (hspec i).path_freeLog
      path_referenceLog := (hspec i).path_referenceLog
      path_referenceBackground := (hspec i).path_referenceBackground
      ord_value := (hspec i).ord_value
      ord_start := (hspec i).ord_start
      ord_halfWidth := (hspec i).ord_halfWidth
      ord_domain := (hspec i).ord_domain
      ord_real_ref := (hspec i).ord_real_ref
      workingAnchor_eq := (hspec i).workingAnchor_eq
      geom_commonStart := (hspec i).geom_commonStart
      geom_constant := (hspec i).geom_constant
      geom_error := (hspec i).geom_error
      geom_polylog := (hspec i).geom_polylog
      geom_buffer := (hspec i).geom_buffer
      geom_sideWeight := (hspec i).geom_sideWeight
      geom_epsilon := (hspec i).geom_epsilon
      room_broad := (hspec i).room_broad
      det_background := (hspec i).det_background
      ev_lift := hEvl i
      chart_bg_eval := hEvc i
      supplied_test := by rw [hEvl i]; exact (hspec i).supplied_test
      follows_free := (hspec i).follows_free
      rooms := (hspec i).rooms
    }
  let σ : ℕ → ℕ := fun q => σ₀ (q + q₀)
  have hσ : StrictMono σ := hσ₀.comp (fun _ _ h => Nat.add_lt_add_right h q₀)
  let targets : PacketTargets X.core (X.plan R).working := probeTargets_reindex T₀ σ hσ
  let delta : ℕ → ℝ := fun q => probeMemberRate (X.plan R).working X₀ (q + q₀)
  let lead : ℕ → ℝ := fun q => ((q + q₀ : ℕ) : ℝ)
  have hlead_top : Tendsto lead atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge M
    refine eventually_atTop.2 ⟨N₀, fun q hq => ?_⟩
    have h1 : (N₀ : ℝ) ≤ ((q + q₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ ≤ q + q₀)
    exact hN₀.trans h1
  have hden1_top : Tendsto (fun q : ℕ => ((q + q₀ : ℕ) : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 hlead_top
  have hinv_zero : Tendsto (fun q : ℕ => probeRate (X.plan R).working / (((q + q₀ : ℕ) : ℝ) + 1))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden1_top
  have hformula : ∀ q z j, (tst q).ordinary.value z j =
      (b j : ℂ) + ((t j - b j : ℝ) : ℂ) *
        Complex.exp (-(delta q : ℂ) *
          (z - (((tst q).workingAnchor + lead q : ℝ) : ℂ))) := by
    intro q z j
    have hcenter : (tst q).workingAnchor + lead q = probeCenter X₀ (q + q₀) := by
      change (tst q).workingAnchor + ((q + q₀ : ℕ) : ℝ) = _
      rw [(htst q).workingAnchor_eq, V.same_anchor]
      rfl
    change (tst q).ordinary.value z j = _
    rw [(htst q).ord_value, hcenter]
    change probeInterpolant b (fun j' => T₀.point (σ q) (Fin.castAdd k j'))
      (delta q) (probeCenter X₀ (q + q₀)) z j = _
    unfold probeInterpolant
    dsimp only
    rw [hT₀_ord (σ q) j]
  have hcen : ∀ q, (tst q).workingAnchor + lead q = probeCenter X₀ (q + q₀) := by
    intro q
    change (tst q).workingAnchor + ((q + q₀ : ℕ) : ℝ) = _
    rw [(htst q).workingAnchor_eq, V.same_anchor]
    rfl
  have hδτ : ∀ q, delta q ≤ probeRate (X.plan R).working /
      (1 + |(tst q).workingAnchor + lead q|) := by
    intro q
    rw [hcen q]
    exact probeMemberRate_le_tau (X.plan R).working X₀ (q + q₀)
  have hδS : ∀ q, delta q * (lead q + seedBackstep (X.plan R).working / 2 + 1) ≤ 1 / 2 :=
    fun q => probeMemberRate_half_bound (X.plan R).working X₀ (q + q₀)
  have hS : (X.plan R).working.backstep ≤ seedBackstep (X.plan R).working / 2 + 1 := by
    linarith [hB2]
  have hanc : ∀ q, (tst q).path.anchor = (tst q).workingAnchor := fun q =>
    ((htst q).path_anchor).trans ((htst q).workingAnchor_eq).symm
  have hhw : ∀ q, (tst q).ordinary.halfWidth = 1 := fun q => (htst q).ord_halfWidth
  have hre : ∀ q sign j (z : ℂ), z ∈ ((tst q).geometry.room sign j).domain →
      (tst q).path.anchor - seedBackstep (X.plan R).working / 2 < z.re := by
    intro q sign j z hz
    have h1 : ((tst q).geometry.room sign j).start < z.re := hz.1
    rw [(tst q).geometry.common_start sign j, (htst q).geom_commonStart] at h1
    rw [(htst q).path_anchor]
    linarith
  have hVO := tests_valueOffsetProfile_of_probe Tf t delta lead (probeRate (X.plan R).working)
    (probeRate_compact (X.plan R).working).1 (probeRate_compact (X.plan R).working).2.1
    (fun q => probeMemberRate_pos (X.plan R).working X₀ (q + q₀)) hδτ (by simpa only [hstartfloor] using hδS) (by simpa only [hstartfloor] using hS) hanc hhw (by simpa only [hstartfloor] using hre)
    hformula
  have hSf : ∀ i : ℕ, Sup.first ≤ i + q₀ := fun i => by
    rw [← hVf]
    exact U.first_after.trans (UC.first_after.trans (hfirst i))
  have hjetN : ∀ (i : ℕ) (j : Fin n) (r : ℕ) (u : ℝ), (u : ℂ) ∈ (tst i).ordinary.domain →
      0 < r → ‖realJet r (fun v => ((tst i).ordinary.real_reference v j : ℂ)) u‖ ≤ μ.value u := by
    intro i j r u hu hr
    have hu' := hu
    rw [(htst i).ord_domain] at hu'
    have hu_re : (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working / 2 - 1 < u := by
      have := hu'.1; simp only [Complex.ofReal_re] at this; unfold seedBackstep; linarith [(X.plan R).working.backstep_positive]
    have hanch : (V.path (i + q₀)).anchor = (X₀.path (i + q₀)).anchor :=
      V.same_anchor (i + q₀)
    rw [hanch] at hu_re
    set δ := probeMemberRate (X.plan R).working X₀ (i + q₀) with hδ_def
    set τ := probeCenter X₀ (i + q₀) with hτ_def
    have hδpos : 0 < δ := probeMemberRate_pos (X.plan R).working X₀ (i + q₀)
    have hδ_tau : δ ≤ probeRate (X.plan R).working / (1 + |τ|) :=
      probeMemberRate_le_tau (X.plan R).working X₀ (i + q₀)
    have hδB : δ * (seedBackstep (X.plan R).working + 2 + ((i + q₀ : ℕ) : ℝ)) ≤
        probeRate (X.plan R).working :=
      probeMemberRate_mul_backstep_le (X.plan R).working X₀ (i + q₀)
    have hexp_arg : -δ * (u - τ) ≤ 1 := by
      have hgap : -(seedBackstep (X.plan R).working + 2 + ((i + q₀ : ℕ) : ℝ)) < u - τ := by
        dsimp [τ, probeCenter]
        linarith
      have hmul : -δ * (u - τ) ≤
          δ * (seedBackstep (X.plan R).working + 2 + ((i + q₀ : ℕ) : ℝ)) := by
        nlinarith [hδpos.le]
      exact hmul.trans (hδB.trans hρ1)
    rw [(htst i).ord_real_ref]
    have hbd := hKb_room _ (T₀.ordinary_range (σ₀ (i + q₀))) j
    exact (hjets (b j) (T₀.point (σ₀ (i + q₀)) (Fin.castAdd k j) - b j) τ δ
      hδpos hδ_tau hbd.2 hbd.1 r u hexp_arg).2 hr
  obtain ⟨Dt, hDt⟩ : ∃ D : ℝ, D = Real.exp (1 / 2) * probeRate (X.plan R).working *
      ∑ l, |t l - b l| := ⟨_, rfl⟩
  have hDt0 : 0 ≤ Dt := by
    rw [hDt]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hρ0.le)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have forwardDerivative (i : ℕ) (z : ℂ) (haz : (tst i).workingAnchor ≤ z.re) :
      ‖deriv (tst i).ordinary.value z‖ ≤ Dt := by
    have hδpos : 0 < delta i := probeMemberRate_pos (X.plan R).working X₀ (i + q₀)
    have hδρ : delta i ≤ probeRate (X.plan R).working :=
      probeMemberRate_le (X.plan R).working X₀ (i + q₀)
    have hδlead : delta i * lead i ≤ 1 / 2 := by
      have hB := seedBackstep_pos (X.plan R).working
      nlinarith [hδS i, mul_nonneg hδpos.le hB.le]
    have hw : -(delta i) * (z.re - ((tst i).workingAnchor + lead i)) ≤ 1 / 2 := by
      nlinarith [mul_nonneg hδpos.le (sub_nonneg.2 haz)]
    have hfun : (tst i).ordinary.value = fun w : ℂ => fun l : Fin n =>
        (b l : ℂ) + ((t l - b l : ℝ) : ℂ) *
          Complex.exp (-(delta i : ℂ) * (w - (((tst i).workingAnchor + lead i : ℝ) : ℂ))) :=
      funext fun w => funext fun l => hformula i w l
    have hderiv : HasDerivAt (tst i).ordinary.value
        (fun l : Fin n => ((t l - b l : ℝ) : ℂ) *
          (Complex.exp (-(delta i : ℂ) * (z - (((tst i).workingAnchor + lead i : ℝ) : ℂ))) *
            (-(delta i : ℂ)))) z := by
      rw [hfun]
      refine hasDerivAt_pi.2 fun l => ?_
      have h1 : HasDerivAt
          (fun w : ℂ => -(delta i : ℂ) * (w - (((tst i).workingAnchor + lead i : ℝ) : ℂ)))
          (-(delta i : ℂ)) z :=
        (((hasDerivAt_id' z).sub_const (((tst i).workingAnchor + lead i : ℝ) : ℂ)).const_mul
          (-(delta i : ℂ))).congr_deriv (by ring)
      exact (((h1.cexp).const_mul ((t l - b l : ℝ) : ℂ)).const_add (b l : ℂ))
    have hre : (-(delta i : ℂ) * (z - (((tst i).workingAnchor + lead i : ℝ) : ℂ))).re =
        -(delta i) * (z.re - ((tst i).workingAnchor + lead i)) := by
      simp [Complex.mul_re] <;> ring
    have hD : ‖deriv (tst i).ordinary.value z‖ ≤ Dt := by
      rw [hderiv.deriv]
      refine (pi_norm_le_iff_of_nonneg hDt0).2 fun l => ?_
      simp only [norm_mul, norm_neg, Complex.norm_exp, hre, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hδpos]
      have hx : |t l - b l| ≤ ∑ l', |t l' - b l'| :=
        Finset.single_le_sum (f := fun l' => |t l' - b l'|) (fun l' _ => abs_nonneg _)
          (Finset.mem_univ l)
      have hexp : Real.exp (-(delta i) * (z.re - ((tst i).workingAnchor + lead i))) * delta i ≤
          Real.exp (1 / 2) * probeRate (X.plan R).working :=
        mul_le_mul (Real.exp_le_exp.2 hw) hδρ hδpos.le (Real.exp_pos _).le
      have hprod := mul_le_mul hx hexp (mul_nonneg (Real.exp_pos _).le hδpos.le)
        (Finset.sum_nonneg fun l' _ => abs_nonneg _)
      rw [hDt]
      exact hprod.trans (le_of_eq (by ring))
    exact hD
  have forwardStrip : OrdinaryForwardUnitStrip (fun i => (tst i).ordinary)
      (fun i => (tst i).workingAnchor) := by
    refine ⟨0, Dt, le_rfl, hDt0, ?_⟩
    intro i z front thin
    have after : (tst i).workingAnchor ≤ z.re := by simpa using front
    refine ⟨?_, forwardDerivative i z after⟩
    rw [(htst i).ord_domain]
    refine ⟨?_, thin⟩
    linarith [(htst i).workingAnchor_eq, (X.plan R).working.backstep_positive]
  have hstarts : ChartFamilyStarts E tst := by
    refine ⟨?_, forwardStrip⟩
    intro Nn
    obtain ⟨J, hJN, hUN⟩ := Packages.flag_path_estimates_proof hA' hB0.le X₀ Nn
    obtain ⟨VN, hVNw, hVNp, hVNf, hVNd⟩ := Sup.variations J
    obtain ⟨UN⟩ := hUN VN
    have hVNpath : ∀ q, VN.path q = V.path q := fun q => by rw [hVNp, hVp]
    have hVNanch : ∀ q, (V.path q).anchor = (VN.path q).anchor := fun q => by
      rw [hVNpath q]
    have hEarly : ∀ i : ℕ, ∃ S : ℝ, (V.path (i + q₀)).anchor ≤ S ∧
        ∃ H : PathEstimates (V.path (i + q₀))
          (fun _ _ => chartDetermination E (V.path (i + q₀)) (probeOrdinary T₀ σ₀ X₀ (i + q₀))
            (Sup.region (i + q₀)) (Sup.region_open (i + q₀)) (Sup.analytic (i + q₀)))
          Nn Sup.width S, True := by
      intro i
      obtain ⟨S, hS, ⟨Hp⟩⟩ :=
        probe_estimates hA' Sup (i + q₀) (hSf i) Nn (V.path (i + q₀)).anchor
      obtain ⟨H', -⟩ := probe_pathEstimates_transport (hQ := (congrFun hVp (i + q₀)).symm)
        (w' := Sup.width) (S' := S) (Sup.region_open (i + q₀)) (Sup.analytic (i + q₀))
        (H := Hp) (fun _ _ => rfl) rfl rfl
      exact ⟨S, hS, H', trivial⟩
    choose S hS HE _ using hEarly
    set M : ℝ := ∑ j ∈ Finset.range UN.first, (S j - (V.path (j + q₀)).anchor) with hM_def
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ => sub_nonneg.2 (hS j)
    have hMle : ∀ i, i < UN.first → S i - (V.path (i + q₀)).anchor ≤ M := fun i hi =>
      Finset.single_le_sum (f := fun j => S j - (V.path (j + q₀)).anchor)
        (fun j _ => sub_nonneg.2 (hS j)) (Finset.mem_range.2 hi)
    have hE0 : ∀ u : ℝ, 0 ≤ ∑ j ∈ Finset.range UN.first, (HE j).error.value u :=
      fun u => Finset.sum_nonneg fun j _ => (HE j).error.nonnegative u
    have hEx0 : ∀ (p : ℕ) (u : ℝ),
        0 ≤ ∑ j ∈ Finset.range UN.first, ((HE j).exceptional_error p).value u :=
      fun p u => Finset.sum_nonneg fun j _ => ((HE j).exceptional_error p).nonnegative u
    have hsumC : 0 ≤ ∑ j ∈ Finset.range UN.first, max (HE j).constant 0 :=
      Finset.sum_nonneg fun j _ => le_max_right _ _
    let err : VanishingModulus :=
      { value := fun u => UN.error.value u + ∑ j ∈ Finset.range UN.first, (HE j).error.value u
        nonnegative := fun u => add_nonneg (UN.error.nonnegative u) (hE0 u)
        tends_zero := by
          have h := UN.error.tends_zero.add
            (tendsto_finset_sum (Finset.range UN.first) fun j _ => (HE j).error.tends_zero)
          simpa using h }
    let exc : ℕ → VanishingModulus := fun p =>
      { value := fun u => (UN.exceptional_error p).value u +
          ∑ j ∈ Finset.range UN.first, ((HE j).exceptional_error p).value u
        nonnegative := fun u => add_nonneg ((UN.exceptional_error p).nonnegative u) (hEx0 p u)
        tends_zero := by
          have h := (UN.exceptional_error p).tends_zero.add
            (tendsto_finset_sum (Finset.range UN.first) fun j _ =>
              ((HE j).exceptional_error p).tends_zero)
          simpa using h }
    have hUni : ∀ q (h : UN.first ≤ q), ∃ H' : PathEstimates (V.path q)
        (fun _ _ => chartDetermination E (V.path q) (probeOrdinary T₀ σ₀ X₀ q) (Sup.region q)
          (Sup.region_open q) (Sup.analytic q)) Nn Sup.width
        ((V.path q).anchor - seedBackstep (X.plan R).working),
        H'.constant ≤ UN.constant ∧ H'.polylogPower ≤ UN.polylogPower ∧
        (∀ u, H'.error.value u ≤ UN.error.value u) ∧
        ∀ (p : ℕ) (u : ℝ), (H'.exceptional_error p).value u ≤
          (UN.exceptional_error p).value u := by
      intro q h
      obtain ⟨H', h1, h2, h3, h4⟩ := probe_pathEstimates_transport (hQ := hVNpath q)
        (w' := Sup.width) (S' := (V.path q).anchor - seedBackstep (X.plan R).working)
        (Sup.region_open q) (Sup.analytic q) (H := UN.estimate q h)
        (fun sign j => hVNd q sign j) hVNw.symm (by rw [hVNanch q])
      refine ⟨H', ?_, ?_, ?_, ?_⟩
      · rw [h1]; exact UN.bound q h
      · rw [h2]; exact UN.polylog_bound q h
      · intro u; rw [h3 u]; exact UN.error_bound q h u
      · intro p u; rw [h4 p u]; exact UN.exceptional_error_bound q h p u
    have hbgX : ∀ q, Sup.first ≤ q → ∀ j l : Fin m, ∃ c : ControlledBackground J,
        angularRange (V.path q) j Sup.width ((V.path q).anchor - seedBackstep (X.plan R).working)
          ⊆ c.domain ∧
        Set.EqOn c.value (fun z => E.background (probeOrdinary T₀ σ₀ X₀ q z) l)
          (angularRange (V.path q) j Sup.width
            ((V.path q).anchor - seedBackstep (X.plan R).working)) ∧
        (∀ u, c.reference u = ((V.path q).referenceBackground u l : ℂ)) ∧
        c.constant ≤ VN.constant := by
      intro q hq j l
      have hq' : VN.first ≤ q := by rw [hVNf]; exact hq
      refine ⟨VN.background q true j l, ?_, ?_, ?_, VN.background_bound q true j l⟩
      · have h := VN.background_domain q hq' true j l
        rw [hVNpath q, hVNw] at h
        exact h
      · have h := VN.current_background q hq' true j l
        rw [hVNd q true j, hVNpath q, hVNw] at h
        exact h
      · intro u
        have h := VN.real_background q true j l u
        rw [hVNpath q] at h
        exact h
    refine ⟨J, M, Sup.width,
      VN.constant + UN.constant + (∑ j ∈ Finset.range UN.first, max (HE j).constant 0) + Dt,
      UN.polylogPower + ∑ j ∈ Finset.range UN.first, (HE j).polylogPower, err, exc, μ, hJN,
      hM0, Sup.width_large, ?_⟩
    intro i S₀ hS₀
    rw [(htst i).workingAnchor_eq] at hS₀
    obtain ⟨Cx, hCxr, hdetC⟩ := hCxx i
    obtain ⟨hs', hsa', hPt⟩ := hpathx i
    have hBsub : (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working ≤ S₀ := by
      linarith [hM0, hB0]
    have hEst : ∃ H'' : PathEstimates (tst i).path
        (fun _ _ => chartDetermination E (tst i).path (tst i).ordinary.value Cx.region
          Cx.region_open Cx.analytic) Nn Sup.width S₀,
        H''.constant ≤ VN.constant + UN.constant +
            (∑ j ∈ Finset.range UN.first, max (HE j).constant 0) + Dt ∧
        H''.polylogPower ≤ UN.polylogPower + ∑ j ∈ Finset.range UN.first, (HE j).polylogPower ∧
        (∀ u, H''.error.value u ≤ err.value u) ∧
        ∀ (p : ℕ) (u : ℝ), (H''.exceptional_error p).value u ≤ (exc p).value u := by
      by_cases hi : i < UN.first
      · have hle : S i ≤ S₀ := by
          have := hMle i hi
          linarith
        obtain ⟨H'', h1, h2, h3, h4⟩ := probe_member_pathEstimates hPt (htst i).ord_value
          (Sup.region_open (i + q₀)) (Sup.analytic (i + q₀)) hCxr Cx.region_open Cx.analytic
          hle (HE i)
        have hc : (HE i).constant ≤ ∑ j ∈ Finset.range UN.first, max (HE j).constant 0 :=
          (le_max_left _ _).trans (Finset.single_le_sum (f := fun j => max (HE j).constant 0)
            (fun j _ => le_max_right _ _) (Finset.mem_range.2 hi))
        have hp : (HE i).polylogPower ≤ ∑ j ∈ Finset.range UN.first, (HE j).polylogPower :=
          Finset.single_le_sum (f := fun j => (HE j).polylogPower)
            (fun j _ => Nat.zero_le _) (Finset.mem_range.2 hi)
        have he : ∀ u, (HE i).error.value u ≤ ∑ j ∈ Finset.range UN.first, (HE j).error.value u :=
          fun u => Finset.single_le_sum (f := fun j => (HE j).error.value u)
            (fun j _ => (HE j).error.nonnegative u) (Finset.mem_range.2 hi)
        have hex : ∀ (p : ℕ) (u : ℝ), ((HE i).exceptional_error p).value u ≤
            ∑ j ∈ Finset.range UN.first, ((HE j).exceptional_error p).value u :=
          fun p u => Finset.single_le_sum (f := fun j => ((HE j).exceptional_error p).value u)
            (fun j _ => ((HE j).exceptional_error p).nonnegative u) (Finset.mem_range.2 hi)
        refine ⟨H'', ?_, ?_, ?_, ?_⟩
        · rw [h1]; linarith [VN.constant_positive, UN.constant_positive]
        · rw [h2]; omega
        · intro u
          rw [h3 u]
          show (HE i).error.value u ≤ UN.error.value u + ∑ j ∈ Finset.range UN.first,
            (HE j).error.value u
          linarith [he u, UN.error.nonnegative u]
        · intro p u
          rw [h4 p u]
          show ((HE i).exceptional_error p).value u ≤ (UN.exceptional_error p).value u +
            ∑ j ∈ Finset.range UN.first, ((HE j).exceptional_error p).value u
          linarith [hex p u, (UN.exceptional_error p).nonnegative u]
      · obtain ⟨Hb, hb1, hb2, hb3, hb4⟩ := hUni (i + q₀) (by omega)
        obtain ⟨H'', h1, h2, h3, h4⟩ := probe_member_pathEstimates hPt (htst i).ord_value
          (Sup.region_open (i + q₀)) (Sup.analytic (i + q₀)) hCxr Cx.region_open Cx.analytic
          hBsub Hb
        refine ⟨H'', ?_, ?_, ?_, ?_⟩
        · rw [h1]; linarith [VN.constant_positive]
        · rw [h2]; omega
        · intro u
          rw [h3 u]
          show Hb.error.value u ≤ UN.error.value u + ∑ j ∈ Finset.range UN.first,
            (HE j).error.value u
          linarith [hb3 u, hE0 u]
        · intro p u
          rw [h4 p u]
          show (Hb.exceptional_error p).value u ≤ (UN.exceptional_error p).value u +
            ∑ j ∈ Finset.range UN.first, ((HE j).exceptional_error p).value u
          linarith [hb4 p u, hEx0 p u]
    unfold ChartPathControlFrom
    refine ⟨Cx, hdetC, hEst, ?_, ?_, ?_⟩
    · intro j l
      obtain ⟨c, hcd, hce, hcr, hcc⟩ := hbgX (i + q₀) (hSf i) j l
      refine ⟨c, ?_, ?_, ?_, ?_⟩
      · rw [hPt]
        exact (probe_angularRange_withStart (V.path (i + q₀)) _ hs' hsa' j Sup.width _ S₀
          hBsub).trans hcd
      · rw [hPt, (htst i).ord_value]
        intro z hz
        exact hce (probe_angularRange_withStart (V.path (i + q₀)) _ hs' hsa' j Sup.width _ S₀
          hBsub hz)
      · intro u
        rw [hPt]
        exact hcr u
      · have hsumC' := hsumC
        linarith [UN.constant_positive]
    · obtain ⟨O, hOv, hOs, -, hOd, hOr⟩ := exists_probeInterpolant_test_at b
        (fun j => T₀.point (σ₀ (i + q₀)) (Fin.castAdd k j))
        (probeMemberRate_pos (X.plan R).working X₀ (i + q₀)) (probeCenter X₀ (i + q₀)) Nn S₀
      have hOref : O.real_reference = (tst i).ordinary.real_reference := by
        rw [hOr, (htst i).ord_real_ref]
      refine ⟨O, ?_, ?_, ?_, ?_, ?_⟩
      · rw [(htst i).ord_value]; exact hOv
      · exact hOs.symm.le
      · rw [hOs]; linarith
      · rw [hCxr, hOd]
        intro z hz
        exact Sup.region_strip (i + q₀) hz.2
      · intro j r hr _hrN u hu
        rw [hOd] at hu
        have hu1 : S₀ < u := by simpa using hu.1
        have hmemU : (u : ℂ) ∈ (tst i).ordinary.domain := by
          rw [(htst i).ord_domain, Set.mem_setOf_eq]
          constructor
          · simp only [Complex.ofReal_re]
            linarith [hM0, hB0]
          · simp
        rw [hOref]
        exact hjetN i j r u hmemU hr
    · intro _ z hz
      have haz : (tst i).workingAnchor ≤ z.re := by
        linarith [(htst i).workingAnchor_eq, hM0, hS₀, hz.1]
      have hD := forwardDerivative i z haz
      linarith [VN.constant_positive, UN.constant_positive, hsumC, hD]

  refine ⟨R, Tf, Ev, targets, delta, lead, hgrowth, ?_, hjoins, hlarger_sub_K, ht_small t ht,
    fun q => probeMemberRate_pos (X.plan R).working X₀ (q + q₀), ?_,
    fun q => probeMemberRate_le (X.plan R).working X₀ (q + q₀),
    fun q => Nat.cast_nonneg (q + q₀), hlead_top, ?_,
    fun q => ((htst q).path_anchor).trans ((htst q).workingAnchor_eq).symm,
    fun q j => hT₀_ord (σ q) j, ?_, ?_, hformula, ?_, hVO, hstarts, ?_⟩
  · -- SuppliedFreeFamily X Tf Ev
    refine ⟨fun q => (htst q).chart_bg_eval, fun q => (htst q).supplied_test,
      fun q => (htst q).follows_free, ?_, ?_, ⟨?_⟩, ?_, ?_, fun q => (htst q).rooms⟩
    · refine ControlledPacketTests.UniformForwardThresholds.clockFree fun H hH bk hbk => ?_
      have hHk : ∀ e ∈ H.comparisons, StandardKind e.1 := by
        intro e he
        obtain ⟨t', ht', heq⟩ := hH e he
        rw [heq]
        exact hThk t' ht'
      obtain ⟨q₃, hq₃⟩ := probe_tail_ready V hA' hJ1 H hHk
      refine ⟨q₃, fun i hi u hu e he => ?_⟩
      change (tst i).workingAnchor - bk ≤ u at hu
      change e.2 ≤ e.1.eval (tst i).path u
      rw [rateExpression_eval_eq_of_referenceLog (htst i).path_referenceLog (htst i).path_anchor]
      rw [(htst i).workingAnchor_eq] at hu
      exact hq₃ (i + q₀) (by omega) u (by
        change (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working < u
        linarith) e he
    · exact fun e he => Or.inl (standardKind_clockFree (hThk e he))
    · exact
        { start := 0
          start_bound := fun i => by
            have hstrong : (tst i).geometry.commonStart ≤ max (tst i).path.start 0 := by
              rw [(htst i).geom_commonStart, (htst i).path_start]
              exact le_max_left _ _
            exact le_trans hstrong (max_le_max (le_max_left _ _) le_rfl)
          path_bound := fun i => by
            change (tst i).path.start ≤ max ((tst i).workingAnchor - (X.plan R).working.backstep) 0
            rw [(htst i).path_start, (htst i).workingAnchor_eq]
            exact le_trans (by linarith) (le_max_left _ _)
          polylogPower := UC.polylogPower
          polylog_bound := fun i => (htst i).geom_polylog
          bufferPower := max UC.bufferPower 6
          buffer_bound := fun i => (htst i).geom_buffer
          sideWeight := max (X.plan R).working.minimumSideWeight (AimedContours.dominanceWeight F)
          side_weight_bound := fun i => le_of_eq (htst i).geom_sideWeight
          epsilon := probeCeiling (X.plan R).working
          epsilon_positive := probeCeiling_pos (X.plan R).working
          epsilon_fixed := fun i j => (htst i).geom_epsilon j }
    · refine tendsto_atTop.2 fun M => ?_
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (X₀.anchors_diverge.eventually_ge_atTop M)
      refine eventually_atTop.2 ⟨N₀, fun q hq => ?_⟩
      change M ≤ (tst q).workingAnchor
      rw [(htst q).workingAnchor_eq, V.same_anchor]
      exact hN₀ (q + q₀) (by omega)
    · intro i j u hu
      change (tst i).geometry.commonStart < u at hu
      rw [(htst i).geom_commonStart] at hu
      have H := U.estimate (i + q₀) (UC.first_after.trans (hfirst i))
      have h1 := (H.first_bounds j u (by linarith)).1
      change (tst i).path.referenceLog j u ≤ 2 * deriv ((tst i).path.referenceLog j) u
      rw [(htst i).path_referenceLog]
      unfold FreePath.rate at h1
      linarith
  · -- Tendsto delta atTop (𝓝 0)
    refine squeeze_zero (fun q => (probeMemberRate_pos (X.plan R).working X₀ (q + q₀)).le)
      (fun q => ?_) hinv_zero
    set x : ℝ := ((q + q₀ : ℕ) : ℝ) + 1
    have hx1 : 1 ≤ x := by dsimp [x]; have := Nat.cast_nonneg (α := ℝ) (q + q₀); linarith
    have hx_le_sq : x ≤ x ^ 2 := by nlinarith
    exact (probeMemberRate_le_sq (X.plan R).working X₀ (q + q₀)).trans
      (div_le_div_of_nonneg_left hρ0.le (by positivity) hx_le_sq)
  · -- Tendsto (fun q => delta q * lead q) atTop (𝓝 0)
    refine squeeze_zero
      (fun q => mul_nonneg (probeMemberRate_pos (X.plan R).working X₀ (q + q₀)).le
        (Nat.cast_nonneg (q + q₀)))
      (fun q => ?_) hinv_zero
    set x : ℝ := ((q + q₀ : ℕ) : ℝ) + 1
    have hx_pos : 0 < x := by dsimp [x]; positivity
    have hlead_le : lead q ≤ x := by dsimp [lead, x]; linarith
    calc delta q * lead q
        ≤ (probeRate (X.plan R).working / x ^ 2) * x :=
          mul_le_mul (probeMemberRate_le_sq (X.plan R).working X₀ (q + q₀)) hlead_le
            (Nat.cast_nonneg _) (by positivity)
      _ = probeRate (X.plan R).working / x := by
          rw [sq]
          field_simp [hx_pos.ne']
  · -- Target hit at workingAnchor + lead q
    intro q
    have hcenter : (tst q).workingAnchor + lead q = probeCenter X₀ (q + q₀) := by
      change (tst q).workingAnchor + ((q + q₀ : ℕ) : ℝ) = _
      rw [(htst q).workingAnchor_eq, V.same_anchor]
      rfl
    funext j
    change (tst q).input (((tst q).workingAnchor + lead q : ℝ) : ℂ) j = (T₀.point (σ q) j : ℂ)
    unfold PacketTest.input
    rw [hcenter, (htst q).ord_value, (htst q).path_freeLog, V.same_free]
    refine Fin.addCases ?_ ?_ j
    · intro j₀
      rw [Fin.append_left]
      unfold probeOrdinary
      rw [probeInterpolant_anchor]
    · intro l
      rw [Fin.append_right]
      let Q := σ₀ (q + q₀)
      have hhit : (X₀.path (q + q₀)).freeLog ((probeCenter X₀ (q + q₀) : ℝ) : ℂ) l =
          ((Real.log (T₀.flag.scale Q (F.freeNode l)) : ℝ) : ℂ) :=
        hX₀_hit (q + q₀) l
      have hlog_eq : ((Real.log (T₀.flag.scale Q (F.freeNode l)) : ℝ) : ℂ) =
          (T₀.logarithm Q (F.freeNode l)).value := by
        apply Complex.ext
        · rw [Complex.ofReal_re, T₀.flag_scale Q (F.freeNode l), Real.log_exp]
        · rw [Complex.ofReal_im, T₀.logarithm_real Q (F.freeNode l)]
      have hflag := (X.core.flag_identity true T₀.firstBand (T₀.lift Q)
        (fun i => (T₀.point Q i : ℂ)) (T₀.logarithm Q) (T₀.background Q)).1 l
      rw [hhit, hlog_eq]
      exact hflag
  · -- Lift identity
    intro q
    rw [(htst q).ev_lift]
    show flagBandLift (tst q).path X.core.firstBand = T₀.lift (σ q)
    rw [T₀.lift_real]
    unfold flagBandLift
    rw [if_pos X.core.firstBand_zero]
    rfl
  · -- OrdinaryConstraint is preserved by the scalar exponential return.
    intro q z e
    have hMt := hM e
    change ∑ i, (M e i : ℂ) * ((t i : ℂ) - (b i : ℂ)) = 0 at hMt
    change ∑ i, (M e i : ℂ) * ((tst q).ordinary.value z i - (b i : ℂ)) = 0
    calc
      ∑ i, (M e i : ℂ) * ((tst q).ordinary.value z i - (b i : ℂ)) =
          Complex.exp (-(delta q : ℂ) *
            (z - (((tst q).workingAnchor + lead q : ℝ) : ℂ))) *
            ∑ i, (M e i : ℂ) * ((t i : ℂ) - (b i : ℂ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [hformula q z i, Complex.ofReal_sub]
        ring
      _ = 0 := by rw [hMt]; simp
  · refine ⟨σ, hσ, ?_⟩
    intro q
    funext j
    change T₀.point (σ q) (Fin.natAdd n j) = W.point (σ q) (Fin.natAdd n j)
    exact hT₀_free (σ q) j


end Hilbert16.OneRateLayers.ChartDispersal
