import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.Pending.ComparableFlagFacts
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallPrefixBall
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagScalePerturb
/-!
# The extracted small-damping power bases move by a small relative amount on small balls

On complex balls of radius `ε (C₀ W)^{-(m+1)}` about a point whose scales from node `j` on are at most `W`, every
extracted power base of band `j` (the shift from node `j` on times the ordinary factor) moves by at most `ε κ` times the
total size of the power bases at the centre. The shift from node `j` on reads only the scales from node `j` on.
Source: `08-mixed.tex:105–127,529–538,646–651,664–670`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- An analytic function is Lipschitz on the closed ball of radius `2ρ` when the ball of radius `4ρ` lies in its domain. -/
private theorem shiftMot_lipschitz_closedBall
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (f : ComplexSpace n → Y) (U : Set (ComplexSpace n))
    {c : ComplexSpace n} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : Metric.ball c (4 * ρ) ⊆ U) (hf : AnalyticOnNhd ℂ f U) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ Metric.closedBall c (2 * ρ), ∀ w' ∈ Metric.closedBall c (2 * ρ),
        ‖f w - f w'‖ ≤ L * ‖w - w'‖ := by
  let s := Metric.closedBall c (2 * ρ)
  have hs : IsCompact s := isCompact_closedBall _ _
  have hsub : s ⊆ U := by
    intro w hw
    apply hball
    exact Metric.closedBall_subset_ball (by nlinarith [hρ]) hw
  have hloc : LocallyLipschitzOn s f := by
    intro w hw
    obtain ⟨K, t, ht, hK⟩ := (hf w (hsub hw)).contDiffAt.exists_lipschitzOnWith
    refine ⟨K, s ∩ t, ?_, hK.mono Set.inter_subset_right⟩
    exact inter_mem_nhdsWithin _ ht
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs hloc
  refine ⟨(K : ℝ) + 1, by positivity, ?_⟩
  intro w hw w' hw'
  have hdist := (lipschitzOnWith_iff_dist_le_mul.mp hK) w hw w' hw'
  have hnorm : ‖f w - f w'‖ ≤ (K : ℝ) * ‖w - w'‖ := by
    simpa only [dist_eq_norm] using hdist
  calc
    ‖f w - f w'‖ ≤ (K : ℝ) * ‖w - w'‖ := hnorm
    _ ≤ ((K : ℝ) + 1) * ‖w - w'‖ := by
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- An analytic function is bounded on a closed ball contained in its domain. -/
private theorem shiftMot_bound_closedBall
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (f : ComplexSpace n → Y) (U : Set (ComplexSpace n))
    {c : ComplexSpace n} {r : ℝ}
    (hsub : Metric.closedBall c r ⊆ U) (hf : AnalyticOnNhd ℂ f U) :
    ∃ M : ℝ, ∀ w ∈ Metric.closedBall c r, ‖f w‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn
    (fun w hw => (hf w (hsub hw)).continuousAt.continuousWithinAt)
  exact ⟨M, hM⟩

/-- The backgrounds are uniformly Lipschitz on the doubled closed chart ball. -/
private theorem shiftMot_background_lipschitz {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 0} {G : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g G) :
    ∃ LB : ℝ, 0 ≤ LB ∧ ∀ l : Fin m, ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
      ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ‖(fastExtension D).background w l - (fastExtension D).background w' l‖ ≤ LB * ‖w - w'‖ := by
  have hsub : Metric.ball (fun i => (b i : ℂ)) (4 * κ.radius) ⊆ (fastExtension D).domain := by
    intro w hw
    have h := κ.ball_inside hw
    simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff] at h
    exact h.1.1.1
  have hper : ∀ l : Fin m, ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
          ‖(fastExtension D).background w l - (fastExtension D).background w' l‖ ≤ L * ‖w - w'‖ := fun l =>
    shiftMot_lipschitz_closedBall (fun w => (fastExtension D).background w l) (fastExtension D).domain
      κ.radius_pos hsub ((fastExtension D).background_analytic l)
  choose Ls hLs0 hLs using hper
  refine ⟨∑ l, Ls l, Finset.sum_nonneg fun l _ => hLs0 l, ?_⟩
  intro l w hw w' hw'
  have hsingle : Ls l ≤ ∑ q, Ls q :=
    Finset.single_le_sum (f := Ls) (fun q _ => hLs0 q) (Finset.mem_univ l)
  calc
    ‖(fastExtension D).background w l - (fastExtension D).background w' l‖ ≤ Ls l * ‖w - w'‖ :=
      hLs l w hw w' hw'
    _ ≤ (∑ q, Ls q) * ‖w - w'‖ := mul_le_mul_of_nonneg_right hsingle (norm_nonneg _)

/-- The clock values are uniformly Lipschitz and bounded on the doubled closed chart ball. -/
private theorem shiftMot_clock_lipschitz {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 0} {G : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g G) :
    ∃ LR Kb : ℝ, 0 ≤ LR ∧ 0 ≤ Kb ∧
      (∀ c : Fin 2, ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
          ‖((fastChartData A).clock c).value w - ((fastChartData A).clock c).value w'‖ ≤
            LR * ‖w - w'‖) ∧
      (∀ c : Fin 2, ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
          ‖((fastChartData A).clock c).value w‖ ≤ Kb) := by
  have hsubY : ∀ c : Fin 2, (fastChartData A).ordinaryDomain ⊆ ((fastChartData A).clock c).domain := by
    intro c w hw
    simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff, Set.mem_iInter] at hw
    fin_cases c
    · exact hw.1.1.2
    · exact hw.1.2
  have hball : ∀ c : Fin 2, Metric.ball (fun i => (b i : ℂ)) (4 * κ.radius) ⊆
      ((fastChartData A).clock c).domain :=
    fun c w hw => hsubY c (κ.ball_inside hw)
  have hcl : ∀ c : Fin 2, Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) ⊆
      ((fastChartData A).clock c).domain :=
    fun c w hw => hball c (Metric.closedBall_subset_ball (by linarith [κ.radius_pos]) hw)
  have hper : ∀ c : Fin 2, ∃ L M : ℝ, 0 ≤ L ∧
      (∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
          ‖((fastChartData A).clock c).value w - ((fastChartData A).clock c).value w'‖ ≤
            L * ‖w - w'‖) ∧
      (∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
          ‖((fastChartData A).clock c).value w‖ ≤ M) := by
    intro c
    obtain ⟨L, hL0, hL⟩ := shiftMot_lipschitz_closedBall ((fastChartData A).clock c).value
      ((fastChartData A).clock c).domain κ.radius_pos (hball c) ((fastChartData A).clock c).analytic
    obtain ⟨M, hM⟩ := shiftMot_bound_closedBall ((fastChartData A).clock c).value
      ((fastChartData A).clock c).domain (hcl c) ((fastChartData A).clock c).analytic
    exact ⟨L, M, hL0, hL, hM⟩
  choose L Mb hL0 hL hM using hper
  refine ⟨∑ c, L c, ∑ c, |Mb c|, Finset.sum_nonneg fun c _ => hL0 c,
    Finset.sum_nonneg fun c _ => abs_nonneg _, ?_, ?_⟩
  · intro c w hw w' hw'
    have hsingle : L c ≤ ∑ c', L c' := Finset.single_le_sum (f := L) (fun c' _ => hL0 c') (Finset.mem_univ c)
    calc
      _ ≤ L c * ‖w - w'‖ := hL c w hw w' hw'
      _ ≤ (∑ c', L c') * ‖w - w'‖ := mul_le_mul_of_nonneg_right hsingle (norm_nonneg _)
  · intro c w hw
    have hsingle : |Mb c| ≤ ∑ c', |Mb c'| :=
      Finset.single_le_sum (f := fun c' => |Mb c'|) (fun c' _ => abs_nonneg _) (Finset.mem_univ c)
    exact (hM c w hw).trans ((le_abs_self _).trans hsingle)

/-- Perturbation of one exponential shift monomial: the exponent vector `e` vanishes below band `j`, the
scales from band `j` on move by at most `ζ`, and the ordinary phase moves by at most `Λ`. -/
private theorem shiftMot_exp_perturb (e : Space m) (j : ℕ) (Z Z₀ : Fin m → ℂ) (φ φ₀ : ℂ)
    (ζ Λ : ℝ) (hζ : 0 ≤ ζ)
    (hZ : ∀ l : Fin m, j ≤ l.val → ‖Z l - Z₀ l‖ ≤ ζ)
    (he : ∀ l : Fin m, l.val < j → e l = 0)
    (hφ : ‖φ - φ₀‖ ≤ Λ)
    (hsmall : (∑ l, |e l|) * ζ + Λ ≤ 1) :
    ‖Complex.exp (-((∑ l, (e l : ℂ) * Z l) + φ))‖ ≤
        3 * ‖Complex.exp (-((∑ l, (e l : ℂ) * Z₀ l) + φ₀))‖ ∧
      ‖Complex.exp (-((∑ l, (e l : ℂ) * Z l) + φ)) - Complex.exp (-((∑ l, (e l : ℂ) * Z₀ l) + φ₀))‖ ≤
        2 * ((∑ l, |e l|) * ζ + Λ) * ‖Complex.exp (-((∑ l, (e l : ℂ) * Z₀ l) + φ₀))‖ := by
  set H : ℂ := (∑ l, (e l : ℂ) * Z l) + φ with hH
  set H₀ : ℂ := (∑ l, (e l : ℂ) * Z₀ l) + φ₀ with hH₀
  have hterm : ∀ l : Fin m, ‖(e l : ℂ) * (Z l - Z₀ l)‖ ≤ |e l| * ζ := by
    intro l
    by_cases hl : j ≤ l.val
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hZ l hl) (abs_nonneg _)
    · have h0 : e l = 0 := he l (lt_of_not_ge hl)
      simp [h0, hζ]
  have hsum : ‖∑ l, (e l : ℂ) * (Z l - Z₀ l)‖ ≤ (∑ l, |e l|) * ζ := by
    calc
      ‖∑ l, (e l : ℂ) * (Z l - Z₀ l)‖ ≤ ∑ l, ‖(e l : ℂ) * (Z l - Z₀ l)‖ := norm_sum_le _ _
      _ ≤ ∑ l, |e l| * ζ := Finset.sum_le_sum fun l _ => hterm l
      _ = (∑ l, |e l|) * ζ := (Finset.sum_mul _ _ _).symm
  have hsplit : ∑ l, (e l : ℂ) * (Z l - Z₀ l) = (∑ l, (e l : ℂ) * Z l) - ∑ l, (e l : ℂ) * Z₀ l := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hΔeq : H - H₀ = ∑ l, (e l : ℂ) * (Z l - Z₀ l) + (φ - φ₀) := by
    rw [hsplit, hH, hH₀]
    ring
  have hΔ : ‖H - H₀‖ ≤ (∑ l, |e l|) * ζ + Λ := by
    rw [hΔeq]
    calc
      _ ≤ ‖∑ l, (e l : ℂ) * (Z l - Z₀ l)‖ + ‖φ - φ₀‖ := norm_add_le _ _
      _ ≤ (∑ l, |e l|) * ζ + Λ := add_le_add hsum hφ
  have hΔ1 : ‖-(H - H₀)‖ ≤ 1 := by
    rw [norm_neg]
    exact hΔ.trans hsmall
  have hfac : Complex.exp (-H) = Complex.exp (-H₀) * Complex.exp (-(H - H₀)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hE := Complex.norm_exp_sub_one_le hΔ1
  have hEn : ‖Complex.exp (-(H - H₀))‖ ≤ 3 := by
    have h1 : Complex.exp (-(H - H₀)) = 1 + (Complex.exp (-(H - H₀)) - 1) := by ring
    calc
      ‖Complex.exp (-(H - H₀))‖ = ‖1 + (Complex.exp (-(H - H₀)) - 1)‖ := by rw [← h1]
      _ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-(H - H₀)) - 1‖ := norm_add_le _ _
      _ ≤ 3 := by rw [norm_one]; linarith [hE, hΔ1]
  constructor
  · rw [hfac, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hEn (norm_nonneg _)
  · have hdiff : Complex.exp (-H) - Complex.exp (-H₀) =
        Complex.exp (-H₀) * (Complex.exp (-(H - H₀)) - 1) := by
      rw [hfac]
      ring
    rw [hdiff, norm_mul]
    have hnΔ : ‖-(H - H₀)‖ = ‖H - H₀‖ := norm_neg _
    calc
      ‖Complex.exp (-H₀)‖ * ‖Complex.exp (-(H - H₀)) - 1‖ ≤ ‖Complex.exp (-H₀)‖ * (2 * ‖H - H₀‖) :=
        mul_le_mul_of_nonneg_left (by linarith [hE, hnΔ]) (norm_nonneg _)
      _ ≤ ‖Complex.exp (-H₀)‖ * (2 * ((∑ l, |e l|) * ζ + Λ)) :=
        mul_le_mul_of_nonneg_left (by linarith [hΔ]) (norm_nonneg _)
      _ = 2 * ((∑ l, |e l|) * ζ + Λ) * ‖Complex.exp (-H₀)‖ := by ring

/-- A product of a scalar and the difference of two ordinary products. -/
private theorem shiftMot_ordinary_bound (R R₀ a a₀ : ℂ) (δR Θ' Kb : ℝ)
    (hR : ‖R - R₀‖ ≤ δR) (hR₀ : ‖R₀‖ ≤ Kb) (ha : ‖a‖ ≤ 3 * ‖a₀‖) (hd : ‖a - a₀‖ ≤ Θ' * ‖a₀‖)
    (hδR : 0 ≤ δR) :
    ‖R * a - R₀ * a₀‖ ≤ (3 * δR + Kb * Θ') * ‖a₀‖ := by
  have hKb : 0 ≤ Kb := (norm_nonneg R₀).trans hR₀
  have h1 : R * a - R₀ * a₀ = (R - R₀) * a + R₀ * (a - a₀) := by ring
  rw [h1]
  calc
    ‖(R - R₀) * a + R₀ * (a - a₀)‖ ≤ ‖(R - R₀) * a‖ + ‖R₀ * (a - a₀)‖ := norm_add_le _ _
    _ = ‖R - R₀‖ * ‖a‖ + ‖R₀‖ * ‖a - a₀‖ := by rw [norm_mul, norm_mul]
    _ ≤ δR * (3 * ‖a₀‖) + Kb * (Θ' * ‖a₀‖) :=
      add_le_add (mul_le_mul hR ha (norm_nonneg _) hδR) (mul_le_mul hR₀ hd (norm_nonneg _) hKb)
    _ = (3 * δR + Kb * Θ') * ‖a₀‖ := by ring

/-- Scaling a relative bound by a fixed constant. -/
private theorem shiftMot_scaled_bound (c a a₀ : ℂ) (Θ' : ℝ) (h : ‖a - a₀‖ ≤ Θ' * ‖a₀‖) :
    ‖c * a - c * a₀‖ ≤ Θ' * ‖c * a₀‖ := by
  rw [← mul_sub, norm_mul, norm_mul]
  calc
    ‖c‖ * ‖a - a₀‖ ≤ ‖c‖ * (Θ' * ‖a₀‖) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = Θ' * (‖c‖ * ‖a₀‖) := by ring


/-- The exponent vector of the shift from node `j` on: the entries below `j` are dropped. -/
private def shiftMot_tr (j : ℕ) (e : Space m) : Space m :=
  fun l => if j ≤ l.val then e l else 0

private theorem shiftMot_tr_zero (j : ℕ) (e : Space m) (l : Fin m) (hl : l.val < j) :
    shiftMot_tr j e l = 0 := by
  unfold shiftMot_tr
  simp [not_le.2 hl]

private theorem shiftMot_tr_abs_le (j : ℕ) (e : Space m) :
    ∑ l : Fin m, |shiftMot_tr j e l| ≤ ∑ l : Fin m, |e l| := by
  refine Finset.sum_le_sum fun l _ => ?_
  unfold shiftMot_tr
  split_ifs <;> simp

/-- The shift from node `j` on is the exponential of the truncated exponent vector. -/
private theorem shiftMot_exp_form (j : ℕ) (e : Space m) (y : ComplexSpace (n + k)) (X : ℂ) :
    flagShiftFrom (fastExtension D) j e y * Complex.exp X =
      Complex.exp (-((∑ l : Fin m, (shiftMot_tr j e l : ℂ) * flagScales (fastExtension D) y l) + -X)) := by
  have hsum : (∑ l : Fin m, if j ≤ l.val then (e l : ℂ) * flagScales (fastExtension D) y l else 0) =
      ∑ l : Fin m, (shiftMot_tr j e l : ℂ) * flagScales (fastExtension D) y l :=
    Finset.sum_congr rfl fun l _ => by
      unfold shiftMot_tr
      split_ifs <;> simp
  unfold flagShiftFrom
  rw [hsum, ← Complex.exp_add]
  congr 1
  ring

/-- The scaled form of `shiftMot_exp_form`. -/
private theorem shiftMot_exp_form_scaled (j : ℕ) (e : Space m) (y : ComplexSpace (n + k)) (c X : ℂ) :
    flagShiftFrom (fastExtension D) j e y * (c * Complex.exp X) =
      c * Complex.exp (-((∑ l : Fin m, (shiftMot_tr j e l : ℂ) * flagScales (fastExtension D) y l) + -X)) := by
  rw [mul_left_comm, shiftMot_exp_form]

/-- The base of a fast-damping slot, read at band `j`: its shift from node `j` on times its ordinary factor. -/
private theorem shiftMot_slot {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E) (ν : ℝ)
    (hν : 0 ≤ ν) (j : ℕ) (σ : FastSlotIndex g) (y : ComplexSpace (n + k)) :
    (smallBasePres g Y ν hν).shifted j (fastSlotEquiv g σ) y =
      flagShiftFrom E j (smallSlotExponent g ν σ.1) y *
        smallSlotFactor g Y ν σ.1 (complexOrdinaryPart y) := by
  simp only [FlagPresentation.shifted, smallBasePres, Equiv.symm_apply_apply]

/-- The phase of the charge slot moves by a bounded amount: its three ordinary terms are Lipschitz. -/
private theorem shiftMot_charge_phase (P ν' κσ B B₀ R R₀ Q Q₀ : ℂ) (LB LR Dx : ℝ)
    (hB : ‖B - B₀‖ ≤ LB * Dx) (hR : ‖R - R₀‖ ≤ LR * Dx) (hQ : ‖Q - Q₀‖ ≤ LR * Dx) :
    ‖-(P * B - ν' * R + κσ * Q) - -(P * B₀ - ν' * R₀ + κσ * Q₀)‖ ≤
      (‖P‖ * LB + ‖ν'‖ * LR + ‖κσ‖ * LR) * Dx := by
  have e : -(P * B - ν' * R + κσ * Q) - -(P * B₀ - ν' * R₀ + κσ * Q₀) =
      -(P * (B - B₀)) + ν' * (R - R₀) + -(κσ * (Q - Q₀)) := by ring
  rw [e]
  have h1 : ‖-(P * (B - B₀))‖ ≤ ‖P‖ * (LB * Dx) := by
    rw [norm_neg, norm_mul]; exact mul_le_mul_of_nonneg_left hB (norm_nonneg _)
  have h2 : ‖ν' * (R - R₀)‖ ≤ ‖ν'‖ * (LR * Dx) := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left hR (norm_nonneg _)
  have h3 : ‖-(κσ * (Q - Q₀))‖ ≤ ‖κσ‖ * (LR * Dx) := by
    rw [norm_neg, norm_mul]; exact mul_le_mul_of_nonneg_left hQ (norm_nonneg _)
  have key : ‖P‖ * (LB * Dx) + ‖ν'‖ * (LR * Dx) + ‖κσ‖ * (LR * Dx) =
      (‖P‖ * LB + ‖ν'‖ * LR + ‖κσ‖ * LR) * Dx := by ring
  have t1 := norm_add_le (-(P * (B - B₀)) + ν' * (R - R₀)) (-(κσ * (Q - Q₀)))
  have t2 := norm_add_le (-(P * (B - B₀))) (ν' * (R - R₀))
  linarith

set_option maxHeartbeats 4000000 in
/-- On complex balls of radius `ε (C₀ W)^{-(m+1)}` about a point of the inner chart ball whose scales from node `j` on
are at most `W`, every extracted small-damping power base of band `j` moves by at most `ε κ₆` times the total size of
the power bases at the centre.

Proof sketch. As in the proof of `fastLateArgument_relative_motion` (`Weighted/Pending/FastLateArgumentMotion.lean:299`,
with its private helpers copied here as private lemmas under new names), with `FlagPresentation.argument t` replaced by
`FlagPresentation.shifted j t = flagShiftFrom E j (exponent t) x * factor t (complexOrdinaryPart x)`, the restriction to
late slots dropped, and the small-damping data: `smallBasePres g Y ν hν`, geometry `A 0`, `MixedSmallConstants g G`
(fields `radius`, `radius_pos`, `ball_inside`), exponents and factors `smallSlotExponent`/`smallSlotFactor`
(`Weighted/SmallSlotDefs.lean:41,51`; equal to the fast ones with `ω = smallOmega S` except at `charge`, whose factor is
the exponential `exp (P B_lead - ν' R_d + σ ω R_o)`). `flagShiftFrom E j e x = exp (-∑_{l ≥ j} e_l Z_l(x))` reads only
the scales from node `j` on, which move by `≤ ε` on the ball (`flagScaleVector_perturb`,
`OneRateLayers/Pending/FlagScalePerturb.lean:79`), and the ordinary part moves by `≤ ‖x - x₀‖`. Cases on the slot:
(a) exponential factors (a nonzero constant times an exponential of Lipschitz ordinary data): relative motion
`‖exp (-Δ) - 1‖ ≤ e (∑ |e_l| + L) ε`; (b) `thetaOrdinary c` is `(Y.clock c).value w` times the power base of
`leadInverse c`, and `shiftOrdinary` is `(Y.clock o).value w` times the power base of `shift` (same exponent, hence the
same shift from node `j` on); both companions are terms of the sum on the right; `shiftNode l` has the constant
`clockRow l` in front. Source: `08-mixed.tex:105–127,646–651,664–670`. -/
theorem smallBin_shifted_relative_motion {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G) (ν : ℝ)
    (hν : 0 ≤ ν) :
    ∃ C₀ κ₆ : ℝ, 1 ≤ C₀ ∧ 0 ≤ κ₆ ∧
      ∀ (j : ℕ) (W ε : ℝ), 1 ≤ W → 0 < ε → ε ≤ 1 →
      ∀ x₀ x : ComplexSpace (n + k),
        complexOrdinaryPart x₀ ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius →
        (∀ l : Fin m, j ≤ l.val → ‖flagScales (fastExtension D) x₀ l‖ ≤ W) →
        ‖x - x₀‖ < ε / (C₀ * W) ^ (m + 1) →
        ∀ t, ‖(smallBasePres g (fastChartData A) ν hν).shifted j t x -
            (smallBasePres g (fastChartData A) ν hν).shifted j t x₀‖ ≤
          ε * κ₆ * ∑ t', ‖(smallBasePres g (fastChartData A) ν hν).shifted j t' x₀‖ := by
  classical
  obtain ⟨LB, hLB0, hLB⟩ := shiftMot_background_lipschitz (A := A) κ
  obtain ⟨LR, Kb, hLR0, hKb0, hLRc, hKbc⟩ := shiftMot_clock_lipschitz (A := A) κ
  have hr : 0 < κ.radius := κ.radius_pos
  set Sc : ℝ := ∑ i : Fin m, ∑ q : Fin m, |F.coefficient i q| with hScdef
  have hSc0 : 0 ≤ Sc := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun q _ => abs_nonneg _
  set Ex : ℝ := ∑ s : FastSlotIndex g, ∑ l : Fin m, |smallSlotExponent g ν s.1 l| with hExdef
  have hEx0 : 0 ≤ Ex := Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  have hExle : ∀ s : FastSlotIndex g, ∑ l : Fin m, |smallSlotExponent g ν s.1 l| ≤ Ex :=
    fun s => Finset.single_le_sum
      (f := fun s' : FastSlotIndex g => ∑ l : Fin m, |smallSlotExponent g ν s'.1 l|)
      (fun s' _ => Finset.sum_nonneg fun l _ => abs_nonneg _) (Finset.mem_univ s)
  set LL : ℝ := (‖(smallLeadPower S ν : ℂ)‖ + 2) * LB +
    (‖(fastChargeWeight ν : ℂ)‖ + ‖((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ))‖ +
      2 * |(smallOmega S : ℝ)|) * LR with hLLdef
  have hLL0 : 0 ≤ LL := by
    rw [hLLdef]
    exact add_nonneg (mul_nonneg (by positivity) hLB0) (mul_nonneg (by positivity) hLR0)
  set M : ℝ := Ex * (LB + 1) + LL with hMdef
  have hM0 : 0 ≤ M := by
    rw [hMdef]
    have := mul_nonneg hEx0 (by linarith : (0:ℝ) ≤ LB + 1)
    linarith
  set C₀ : ℝ := 1 + 2 / κ.radius + 4 * (1 + Sc) + (LB + 1) + M with hC₀def
  have h2r : 0 ≤ 2 / κ.radius := div_nonneg (by norm_num) hr.le
  have hC₀1 : 1 ≤ C₀ := by rw [hC₀def]; linarith
  have hC₀pos : 0 < C₀ := by linarith
  have hC₀r : 2 / κ.radius ≤ C₀ := by rw [hC₀def]; linarith
  have hC₀r' : 2 ≤ C₀ * κ.radius := (div_le_iff₀ hr).1 hC₀r
  have hC₀4 : 4 * (1 + Sc) ≤ C₀ := by rw [hC₀def]; linarith
  have hC₀LB : LB + 1 ≤ C₀ := by rw [hC₀def]; linarith
  have hC₀M : M ≤ C₀ := by rw [hC₀def]; linarith
  set κ₆ : ℝ := 2 * M + 3 * LR + 2 * Kb * M with hκ₆def
  have hκ₆0 : 0 ≤ κ₆ := by
    rw [hκ₆def]
    have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hKb0) hM0
    linarith
  have hκ₆M : 2 * M ≤ κ₆ := by
    rw [hκ₆def]
    have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hKb0) hM0
    linarith
  refine ⟨C₀, κ₆, hC₀1, hκ₆0, ?_⟩
  intro j W ε hW hε hεle x₀ x hx₀ hxscales hclose t
  obtain ⟨Dx, hDx⟩ : ∃ Dx : ℝ, Dx = ‖x - x₀‖ := ⟨_, rfl⟩
  rw [← hDx] at hclose
  have hDx0 : 0 ≤ Dx := by rw [hDx]; exact norm_nonneg _
  have hW0 : 0 ≤ W := by linarith
  have hCW1 : 1 ≤ C₀ * W := one_le_mul_of_one_le_of_one_le hC₀1 hW
  have hCWC : C₀ ≤ C₀ * W := le_mul_of_one_le_right hC₀pos.le hW
  have hQm : 1 ≤ (C₀ * W) ^ m := one_le_pow₀ hCW1
  have h1 : Dx * (C₀ * W) ^ (m + 1) < ε := by
    rw [lt_div_iff₀ (pow_pos (mul_pos hC₀pos (by linarith)) _)] at hclose
    exact hclose
  have hDC : Dx * C₀ ≤ ε := by
    have h2 : C₀ ≤ (C₀ * W) ^ (m + 1) := by
      rw [pow_succ]
      calc
        C₀ ≤ C₀ * W := hCWC
        _ = 1 * (C₀ * W) := (one_mul _).symm
        _ ≤ (C₀ * W) ^ m * (C₀ * W) := mul_le_mul_of_nonneg_right hQm (by linarith)
    exact (mul_le_mul_of_nonneg_left h2 hDx0).trans h1.le
  have hD1 : Dx ≤ ε / C₀ := (le_div_iff₀ hC₀pos).2 hDC
  have hDxε : Dx ≤ ε := hD1.trans (div_le_self hε.le hC₀1)
  have hζbase : Dx * (4 * (1 + Sc) * W) ^ m ≤ ε / C₀ := by
    have hp1 : (4 * (1 + Sc) * W) ^ m ≤ (C₀ * W) ^ m :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) hW0) (mul_le_mul_of_nonneg_right hC₀4 hW0) m
    have hp2 : Dx * (C₀ * W) ^ m * C₀ ≤ ε := by
      have h3 : Dx * (C₀ * W) ^ m * C₀ ≤ Dx * (C₀ * W) ^ m * (C₀ * W) :=
        mul_le_mul_of_nonneg_left hCWC (mul_nonneg hDx0 (pow_nonneg (by linarith) m))
      have h4 : Dx * (C₀ * W) ^ m * (C₀ * W) = Dx * (C₀ * W) ^ (m + 1) := by
        rw [pow_succ]; ring
      linarith
    calc
      Dx * (4 * (1 + Sc) * W) ^ m ≤ Dx * (C₀ * W) ^ m := mul_le_mul_of_nonneg_left hp1 hDx0
      _ ≤ ε / C₀ := by rw [le_div_iff₀ hC₀pos]; exact hp2
  have hw₀ball : complexOrdinaryPart x₀ ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hx₀)
  have hordnorm : ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ Dx := by
    rw [hDx]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro q
    simpa [complexOrdinaryPart] using norm_le_pi_norm (x - x₀) (Fin.castAdd k q)
  have hxball : complexOrdinaryPart x ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) := by
    rw [Metric.mem_closedBall, dist_comm]
    have e1 : dist (fun i => (b i : ℂ)) (complexOrdinaryPart x₀) < κ.radius := by
      rw [dist_comm]; exact Metric.mem_ball.mp hx₀
    have e2 : dist (complexOrdinaryPart x₀) (complexOrdinaryPart x) ≤ Dx := by
      rw [dist_comm, dist_eq_norm]; exact hordnorm
    have e3 := dist_triangle (fun i => (b i : ℂ)) (complexOrdinaryPart x₀) (complexOrdinaryPart x)
    have hDr : Dx ≤ κ.radius / 2 := by
      linarith [mul_le_mul_of_nonneg_right (hDC.trans hεle) hr.le, mul_nonneg hDx0 (sub_nonneg.2 hC₀r')]
    linarith
  have hBd : ∀ l : Fin m, ‖(fastExtension D).background (complexOrdinaryPart x) l -
      (fastExtension D).background (complexOrdinaryPart x₀) l‖ ≤ LB * Dx := fun l =>
    (hLB l _ hxball _ hw₀ball).trans (mul_le_mul_of_nonneg_left hordnorm hLB0)
  have hRd : ∀ c : Fin 2, ‖((fastChartData A).clock c).value (complexOrdinaryPart x) -
      ((fastChartData A).clock c).value (complexOrdinaryPart x₀)‖ ≤ LR * Dx := fun c =>
    (hLRc c _ hxball _ hw₀ball).trans (mul_le_mul_of_nonneg_left hordnorm hLR0)
  have hRb : ∀ c : Fin 2, ‖((fastChartData A).clock c).value (complexOrdinaryPart x₀)‖ ≤ Kb :=
    fun c => hKbc c _ hw₀ball
  have hpert : ∀ l : Fin m, j ≤ l.val →
      ‖flagScales (fastExtension D) x l - flagScales (fastExtension D) x₀ l‖ ≤
        (LB + 1) * Dx * (4 * (1 + Sc) * W) ^ m := by
    intro l hl
    by_cases hjm : j < m
    · have hXd : ∀ l' : Fin k, (⟨j, hjm⟩ : Fin m) ≤ F.freeNode l' →
          ‖complexFreePart x l' - complexFreePart x₀ l'‖ ≤ (LB + 1) * Dx := by
        intro l' _
        have hc : ‖complexFreePart x l' - complexFreePart x₀ l'‖ ≤ Dx := by
          rw [hDx]
          simpa [complexFreePart] using norm_le_pi_norm (x - x₀) (Fin.natAdd n l')
        linarith [mul_nonneg hLB0 hDx0]
      have hsmall' : (LB + 1) * Dx * (4 * (1 + Sc) * W) ^ m ≤ 1 := by
        have g1 : (LB + 1) * Dx * (4 * (1 + Sc) * W) ^ m ≤ (LB + 1) * (ε / C₀) := by
          calc
            (LB + 1) * Dx * (4 * (1 + Sc) * W) ^ m = (LB + 1) * (Dx * (4 * (1 + Sc) * W) ^ m) := by ring
            _ ≤ (LB + 1) * (ε / C₀) := mul_le_mul_of_nonneg_left hζbase (by linarith)
        have g2 : (LB + 1) * (ε / C₀) ≤ 1 := by
          rw [← mul_div_assoc, div_le_one hC₀pos]
          exact (mul_le_of_le_one_right (by linarith) hεle).trans hC₀LB
        linarith
      have hp := flagScaleVector_perturb F ⟨j, hjm⟩
        (B := (fastExtension D).background (complexOrdinaryPart x₀))
        (B' := (fastExtension D).background (complexOrdinaryPart x))
        (X := complexFreePart x₀) (X' := complexFreePart x) (W := W) (δ := (LB + 1) * Dx)
        hW (mul_nonneg (by linarith) hDx0)
        (fun l' hl' => hxscales l' (Fin.le_def.1 hl'))
        (fun l' => (hBd l').trans (mul_le_mul_of_nonneg_right (by linarith) hDx0))
        hXd hsmall' l (Fin.le_def.2 hl)
      exact hp
    · exact absurd (lt_of_le_of_lt hl l.isLt) hjm
  have hζ0 : 0 ≤ (LB + 1) * Dx * (4 * (1 + Sc) * W) ^ m :=
    mul_nonneg (mul_nonneg (by linarith) hDx0) (pow_nonneg (mul_nonneg (by linarith) hW0) m)
  have hkey : ∀ p q : ℝ, p ≤ Ex → q ≤ LL * Dx →
      p * ((LB + 1) * Dx * (4 * (1 + Sc) * W) ^ m) + q ≤ M * ε / C₀ := by
    intro p q hp hq
    have hζle : (LB + 1) * Dx * (4 * (1 + Sc) * W) ^ m ≤ (LB + 1) * (ε / C₀) := by
      calc
        (LB + 1) * Dx * (4 * (1 + Sc) * W) ^ m = (LB + 1) * (Dx * (4 * (1 + Sc) * W) ^ m) := by ring
        _ ≤ (LB + 1) * (ε / C₀) := mul_le_mul_of_nonneg_left hζbase (by linarith)
    have h1' : p * ((LB + 1) * Dx * (4 * (1 + Sc) * W) ^ m) ≤ Ex * ((LB + 1) * (ε / C₀)) :=
      mul_le_mul hp hζle hζ0 hEx0
    have h2' : q ≤ LL * (ε / C₀) := hq.trans (mul_le_mul_of_nonneg_left hD1 hLL0)
    have h3 : M * ε / C₀ = Ex * ((LB + 1) * (ε / C₀)) + LL * (ε / C₀) := by
      rw [hMdef]; ring
    linarith
  have hΘ1 : M * ε / C₀ ≤ 1 := by
    rw [div_le_one hC₀pos]
    exact (mul_le_of_le_one_right hM0 hεle).trans hC₀M
  have hfin2 : 2 * (M * ε / C₀) ≤ ε * κ₆ := by
    calc
      2 * (M * ε / C₀) ≤ 2 * (M * ε) := by
        have := div_le_self (mul_nonneg hM0 hε.le) hC₀1
        linarith
      _ = ε * (2 * M) := by ring
      _ ≤ ε * κ₆ := mul_le_mul_of_nonneg_left hκ₆M hε.le
  have hpos : 0 ≤ ε * κ₆ := mul_nonneg hε.le hκ₆0
  have hexp : ∀ (e : Space m) (φ φ₀ : ℂ), (∀ l : Fin m, l.val < j → e l = 0) → ∑ l, |e l| ≤ Ex →
      ‖φ - φ₀‖ ≤ LL * Dx →
      ‖Complex.exp (-((∑ l, (e l : ℂ) * flagScales (fastExtension D) x l) + φ))‖ ≤
          3 * ‖Complex.exp (-((∑ l, (e l : ℂ) * flagScales (fastExtension D) x₀ l) + φ₀))‖ ∧
      ‖Complex.exp (-((∑ l, (e l : ℂ) * flagScales (fastExtension D) x l) + φ)) -
          Complex.exp (-((∑ l, (e l : ℂ) * flagScales (fastExtension D) x₀ l) + φ₀))‖ ≤
        2 * (M * ε / C₀) *
          ‖Complex.exp (-((∑ l, (e l : ℂ) * flagScales (fastExtension D) x₀ l) + φ₀))‖ := by
    intro e φ φ₀ he hA hφ
    have hk := hkey (∑ l, |e l|) ‖φ - φ₀‖ hA hφ
    obtain ⟨h1', h2'⟩ := shiftMot_exp_perturb e j (flagScales (fastExtension D) x)
      (flagScales (fastExtension D) x₀) φ φ₀ ((LB + 1) * Dx * (4 * (1 + Sc) * W) ^ m) ‖φ - φ₀‖
      hζ0 hpert he le_rfl (hk.trans hΘ1)
    exact ⟨h1', h2'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num))
      (norm_nonneg _))⟩
  have hsum_ge : ∀ r : Fin (smallBasePres g (fastChartData A) ν hν).count,
      ‖(smallBasePres g (fastChartData A) ν hν).shifted j r x₀‖ ≤
        ∑ t', ‖(smallBasePres g (fastChartData A) ν hν).shifted j t' x₀‖ := fun r =>
    Finset.single_le_sum (f := fun t' => ‖(smallBasePres g (fastChartData A) ν hν).shifted j t' x₀‖)
      (fun t' _ => norm_nonneg _) (Finset.mem_univ r)
  obtain ⟨σ, rfl⟩ := (fastSlotEquiv g).surjective t
  obtain ⟨s, hs⟩ := σ
  have hzero : ∀ l : Fin m, l.val < j → shiftMot_tr j (smallSlotExponent g ν s) l = 0 :=
    fun l hl => shiftMot_tr_zero j _ l hl
  have hsumE : ∑ l : Fin m, |shiftMot_tr j (smallSlotExponent g ν s) l| ≤ Ex :=
    (shiftMot_tr_abs_le j _).trans (hExle ⟨s, hs⟩)
  have hpB : 0 ≤ LB * Dx := mul_nonneg hLB0 hDx0
  have hpω : 0 ≤ |(smallOmega S : ℝ)| * LR * Dx := mul_nonneg (mul_nonneg (abs_nonneg _) hLR0) hDx0
  have hpc : 0 ≤ |fastChargeWeight ν| * LR * Dx := mul_nonneg (mul_nonneg (abs_nonneg _) hLR0) hDx0
  have hLLD : LL * Dx = ((‖(smallLeadPower S ν : ℂ)‖ + 2) * LB +
      (‖(fastChargeWeight ν : ℂ)‖ + ‖((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ))‖ +
        2 * |(smallOmega S : ℝ)|) * LR) * Dx := by
    rw [hLLdef]
  have n1 : 0 ≤ LB * Dx := mul_nonneg hLB0 hDx0
  have n2 : 0 ≤ |(smallOmega S : ℝ)| * LR * Dx := mul_nonneg (mul_nonneg (abs_nonneg _) hLR0) hDx0
  have n3 : 0 ≤ ‖(smallLeadPower S ν : ℂ)‖ * LB * Dx :=
    mul_nonneg (mul_nonneg (norm_nonneg _) hLB0) hDx0
  have n4 : 0 ≤ ‖(fastChargeWeight ν : ℂ)‖ * LR * Dx := mul_nonneg (mul_nonneg (norm_nonneg _) hLR0) hDx0
  have n5 : 0 ≤ ‖((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ))‖ * LR * Dx :=
    mul_nonneg (mul_nonneg (norm_nonneg _) hLR0) hDx0
  have hcoef : 3 * (LR * Dx) + Kb * (2 * (M * ε / C₀)) ≤ ε * κ₆ := by
    have a1 : LR * Dx ≤ LR * ε := mul_le_mul_of_nonneg_left hDxε hLR0
    have a2 : M * ε / C₀ ≤ M * ε := div_le_self (mul_nonneg hM0 hε.le) hC₀1
    have a3 : Kb * (2 * (M * ε / C₀)) ≤ Kb * (2 * (M * ε)) :=
      mul_le_mul_of_nonneg_left (by linarith) hKb0
    have a4 : ε * κ₆ = 2 * M * ε + 3 * LR * ε + 2 * Kb * M * ε := by rw [hκ₆def]; ring
    have a5 : 0 ≤ M * ε := mul_nonneg hM0 hε.le
    linarith
  cases s with
  | charge =>
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsum_ge (fastSlotEquiv g ⟨FastSlot.charge, hs⟩)) hpos)
    rw [shiftMot_slot g (fastChartData A) ν hν j ⟨FastSlot.charge, hs⟩ x,
      shiftMot_slot g (fastChartData A) ν hν j ⟨FastSlot.charge, hs⟩ x₀]
    simp only [smallSlotFactor, shiftMot_exp_form]
    have hLLc : ‖(smallLeadPower S ν : ℂ)‖ * LB + ‖(fastChargeWeight ν : ℂ)‖ * LR +
        ‖((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ))‖ * LR ≤ LL := by
      rw [hLLdef]
      have h1 : 0 ≤ 2 * LB := by linarith
      have h2 : 0 ≤ 2 * |(smallOmega S : ℝ)| * LR := mul_nonneg (by positivity) hLR0
      have hid : ((‖(smallLeadPower S ν : ℂ)‖ + 2) * LB +
          (‖(fastChargeWeight ν : ℂ)‖ + ‖((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ))‖ +
            2 * |(smallOmega S : ℝ)|) * LR) -
          (‖(smallLeadPower S ν : ℂ)‖ * LB + ‖(fastChargeWeight ν : ℂ)‖ * LR +
            ‖((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ))‖ * LR) =
          2 * LB + 2 * |(smallOmega S : ℝ)| * LR := by ring
      linarith
    have hφ := (shiftMot_charge_phase (smallLeadPower S ν : ℂ) (fastChargeWeight ν : ℂ)
      ((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)) _ _ _ _ _ _ LB LR Dx
      (hBd (g.leadingNode 0)) (hRd 0) (hRd (otherMixedClock 0))).trans
      (mul_le_mul_of_nonneg_right hLLc hDx0)
    exact le_trans (hexp _ _ _ hzero hsumE hφ).2 (mul_le_mul_of_nonneg_right hfin2 (norm_nonneg _))
  | shift =>
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsum_ge (fastSlotEquiv g ⟨FastSlot.shift, hs⟩)) hpos)
    rw [shiftMot_slot g (fastChartData A) ν hν j ⟨FastSlot.shift, hs⟩ x,
      shiftMot_slot g (fastChartData A) ν hν j ⟨FastSlot.shift, hs⟩ x₀]
    simp only [smallSlotFactor, fastSlotFactor, shiftMot_exp_form]
    have hφ : ‖-(-((smallOmega S : ℝ) : ℂ) * ((fastChartData A).clock (otherMixedClock 0)).value
          (complexOrdinaryPart x)) -
        -(-((smallOmega S : ℝ) : ℂ) * ((fastChartData A).clock (otherMixedClock 0)).value
          (complexOrdinaryPart x₀))‖ ≤ LL * Dx := by
      have e1 : -(-((smallOmega S : ℝ) : ℂ) * ((fastChartData A).clock (otherMixedClock 0)).value
            (complexOrdinaryPart x)) -
          -(-((smallOmega S : ℝ) : ℂ) * ((fastChartData A).clock (otherMixedClock 0)).value
            (complexOrdinaryPart x₀)) =
          ((smallOmega S : ℝ) : ℂ) * (((fastChartData A).clock (otherMixedClock 0)).value
            (complexOrdinaryPart x) - ((fastChartData A).clock (otherMixedClock 0)).value
            (complexOrdinaryPart x₀)) := by ring
      rw [e1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := mul_le_mul_of_nonneg_left (hRd (otherMixedClock 0)) (abs_nonneg (smallOmega S : ℝ))
      linarith
    exact le_trans (hexp _ _ _ hzero hsumE hφ).2 (mul_le_mul_of_nonneg_right hfin2 (norm_nonneg _))
  | shiftNode l =>
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsum_ge (fastSlotEquiv g ⟨FastSlot.shiftNode l, hs⟩)) hpos)
    rw [shiftMot_slot g (fastChartData A) ν hν j ⟨FastSlot.shiftNode l, hs⟩ x,
      shiftMot_slot g (fastChartData A) ν hν j ⟨FastSlot.shiftNode l, hs⟩ x₀]
    simp only [smallSlotFactor, fastSlotFactor, shiftMot_exp_form_scaled]
    have hφ : ‖-((fastExtension D).background (complexOrdinaryPart x) l -
          ((smallOmega S : ℝ) : ℂ) * ((fastChartData A).clock (otherMixedClock 0)).value
            (complexOrdinaryPart x)) -
        -((fastExtension D).background (complexOrdinaryPart x₀) l -
          ((smallOmega S : ℝ) : ℂ) * ((fastChartData A).clock (otherMixedClock 0)).value
            (complexOrdinaryPart x₀))‖ ≤ LL * Dx := by
      have e1 : -((fastExtension D).background (complexOrdinaryPart x) l -
            ((smallOmega S : ℝ) : ℂ) * ((fastChartData A).clock (otherMixedClock 0)).value
              (complexOrdinaryPart x)) -
          -((fastExtension D).background (complexOrdinaryPart x₀) l -
            ((smallOmega S : ℝ) : ℂ) * ((fastChartData A).clock (otherMixedClock 0)).value
              (complexOrdinaryPart x₀)) =
          -((fastExtension D).background (complexOrdinaryPart x) l -
            (fastExtension D).background (complexOrdinaryPart x₀) l) +
          ((smallOmega S : ℝ) : ℂ) * (((fastChartData A).clock (otherMixedClock 0)).value
            (complexOrdinaryPart x) - ((fastChartData A).clock (otherMixedClock 0)).value
            (complexOrdinaryPart x₀)) := by ring
      rw [e1]
      calc
        _ ≤ ‖-((fastExtension D).background (complexOrdinaryPart x) l -
              (fastExtension D).background (complexOrdinaryPart x₀) l)‖ +
            ‖((smallOmega S : ℝ) : ℂ) * (((fastChartData A).clock (otherMixedClock 0)).value
              (complexOrdinaryPart x) - ((fastChartData A).clock (otherMixedClock 0)).value
              (complexOrdinaryPart x₀))‖ := norm_add_le _ _
        _ = ‖(fastExtension D).background (complexOrdinaryPart x) l -
              (fastExtension D).background (complexOrdinaryPart x₀) l‖ +
            |(smallOmega S : ℝ)| * ‖((fastChartData A).clock (otherMixedClock 0)).value
              (complexOrdinaryPart x) - ((fastChartData A).clock (otherMixedClock 0)).value
              (complexOrdinaryPart x₀)‖ := by
          rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ LB * Dx + |(smallOmega S : ℝ)| * (LR * Dx) :=
          add_le_add (hBd l) (mul_le_mul_of_nonneg_left (hRd _) (abs_nonneg _))
        _ ≤ LL * Dx := by linarith
    exact le_trans (shiftMot_scaled_bound _ _ _ _ (hexp _ _ _ hzero hsumE hφ).2)
      (mul_le_mul_of_nonneg_right hfin2 (norm_nonneg _))
  | shiftOrdinary =>
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsum_ge (fastSlotEquiv g ⟨FastSlot.shift, trivial⟩)) hpos)
    rw [shiftMot_slot g (fastChartData A) ν hν j ⟨FastSlot.shiftOrdinary, hs⟩ x,
      shiftMot_slot g (fastChartData A) ν hν j ⟨FastSlot.shiftOrdinary, hs⟩ x₀,
      shiftMot_slot g (fastChartData A) ν hν j ⟨FastSlot.shift, trivial⟩ x₀]
    simp only [smallSlotFactor, fastSlotFactor, shiftMot_exp_form_scaled, shiftMot_exp_form]
    have hφ : ‖-(-((smallOmega S : ℝ) : ℂ) * ((fastChartData A).clock (otherMixedClock 0)).value
          (complexOrdinaryPart x)) -
        -(-((smallOmega S : ℝ) : ℂ) * ((fastChartData A).clock (otherMixedClock 0)).value
          (complexOrdinaryPart x₀))‖ ≤ LL * Dx := by
      have e1 : -(-((smallOmega S : ℝ) : ℂ) * ((fastChartData A).clock (otherMixedClock 0)).value
            (complexOrdinaryPart x)) -
          -(-((smallOmega S : ℝ) : ℂ) * ((fastChartData A).clock (otherMixedClock 0)).value
            (complexOrdinaryPart x₀)) =
          ((smallOmega S : ℝ) : ℂ) * (((fastChartData A).clock (otherMixedClock 0)).value
            (complexOrdinaryPart x) - ((fastChartData A).clock (otherMixedClock 0)).value
            (complexOrdinaryPart x₀)) := by ring
      rw [e1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := mul_le_mul_of_nonneg_left (hRd (otherMixedClock 0)) (abs_nonneg (smallOmega S : ℝ))
      linarith
    obtain ⟨h1, h2⟩ := hexp _ _ _ hzero hsumE hφ
    exact le_trans (shiftMot_ordinary_bound _ _ _ _ (LR * Dx) (2 * (M * ε / C₀)) Kb
      (hRd (otherMixedClock 0)) (hRb (otherMixedClock 0)) h1 h2 (mul_nonneg hLR0 hDx0))
      (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))
  | inverse =>
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsum_ge (fastSlotEquiv g ⟨FastSlot.inverse, hs⟩)) hpos)
    rw [shiftMot_slot g (fastChartData A) ν hν j ⟨FastSlot.inverse, hs⟩ x,
      shiftMot_slot g (fastChartData A) ν hν j ⟨FastSlot.inverse, hs⟩ x₀]
    simp only [smallSlotFactor, fastSlotFactor, shiftMot_exp_form]
    have hφ : ‖-(-(fastExtension D).background (complexOrdinaryPart x) g.ratioNode) -
        -(-(fastExtension D).background (complexOrdinaryPart x₀) g.ratioNode)‖ ≤ LL * Dx := by
      have e1 : -(-(fastExtension D).background (complexOrdinaryPart x) g.ratioNode) -
          -(-(fastExtension D).background (complexOrdinaryPart x₀) g.ratioNode) =
          (fastExtension D).background (complexOrdinaryPart x) g.ratioNode -
            (fastExtension D).background (complexOrdinaryPart x₀) g.ratioNode := by ring
      rw [e1]
      linarith [hBd g.ratioNode]
    exact le_trans (hexp _ _ _ hzero hsumE hφ).2 (mul_le_mul_of_nonneg_right hfin2 (norm_nonneg _))
  | thetaNode c' l =>
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsum_ge (fastSlotEquiv g ⟨FastSlot.thetaNode c' l, hs⟩)) hpos)
    rw [shiftMot_slot g (fastChartData A) ν hν j ⟨FastSlot.thetaNode c' l, hs⟩ x,
      shiftMot_slot g (fastChartData A) ν hν j ⟨FastSlot.thetaNode c' l, hs⟩ x₀]
    simp only [smallSlotFactor, fastSlotFactor, shiftMot_exp_form]
    have hφ : ‖-((fastExtension D).background (complexOrdinaryPart x) l -
          (fastExtension D).background (complexOrdinaryPart x) (g.leadingNode c')) -
        -((fastExtension D).background (complexOrdinaryPart x₀) l -
          (fastExtension D).background (complexOrdinaryPart x₀) (g.leadingNode c'))‖ ≤ LL * Dx := by
      have e1 : -((fastExtension D).background (complexOrdinaryPart x) l -
            (fastExtension D).background (complexOrdinaryPart x) (g.leadingNode c')) -
          -((fastExtension D).background (complexOrdinaryPart x₀) l -
            (fastExtension D).background (complexOrdinaryPart x₀) (g.leadingNode c')) =
          -((fastExtension D).background (complexOrdinaryPart x) l -
            (fastExtension D).background (complexOrdinaryPart x₀) l) +
          ((fastExtension D).background (complexOrdinaryPart x) (g.leadingNode c') -
            (fastExtension D).background (complexOrdinaryPart x₀) (g.leadingNode c')) := by ring
      rw [e1]
      calc
        _ ≤ ‖-((fastExtension D).background (complexOrdinaryPart x) l -
              (fastExtension D).background (complexOrdinaryPart x₀) l)‖ +
            ‖(fastExtension D).background (complexOrdinaryPart x) (g.leadingNode c') -
              (fastExtension D).background (complexOrdinaryPart x₀) (g.leadingNode c')‖ :=
          norm_add_le _ _
        _ = ‖(fastExtension D).background (complexOrdinaryPart x) l -
              (fastExtension D).background (complexOrdinaryPart x₀) l‖ +
            ‖(fastExtension D).background (complexOrdinaryPart x) (g.leadingNode c') -
              (fastExtension D).background (complexOrdinaryPart x₀) (g.leadingNode c')‖ := by
          rw [norm_neg]
        _ ≤ LB * Dx + LB * Dx := add_le_add (hBd l) (hBd _)
        _ ≤ LL * Dx := by linarith
    exact le_trans (hexp _ _ _ hzero hsumE hφ).2 (mul_le_mul_of_nonneg_right hfin2 (norm_nonneg _))
  | thetaOrdinary c' =>
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsum_ge (fastSlotEquiv g ⟨FastSlot.leadInverse c', trivial⟩)) hpos)
    rw [shiftMot_slot g (fastChartData A) ν hν j ⟨FastSlot.thetaOrdinary c', hs⟩ x,
      shiftMot_slot g (fastChartData A) ν hν j ⟨FastSlot.thetaOrdinary c', hs⟩ x₀,
      shiftMot_slot g (fastChartData A) ν hν j ⟨FastSlot.leadInverse c', trivial⟩ x₀]
    simp only [smallSlotFactor, fastSlotFactor, shiftMot_exp_form, shiftMot_exp_form_scaled]
    have hφ : ‖-(-(fastExtension D).background (complexOrdinaryPart x) (g.leadingNode c')) -
        -(-(fastExtension D).background (complexOrdinaryPart x₀) (g.leadingNode c'))‖ ≤ LL * Dx := by
      have e1 : -(-(fastExtension D).background (complexOrdinaryPart x) (g.leadingNode c')) -
          -(-(fastExtension D).background (complexOrdinaryPart x₀) (g.leadingNode c')) =
          (fastExtension D).background (complexOrdinaryPart x) (g.leadingNode c') -
            (fastExtension D).background (complexOrdinaryPart x₀) (g.leadingNode c') := by ring
      rw [e1]
      linarith [hBd (g.leadingNode c')]
    obtain ⟨h1, h2⟩ := hexp _ _ _ hzero hsumE hφ
    exact le_trans (shiftMot_ordinary_bound _ _ _ _ (LR * Dx) (2 * (M * ε / C₀)) Kb
      (hRd c') (hRb c') h1 h2 (mul_nonneg hLR0 hDx0))
      (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))
  | leadInverse c' =>
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsum_ge (fastSlotEquiv g ⟨FastSlot.leadInverse c', hs⟩)) hpos)
    rw [shiftMot_slot g (fastChartData A) ν hν j ⟨FastSlot.leadInverse c', hs⟩ x,
      shiftMot_slot g (fastChartData A) ν hν j ⟨FastSlot.leadInverse c', hs⟩ x₀]
    simp only [smallSlotFactor, fastSlotFactor, shiftMot_exp_form]
    have hφ : ‖-(-(fastExtension D).background (complexOrdinaryPart x) (g.leadingNode c')) -
        -(-(fastExtension D).background (complexOrdinaryPart x₀) (g.leadingNode c'))‖ ≤ LL * Dx := by
      have e1 : -(-(fastExtension D).background (complexOrdinaryPart x) (g.leadingNode c')) -
          -(-(fastExtension D).background (complexOrdinaryPart x₀) (g.leadingNode c')) =
          (fastExtension D).background (complexOrdinaryPart x) (g.leadingNode c') -
            (fastExtension D).background (complexOrdinaryPart x₀) (g.leadingNode c') := by ring
      rw [e1]
      linarith [hBd (g.leadingNode c')]
    exact le_trans (hexp _ _ _ hzero hsumE hφ).2 (mul_le_mul_of_nonneg_right hfin2 (norm_nonneg _))


end Hilbert16.MixedLayers
