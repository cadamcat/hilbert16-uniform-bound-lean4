import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallPrefixBall
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomOpen
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
/-!
# Elementary facts for the small-damping stage comparison

Perturbation of the retained inverse ratio `h = a b / (u c)` under relative perturbations of its factors, transfer of
the transverse and sector margins of `h`, admissibility of non-real ratios, the ratio unit on the doubled chart ball,
the coefficient-room margin and the clock corrections.
Source: `08-mixed.tex:105–126,529–553,728–733`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- A quotient `X / Y` moves by at most `|X - X₀| / |Y| + |X₀| |Y - Y₀| / (|Y| |Y₀|)`. -/
theorem smallStage_div_sub_div_le {X X₀ Y Y₀ : ℂ} (hY : Y ≠ 0) (hY₀ : Y₀ ≠ 0) :
    ‖X / Y - X₀ / Y₀‖ ≤ ‖X - X₀‖ / ‖Y‖ + ‖X₀‖ * ‖Y - Y₀‖ / (‖Y‖ * ‖Y₀‖) := by
  have h : X / Y - X₀ / Y₀ = (X - X₀) / Y - X₀ * (Y - Y₀) / (Y * Y₀) := by
    field_simp
    ring
  rw [h]
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  rw [norm_div, norm_div, norm_mul, norm_mul]

/-- The retained inverse ratio `a b / (u c)` under perturbations of relative size `η ≤ 1/16` of `a` and `u` and absolute
size `η` of the correction factors `b`, `c` (of modulus at least `1/2`) moves by at most `16 η` times its size. -/
theorem smallStage_quotient_perturb {a a' u u' b b' c c' : ℂ} {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1 / 16)
    (ha : ‖a' - a‖ ≤ η * ‖a‖) (hu : ‖u' - u‖ ≤ η * ‖u‖) (hb : ‖b' - b‖ ≤ η) (hc : ‖c' - c‖ ≤ η)
    (hb1 : 1 / 2 ≤ ‖b‖) (hc1 : 1 / 2 ≤ ‖c‖) (hu0 : u ≠ 0) :
    ‖a' * b' / (u' * c') - a * b / (u * c)‖ ≤ 16 * η * ‖a * b / (u * c)‖ := by
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hcn : 0 < ‖c‖ := by linarith
  have hbn : 0 < ‖b‖ := by linarith
  have hc0 : c ≠ 0 := norm_pos_iff.mp hcn
  have hY₀ : u * c ≠ 0 := mul_ne_zero hu0 hc0
  have hY₀n : ‖u * c‖ = ‖u‖ * ‖c‖ := norm_mul _ _
  -- the numerator and denominator moves
  have hX : ‖a' * b' - a * b‖ ≤ η * ‖a‖ * (‖b‖ + η + 1) := by
    have e : a' * b' - a * b = (a' - a) * b' + a * (b' - b) := by ring
    have hb' : ‖b'‖ ≤ ‖b‖ + η := by
      have := norm_le_norm_add_norm_sub' b' b
      linarith [norm_sub_rev b' b]
    rw [e]
    calc ‖(a' - a) * b' + a * (b' - b)‖ ≤ ‖a' - a‖ * ‖b'‖ + ‖a‖ * ‖b' - b‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ η * ‖a‖ * (‖b‖ + η) + ‖a‖ * η := by
          gcongr
      _ = η * ‖a‖ * (‖b‖ + η + 1) := by ring
  have hYd : ‖u' * c' - u * c‖ ≤ η * ‖u‖ * (‖c‖ + η + 1) := by
    have e : u' * c' - u * c = (u' - u) * c' + u * (c' - c) := by ring
    have hc' : ‖c'‖ ≤ ‖c‖ + η := by
      have := norm_le_norm_add_norm_sub' c' c
      linarith [norm_sub_rev c' c]
    rw [e]
    calc ‖(u' - u) * c' + u * (c' - c)‖ ≤ ‖u' - u‖ * ‖c'‖ + ‖u‖ * ‖c' - c‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ η * ‖u‖ * (‖c‖ + η) + ‖u‖ * η := by
          gcongr
      _ = η * ‖u‖ * (‖c‖ + η + 1) := by ring
  -- the perturbed denominator is at least half the original one
  have hYlow : ‖u‖ * ‖c‖ / 2 ≤ ‖u' * c'‖ := by
    have h1 := norm_sub_norm_le (u * c) (u * c - u' * c')
    have h2 : u * c - (u * c - u' * c') = u' * c' := by ring
    rw [h2, norm_sub_rev] at h1
    rw [hY₀n] at h1
    have h3 : η * ‖u‖ * (‖c‖ + η + 1) ≤ ‖u‖ * ‖c‖ / 2 := by
      have : η * (‖c‖ + η + 1) ≤ ‖c‖ / 2 := by nlinarith
      nlinarith
    linarith
  have hYpos : 0 < ‖u' * c'‖ := lt_of_lt_of_le (by positivity) hYlow
  have hY : u' * c' ≠ 0 := norm_pos_iff.mp hYpos
  have hmain := smallStage_div_sub_div_le (X := a' * b') (X₀ := a * b) hY hY₀
  rw [hY₀n, norm_mul a b] at hmain
  have hgoal : ‖a * b / (u * c)‖ = ‖a‖ * ‖b‖ / (‖u‖ * ‖c‖) := by
    rw [norm_div, norm_mul, norm_mul]
  rw [hgoal]
  have hA : 0 ≤ ‖a‖ := norm_nonneg _
  -- first term
  have t1 : ‖a' * b' - a * b‖ / ‖u' * c'‖ ≤ 2 * η * ‖a‖ * (‖b‖ + η + 1) / (‖u‖ * ‖c‖) := by
    rw [div_le_div_iff₀ hYpos (by positivity)]
    have := mul_le_mul hX hYlow (by positivity) (by positivity)
    nlinarith [mul_nonneg (mul_nonneg hη hA) (by positivity : (0 : ℝ) ≤ ‖b‖ + η + 1)]
  -- second term
  have t2 : ‖a‖ * ‖b‖ * ‖u' * c' - u * c‖ / (‖u' * c'‖ * (‖u‖ * ‖c‖)) ≤
      2 * η * ‖a‖ * ‖b‖ * (‖c‖ + η + 1) / (‖u‖ * ‖c‖ * ‖c‖) := by
    have hden : 0 < ‖u' * c'‖ * (‖u‖ * ‖c‖) := by positivity
    rw [div_le_div_iff₀ hden (by positivity)]
    have hnum : ‖a‖ * ‖b‖ * ‖u' * c' - u * c‖ ≤ ‖a‖ * ‖b‖ * (η * ‖u‖ * (‖c‖ + η + 1)) :=
      mul_le_mul_of_nonneg_left hYd (by positivity)
    have hlow2 : ‖u‖ * ‖c‖ / 2 * (‖u‖ * ‖c‖) ≤ ‖u' * c'‖ * (‖u‖ * ‖c‖) :=
      mul_le_mul_of_nonneg_right hYlow (by positivity)
    have key : ‖a‖ * ‖b‖ * ‖u' * c' - u * c‖ * (‖u‖ * ‖c‖ * ‖c‖) ≤
        ‖a‖ * ‖b‖ * (η * ‖u‖ * (‖c‖ + η + 1)) * (‖u‖ * ‖c‖ * ‖c‖) :=
      mul_le_mul_of_nonneg_right hnum (by positivity)
    have key2 : 2 * η * ‖a‖ * ‖b‖ * (‖c‖ + η + 1) * (‖u‖ * ‖c‖ / 2 * (‖u‖ * ‖c‖)) ≤
        2 * η * ‖a‖ * ‖b‖ * (‖c‖ + η + 1) * (‖u' * c'‖ * (‖u‖ * ‖c‖)) :=
      mul_le_mul_of_nonneg_left hlow2 (by positivity)
    have heq : ‖a‖ * ‖b‖ * (η * ‖u‖ * (‖c‖ + η + 1)) * (‖u‖ * ‖c‖ * ‖c‖) =
        2 * η * ‖a‖ * ‖b‖ * (‖c‖ + η + 1) * (‖u‖ * ‖c‖ / 2 * (‖u‖ * ‖c‖)) := by ring
    linarith
  refine hmain.trans ((add_le_add t1 t2).trans ?_)
  -- arithmetic: `2 (|b| + η + 1) + 2 |b| (|c| + η + 1) / |c| ≤ 16 |b|`
  have hb2 : 1 ≤ 2 * ‖b‖ := by linarith
  have hfrac : (‖c‖ + η + 1) / ‖c‖ ≤ 4 := by
    rw [div_le_iff₀ hcn]
    linarith
  have hsplit : 2 * η * ‖a‖ * ‖b‖ * (‖c‖ + η + 1) / (‖u‖ * ‖c‖ * ‖c‖) =
      2 * η * ‖a‖ * ‖b‖ / (‖u‖ * ‖c‖) * ((‖c‖ + η + 1) / ‖c‖) := by
    field_simp
  rw [hsplit]
  have hP : 0 ≤ 2 * η * ‖a‖ * ‖b‖ / (‖u‖ * ‖c‖) := by positivity
  have hQ : 2 * η * ‖a‖ * ‖b‖ / (‖u‖ * ‖c‖) * ((‖c‖ + η + 1) / ‖c‖) ≤
      2 * η * ‖a‖ * ‖b‖ / (‖u‖ * ‖c‖) * 4 := mul_le_mul_of_nonneg_left hfrac hP
  have hR : 2 * η * ‖a‖ * (‖b‖ + η + 1) / (‖u‖ * ‖c‖) ≤ 2 * η * ‖a‖ * (4 * ‖b‖) / (‖u‖ * ‖c‖) := by
    gcongr
    linarith
  have hfin : 2 * η * ‖a‖ * (4 * ‖b‖) / (‖u‖ * ‖c‖) + 2 * η * ‖a‖ * ‖b‖ / (‖u‖ * ‖c‖) * 4 =
      16 * η * (‖a‖ * ‖b‖ / (‖u‖ * ‖c‖)) := by ring
  linarith

/-- Transfer of the margins of the inverse ratio: within `‖h₀‖/8` of a point `h₀` with imaginary part above
`3‖h₀‖/4` and real part at least `-‖h₀‖/4`, the inverse ratio keeps imaginary part above half its size, real part
above minus half its size, and size within `[7/8, 9/8]` of `‖h₀‖`. -/
theorem smallStage_transfer {h₀ h : ℂ} (htr : 3 * ‖h₀‖ / 4 < |h₀.im|) (hre : -‖h₀‖ / 4 ≤ h₀.re)
    (hh : ‖h - h₀‖ ≤ ‖h₀‖ / 8) :
    ‖h‖ / 2 < |h.im| ∧ -‖h‖ / 2 < h.re ∧ 7 / 8 * ‖h₀‖ ≤ ‖h‖ ∧ ‖h‖ ≤ 9 / 8 * ‖h₀‖ ∧ h ≠ 0 := by
  have him0 : |h₀.im| ≤ ‖h₀‖ := Complex.abs_im_le_norm h₀
  have hpos : 0 < ‖h₀‖ := by linarith
  have hnorm1 : ‖h‖ ≤ ‖h₀‖ + ‖h - h₀‖ := by
    have := norm_le_norm_add_norm_sub' h h₀
    linarith [norm_sub_rev h h₀]
  have hnorm2 : ‖h₀‖ ≤ ‖h‖ + ‖h - h₀‖ := by
    have := norm_le_norm_add_norm_sub' h₀ h
    linarith [norm_sub_rev h h₀]
  have him : |h.im - h₀.im| ≤ ‖h - h₀‖ := by
    rw [← Complex.sub_im]
    exact Complex.abs_im_le_norm _
  have hrel : |h.re - h₀.re| ≤ ‖h - h₀‖ := by
    rw [← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  have himlow : |h₀.im| - ‖h - h₀‖ ≤ |h.im| := by
    have := abs_sub_abs_le_abs_sub h₀.im h.im
    rw [abs_sub_comm] at this
    linarith
  have hrelow := (abs_le.mp hrel).1
  have hlow : 7 / 8 * ‖h₀‖ ≤ ‖h‖ := by linarith
  refine ⟨by linarith, by linarith, hlow, by linarith, ?_⟩
  intro h0
  rw [h0, norm_zero] at hlow
  linarith

/-- A non-real ratio is admissible for the small pole lattices. -/
theorem smallStage_admissible_of_im (S : MixedSpec) (ν : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    (smallPoleLattices S ν).Admissible z := by
  refine ⟨|z.im|, abs_pos.mpr hz, ?_⟩
  intro i q
  have hmul : (1 : ℝ) ≤ (smallPoleLattices S ν).multiple i := by
    simp [smallPoleLattices]
  have him : ((((smallPoleLattices S ν).multiple i : ℝ) : ℂ) * z -
      (((smallPoleLattices S ν).offset i + (smallPoleLattices S ν).period i * q : ℝ) : ℂ)).im =
      (smallPoleLattices S ν).multiple i * z.im := by
    simp [Complex.mul_im]
  calc |z.im| ≤ (smallPoleLattices S ν).multiple i * |z.im| :=
        le_mul_of_one_le_left (abs_nonneg _) hmul
    _ = |(smallPoleLattices S ν).multiple i * z.im| := by
        rw [abs_mul, abs_of_pos (show (0 : ℝ) < (smallPoleLattices S ν).multiple i by linarith)]
    _ ≤ _ := by
        rw [← him]
        exact Complex.abs_im_le_norm _

/-- The ordinary part of a difference is at most the difference. -/
theorem smallStage_ordinary_norm_sub_le (x x₀ : ComplexSpace (n + k)) :
    ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ ‖x - x₀‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  change ‖x (Fin.castAdd k j) - x₀ (Fin.castAdd k j)‖ ≤ ‖x - x₀‖
  exact norm_le_pi_norm (x - x₀) (Fin.castAdd k j)

/-- The ratio unit on the doubled closed chart ball: its modulus lies in `[(L₀/L₁) e^{-3B}, (L₀/L₁) e^{3B}]`, and it is
at least `4096` times the charge-cutoff fraction. Source: `08-mixed.tex:525–553`. -/
theorem smallStage_ratioUnit_ball {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G)
    (w : ComplexSpace n) (hw : w ∈ Metric.closedBall (fun j => (b j : ℂ)) (2 * κ.radius)) :
    (g.leadingCoeff 0 / g.leadingCoeff 1) * Real.exp (-3 * κ.backgroundBound) ≤
        ‖g.ratioUnit (fastExtension D) w‖ ∧
      ‖g.ratioUnit (fastExtension D) w‖ ≤
        (g.leadingCoeff 0 / g.leadingCoeff 1) * Real.exp (3 * κ.backgroundBound) ∧
      4096 * κ.cutoff ≤ ‖g.ratioUnit (fastExtension D) w‖ := by
  have h0 : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have h1 : 0 < g.leadingCoeff 1 := g.leading_pos 1
  have hB0 := κ.ball_background w hw (g.leadingNode 0)
  have hB1 := κ.ball_background w hw (g.leadingNode 1)
  have hBk := κ.ball_background w hw g.ratioNode
  have hnorm : ‖(fastExtension D).background w (g.leadingNode 0) -
      (fastExtension D).background w (g.leadingNode 1) -
      (fastExtension D).background w g.ratioNode‖ ≤ 3 * κ.backgroundBound := by
    have e1 := norm_sub_le ((fastExtension D).background w (g.leadingNode 0) -
      (fastExtension D).background w (g.leadingNode 1)) ((fastExtension D).background w g.ratioNode)
    have e2 := norm_sub_le ((fastExtension D).background w (g.leadingNode 0))
      ((fastExtension D).background w (g.leadingNode 1))
    linarith
  have hre := abs_le.mp ((Complex.abs_re_le_norm _).trans hnorm)
  have hlow : (g.leadingCoeff 0 / g.leadingCoeff 1) * Real.exp (-3 * κ.backgroundBound) ≤
      ‖g.ratioUnit (fastExtension D) w‖ := by
    dsimp [MixedUnbalancedGeometry.ratioUnit, otherMixedClock]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos h0 h1), Complex.norm_exp]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hre.1])) (div_pos h0 h1).le
  refine ⟨hlow, ?_, κ.cutoff_small.trans hlow⟩
  dsimp [MixedUnbalancedGeometry.ratioUnit, otherMixedClock]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos h0 h1), Complex.norm_exp]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hre.2])) (div_pos h0 h1).le

/-- The coefficient room of the presentations keeps the margin `min (G.amplitude, G.inputRadius, G.parameterRadius) / (64 β)`
to the coefficient room of the analytic records. -/
theorem smallStage_coefficientRoom_add (G : MixedTreeCoefficients S) {pt q : MixedCoefficientPoint S}
    (hpt : pt ∈ smallCoefficientRoom G)
    (hq : ‖q‖ < min G.amplitude (min G.inputRadius G.parameterRadius) / (64 * mixedContourBase (mixedRoomData S))) :
    pt + q ∈ mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S)) := by
  have hβ : 0 < mixedContourBase (mixedRoomData S) :=
    lt_of_lt_of_le (by norm_num) (one_le_mixedContourBase (mixedRoomData S))
  set β := mixedContourBase (mixedRoomData S) with hβdef
  have h64 : (0 : ℝ) < 64 * β := by positivity
  obtain ⟨h1, h2, h3, h4⟩ := hpt
  have hq1 : ‖q.1‖ ≤ ‖q‖ := norm_fst_le q
  have hq2 : ‖q.2.1‖ ≤ ‖q‖ := (norm_fst_le q.2).trans (norm_snd_le q)
  have hq3 : ‖q.2.2.1‖ ≤ ‖q‖ := ((norm_fst_le q.2.2).trans (norm_snd_le q.2)).trans (norm_snd_le q)
  have hq4 : ‖q.2.2.2‖ ≤ ‖q‖ := ((norm_snd_le q.2.2).trans (norm_snd_le q.2)).trans (norm_snd_le q)
  have hA : ‖q‖ < G.amplitude / (64 * β) :=
    hq.trans_le (div_le_div_of_nonneg_right (min_le_left _ _) h64.le)
  have hI : ‖q‖ < G.inputRadius / (64 * β) :=
    hq.trans_le (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) h64.le)
  have hP : ‖q‖ < G.parameterRadius / (64 * β) :=
    hq.trans_le (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) h64.le)
  have e128 : ∀ r : ℝ, 2 * r / (128 * β) = r / (64 * β) := fun r => by field_simp; ring
  have e64 : ∀ r : ℝ, 0 ≤ r → r / (64 * β) + r / (64 * β) ≤ 2 * r / (64 * β) := fun r _ => by
    rw [← add_div]; exact le_of_eq (by ring)
  change 2 * G.amplitude / (128 * β) > ‖pt.1‖ at h1
  change 2 * G.amplitude / (128 * β) > ‖pt.2.1‖ at h2
  change 2 * G.inputRadius / (128 * β) > ‖pt.2.2.1 - (S.stateCenter : ℂ)‖ at h3
  change 2 * G.parameterRadius / (128 * β) > ‖pt.2.2.2 - complexify S.parameterCenter‖ at h4
  rw [e128] at h1 h2 h3 h4
  have hAp := G.amplitude_positive.le
  have hIp := G.input_positive.le
  have hPp := G.parameter_positive.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ‖pt.1 + q.1‖ < 2 * G.amplitude / (64 * β)
    linarith [norm_add_le pt.1 q.1, e64 G.amplitude hAp]
  · change ‖pt.2.1 + q.2.1‖ < 2 * G.amplitude / (64 * β)
    linarith [norm_add_le pt.2.1 q.2.1, e64 G.amplitude hAp]
  · change ‖pt.2.2.1 + q.2.2.1 - (S.stateCenter : ℂ)‖ < 2 * G.inputRadius / (64 * β)
    have e : pt.2.2.1 + q.2.2.1 - (S.stateCenter : ℂ) = (pt.2.2.1 - (S.stateCenter : ℂ)) + q.2.2.1 := by ring
    rw [e]
    linarith [norm_add_le (pt.2.2.1 - (S.stateCenter : ℂ)) q.2.2.1, e64 G.inputRadius hIp]
  · change ‖pt.2.2.2 + q.2.2.2 - complexify S.parameterCenter‖ < 2 * G.parameterRadius / (64 * β)
    have e : pt.2.2.2 + q.2.2.2 - complexify S.parameterCenter =
        (pt.2.2.2 - complexify S.parameterCenter) + q.2.2.2 := by ring
    rw [e]
    linarith [norm_add_le (pt.2.2.2 - complexify S.parameterCenter) q.2.2.2, e64 G.parameterRadius hPp]

/-- The sum of the moduli of the correction coefficients is at most `1 / (8 κ.slot)`. -/
theorem smallStage_thetaCoeff_sum_le {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G) (c : Fin 2) :
    ∑ t : Fin (Fintype.card (FastSlotIndex g)), ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ ≤
      1 / (8 * κ.slot) := by
  have hslot : 0 < κ.slot := κ.slot_pos
  have hterm : ∀ s : FastSlotIndex g,
      ‖fastThetaCoeff g c s.1‖ ≤ ‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖ := by
    intro s
    fin_cases c
    · simp only [Fin.zero_eta, Fin.isValue]
      linarith [norm_nonneg (fastThetaCoeff g 1 s.1)]
    · simp only [Fin.mk_one, Fin.isValue]
      linarith [norm_nonneg (fastThetaCoeff g 0 s.1)]
  have hsum_eq : ∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ =
      ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖ :=
    Equiv.sum_comp (fastSlotEquiv g).symm (fun s : FastSlotIndex g => ‖fastThetaCoeff g c s.1‖)
  have hcomp : ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1‖ ≤
      ∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) :=
    Finset.sum_le_sum fun s _ => hterm s
  have hsmall := κ.slot_small
  have hnn : 0 ≤ ∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) :=
    Finset.sum_nonneg fun s _ => by positivity
  rw [hsum_eq, le_div_iff₀ (by positivity)]
  nlinarith

/-- The clock correction is linear in the small arguments with coefficient sum at most `1 / (8 κ.slot)`. -/
theorem smallStage_theta_sub_le {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G) (c : Fin 2)
    (z z' : Fin (Fintype.card (FastSlotIndex g)) → ℂ) {d : ℝ} (hd : ∀ t, ‖z t - z' t‖ ≤ d) :
    ‖smallTheta g c z - smallTheta g c z'‖ ≤ d / (8 * κ.slot) := by
  have hd0 : 0 ≤ d := (norm_nonneg _).trans (hd (fastSlotEquiv g ⟨.inverse, trivial⟩))
  have e : smallTheta g c z - smallTheta g c z' =
      ∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * (z t - z' t) := by
    simp only [smallTheta, mul_sub, Finset.sum_sub_distrib]
  rw [e]
  calc ‖∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * (z t - z' t)‖
      ≤ ∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ * d := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hd t) (norm_nonneg _)
    _ = (∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖) * d := by rw [Finset.sum_mul]
    _ ≤ 1 / (8 * κ.slot) * d := mul_le_mul_of_nonneg_right (smallStage_thetaCoeff_sum_le g κ c) hd0
    _ = d / (8 * κ.slot) := by ring

/-- The clock correction of small arguments of modulus at most `λ κ.slot` is at most `λ / 8`. -/
theorem smallStage_theta_le {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G) (c : Fin 2)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) {d : ℝ} (hd : ∀ t, ‖z t‖ ≤ d) :
    ‖smallTheta g c z‖ ≤ d / (8 * κ.slot) := by
  have h := smallStage_theta_sub_le g κ c z 0 (d := d) (fun t => by simpa using hd t)
  have h0 : smallTheta g c 0 = 0 := by simp [smallTheta]
  rwa [h0, sub_zero] at h

/-- The denominator correction of the retained ratio is the clock correction of the other clock. -/
theorem smallStage_denominator_eq {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (E : FlagChartExtension D) (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :
    1 + ∑ t, (fastPoleRatio g E).denominator t y.2 * y.1 t = 1 + smallTheta g 1 y.1 := by
  simp [fastPoleRatio, smallTheta, otherMixedClock]

/-- The numerator correction of the retained ratio is the clock correction of the dominant clock. -/
theorem smallStage_numerator_eq {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (E : FlagChartExtension D) (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :
    1 + ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t = 1 + smallTheta g 0 y.1 := by
  simp [fastPoleRatio, smallTheta]

/-- The retained inverse ratio in terms of the clock corrections. -/
theorem smallStage_inverseRatio_eq {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (E : FlagChartExtension D) (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :
    smallInverseRatio g E y = y.1 (fastPoleRatio g E).inverseSlot * (1 + smallTheta g 1 y.1) /
      (g.ratioUnit E y.2 * (1 + smallTheta g 0 y.1)) := by
  rw [smallInverseRatio, smallStage_denominator_eq, smallStage_numerator_eq]
  rfl

/-- The clock shift does not move the inverse argument. -/
theorem smallStage_slotShift_inverse {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (E : FlagChartExtension D) (ν : ℝ) (v : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    smallSlotShift g ν v z (fastPoleRatio g E).inverseSlot = z (fastPoleRatio g E).inverseSlot := by
  have hinv : (fastSlotEquiv g).symm ((fastPoleRatio g E).inverseSlot) =
      (⟨FastSlot.inverse, trivial⟩ : FastSlotIndex g) := by
    simp only [fastPoleRatio]
    exact Equiv.symm_apply_apply _ _
  simp [smallSlotShift, fastSlotShift, hinv]

/-- The retained ratio value is the inverse of the retained inverse ratio wherever it is nonzero. -/
theorem smallStage_value_eq_inv {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (E : FlagChartExtension D) (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :
    (fastPoleRatio g E).value y = (smallInverseRatio g E y)⁻¹ := by
  simp only [RationalPoleRatio.value, smallInverseRatio, inv_div]

end Hilbert16.MixedLayers
