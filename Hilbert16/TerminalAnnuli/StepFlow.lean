import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MixedTransfer
/-!
# Short two-sided mixed flows on a doubled box

With linear profile exponents the undamped mixed field is defined for every
length and slope, including small negative ones. On a box of small lengths
and slopes, amplitudes below half the profile room and parameters in half
the parameter room, the passage exists over the normalized interval, is
unique in the state disk, and its time-one value is analytic in all
arguments. It agrees with the mixed field wherever the length is nonzero.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology NNReal

variable (S : MixedSpec)

/-- The length coordinate. -/
abbrev sLen (x : MixedPoint S) : ℝ := mixedLength S.left.count S.right.count S.ordinaryDimension x
/-- The slope coordinate. -/
abbrev sSl (x : MixedPoint S) : ℝ := mixedSlope S.left.count S.right.count S.ordinaryDimension x
/-- The left amplitudes. -/
abbrev sE (x : MixedPoint S) : Space S.left.count :=
  mixedLeft S.left.count S.right.count S.ordinaryDimension x
/-- The right amplitudes. -/
abbrev sH (x : MixedPoint S) : Space S.right.count :=
  mixedRight S.left.count S.right.count S.ordinaryDimension x
/-- The input state. -/
abbrev sIn (x : MixedPoint S) : ℝ := mixedInput S.left.count S.right.count S.ordinaryDimension x
/-- The ordinary parameters. -/
abbrev sPar (x : MixedPoint S) : Space S.ordinaryDimension :=
  mixedParam S.left.count S.right.count S.ordinaryDimension x

/-- The factor arguments with linear-exponent profiles. -/
def linArgs (x : MixedPoint S) (t z : ℝ) :
    Space (S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
  Fin.append (Fin.append (Fin.append (mixedLinLeft S x t) (mixedLinRight S x (1 - t)))
    (fun _ : Fin 1 => z)) (sPar S x)

/-- The mixed field with linear-exponent profiles, defined for all lengths. -/
def linField (x : MixedPoint S) (t z : ℝ) : ℝ := sLen S x * S.field.realValue (linArgs S x t z)

theorem mixedField_eq_linField (x : MixedPoint S) (hL : sLen S x ≠ 0) (t z : ℝ) :
    mixedField S x t z = linField S x t z := by
  have eL : mixedProfiles S.left (sLen S x) (sSl S x) t (sE S x) = mixedLinLeft S x t :=
    funext fun j => mixedTrue_eqLin S x hL t j
  have eR : mixedProfiles S.right (sLen S x) (sSl S x) (1 - t) (sH S x) =
      mixedLinRight S x (1 - t) :=
    funext fun j => mixedTrue_eqLin_right S x hL (1 - t) j
  simp only [mixedField, linField, linArgs]
  rw [eL, eR]

/-- A bound for every intercept and slope of both rate lists. -/
def rateBound : ℝ :=
  (∑ j, (|(S.left.intercept j : ℝ)| + |(S.left.slope j : ℝ)|)) +
    ∑ j, (|(S.right.intercept j : ℝ)| + |(S.right.slope j : ℝ)|)

theorem rateBound_nonneg : 0 ≤ rateBound S := by
  unfold rateBound
  exact add_nonneg (Finset.sum_nonneg fun j _ => by positivity)
    (Finset.sum_nonneg fun j _ => by positivity)

theorem left_rate_le (j : Fin S.left.count) (L W : ℝ) :
    |(S.left.intercept j : ℝ) * L + (S.left.slope j : ℝ) * W| ≤ rateBound S * (|L| + |W|) := by
  have h1 : |(S.left.intercept j : ℝ) * L + (S.left.slope j : ℝ) * W| ≤
      (|(S.left.intercept j : ℝ)| + |(S.left.slope j : ℝ)|) * (|L| + |W|) := by
    calc _ ≤ |(S.left.intercept j : ℝ) * L| + |(S.left.slope j : ℝ) * W| := abs_add_le _ _
      _ = |(S.left.intercept j : ℝ)| * |L| + |(S.left.slope j : ℝ)| * |W| := by
          rw [abs_mul, abs_mul]
      _ ≤ _ := by nlinarith [abs_nonneg (S.left.intercept j : ℝ), abs_nonneg (S.left.slope j : ℝ),
          abs_nonneg L, abs_nonneg W]
  have h2 : (|(S.left.intercept j : ℝ)| + |(S.left.slope j : ℝ)|) ≤ rateBound S := by
    unfold rateBound
    have := Finset.single_le_sum (f := fun j => |(S.left.intercept j : ℝ)| +
      |(S.left.slope j : ℝ)|) (fun j _ => by positivity) (Finset.mem_univ j)
    have h3 : 0 ≤ ∑ j, (|(S.right.intercept j : ℝ)| + |(S.right.slope j : ℝ)|) :=
      Finset.sum_nonneg fun j _ => by positivity
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))

theorem right_rate_le (j : Fin S.right.count) (L W : ℝ) :
    |(S.right.intercept j : ℝ) * L + (S.right.slope j : ℝ) * W| ≤ rateBound S * (|L| + |W|) := by
  have h1 : |(S.right.intercept j : ℝ) * L + (S.right.slope j : ℝ) * W| ≤
      (|(S.right.intercept j : ℝ)| + |(S.right.slope j : ℝ)|) * (|L| + |W|) := by
    calc _ ≤ |(S.right.intercept j : ℝ) * L| + |(S.right.slope j : ℝ) * W| := abs_add_le _ _
      _ = |(S.right.intercept j : ℝ)| * |L| + |(S.right.slope j : ℝ)| * |W| := by
          rw [abs_mul, abs_mul]
      _ ≤ _ := by nlinarith [abs_nonneg (S.right.intercept j : ℝ),
          abs_nonneg (S.right.slope j : ℝ), abs_nonneg L, abs_nonneg W]
  have h2 : (|(S.right.intercept j : ℝ)| + |(S.right.slope j : ℝ)|) ≤ rateBound S := by
    unfold rateBound
    have := Finset.single_le_sum (f := fun j => |(S.right.intercept j : ℝ)| +
      |(S.right.slope j : ℝ)|) (fun j _ => by positivity) (Finset.mem_univ j)
    have h3 : 0 ≤ ∑ j, (|(S.left.intercept j : ℝ)| + |(S.left.slope j : ℝ)|) :=
      Finset.sum_nonneg fun j _ => by positivity
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))

theorem exp_neg_mul_le {r t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Real.exp (-r * t) ≤ Real.exp |r| := by
  apply Real.exp_le_exp.mpr
  have h1 : -r * t ≤ |r| * t := by nlinarith [neg_abs_le r, ht.1]
  have h2 : |r| * t ≤ |r| := by nlinarith [abs_nonneg r, ht.2]
  linarith

theorem linLeft_norm_le (x : MixedPoint S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖mixedLinLeft S x t‖ ≤ ‖sE S x‖ * Real.exp (rateBound S * (|sLen S x| + |sSl S x|)) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  simp only [mixedLinLeft, norm_mul, Real.norm_eq_abs, Real.abs_exp]
  apply mul_le_mul (norm_le_pi_norm (sE S x) j) _ (Real.exp_pos _).le (norm_nonneg _)
  exact (exp_neg_mul_le ht).trans (Real.exp_le_exp.mpr (left_rate_le S j _ _))

theorem linRight_norm_le (x : MixedPoint S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖mixedLinRight S x (1 - t)‖ ≤ ‖sH S x‖ * Real.exp (rateBound S * (|sLen S x| + |sSl S x|)) := by
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  simp only [mixedLinRight, norm_mul, Real.norm_eq_abs, Real.abs_exp]
  apply mul_le_mul (norm_le_pi_norm (sH S x) j) _ (Real.exp_pos _).le (norm_nonneg _)
  exact (exp_neg_mul_le ht').trans (Real.exp_le_exp.mpr (right_rate_le S j _ _))

/-- Half-widths of a step box; the analytic box is twice as large. -/
structure StepBox where
  wL : ℝ
  wW : ℝ
  wE : ℝ
  wZ : ℝ
  wP : ℝ
  wL_pos : 0 < wL
  wW_pos : 0 < wW
  wE_pos : 0 < wE
  wZ_pos : 0 < wZ
  wP_pos : 0 < wP
  profile : 2 * wE * Real.exp (rateBound S * (2 * wL + 2 * wW)) < S.profileRadius
  param : 2 * wP ≤ S.parameterRadius
  state : 2 * wZ + 2 * wL * S.field.bound < S.stateRadius

namespace StepBox

variable {S} (B : StepBox S)

/-- The doubled box where the step map is analytic. -/
def big : Set (MixedPoint S) :=
  {x | |sLen S x| < 2 * B.wL ∧ |sSl S x| < 2 * B.wW ∧ ‖sE S x‖ < 2 * B.wE ∧
    ‖sH S x‖ < 2 * B.wE ∧ |sIn S x - S.stateCenter| < 2 * B.wZ ∧
    ‖sPar S x - S.parameterCenter‖ < 2 * B.wP}

theorem big_open : IsOpen B.big := by
  have cL := mixedLength_cont S.left.count S.right.count S.ordinaryDimension
  have cW := mixedSlope_cont S.left.count S.right.count S.ordinaryDimension
  have cE := mixedLeft_cont S.left.count S.right.count S.ordinaryDimension
  have cH := mixedRight_cont S.left.count S.right.count S.ordinaryDimension
  have cI := mixedInput_cont S.left.count S.right.count S.ordinaryDimension
  have cP := mixedParam_cont S.left.count S.right.count S.ordinaryDimension
  exact (isOpen_lt (continuous_abs.comp cL) continuous_const).inter
    ((isOpen_lt (continuous_abs.comp cW) continuous_const).inter
    ((isOpen_lt (continuous_norm.comp cE) continuous_const).inter
    ((isOpen_lt (continuous_norm.comp cH) continuous_const).inter
    ((isOpen_lt (continuous_abs.comp (cI.sub continuous_const)) continuous_const).inter
    (isOpen_lt (continuous_norm.comp (cP.sub continuous_const)) continuous_const)))))

/-- The tube radius used for uniqueness. -/
def tube : ℝ := (S.stateRadius + (2 * B.wZ + 2 * B.wL * S.field.bound)) / 2

theorem tube_lt : B.tube < S.stateRadius := by
  unfold tube; linarith [B.state]

theorem tube_gt : 2 * B.wZ + 2 * B.wL * S.field.bound < B.tube := by
  unfold tube; linarith [B.state]

/-- Profiles of box points stay in the profile room. -/
theorem profiles_mem {x : MixedPoint S} (hx : x ∈ B.big) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖mixedLinLeft S x t‖ < S.profileRadius ∧ ‖mixedLinRight S x (1 - t)‖ < S.profileRadius := by
  obtain ⟨hL, hW, hE, hH, -, -⟩ := hx
  have hg : Real.exp (rateBound S * (|sLen S x| + |sSl S x|)) ≤
      Real.exp (rateBound S * (2 * B.wL + 2 * B.wW)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (rateBound_nonneg S))
  have hpos := Real.exp_pos (rateBound S * (|sLen S x| + |sSl S x|))
  constructor
  · calc ‖mixedLinLeft S x t‖ ≤ ‖sE S x‖ * Real.exp (rateBound S * (|sLen S x| + |sSl S x|)) :=
          linLeft_norm_le S x ht
      _ ≤ 2 * B.wE * Real.exp (rateBound S * (2 * B.wL + 2 * B.wW)) :=
          mul_le_mul hE.le hg hpos.le (by linarith [B.wE_pos])
      _ < S.profileRadius := B.profile
  · calc ‖mixedLinRight S x (1 - t)‖ ≤ ‖sH S x‖ * Real.exp (rateBound S * (|sLen S x| + |sSl S x|)) :=
          linRight_norm_le S x ht
      _ ≤ 2 * B.wE * Real.exp (rateBound S * (2 * B.wL + 2 * B.wW)) :=
          mul_le_mul hH.le hg hpos.le (by linarith [B.wE_pos])
      _ < S.profileRadius := B.profile

end StepBox

end Hilbert16.TerminalAnnuli
