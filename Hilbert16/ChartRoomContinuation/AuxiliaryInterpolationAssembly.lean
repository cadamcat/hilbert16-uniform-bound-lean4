import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationBasis
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationBump
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationCorrectionDegrees
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationEven
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationInitial
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationJetSize
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationOdd
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationPoint
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.AuxiliaryCoefficientMass
import Hilbert16.ChartRoomContinuation.AuxiliaryInitialFormula
import Hilbert16.ChartRoomContinuation.AuxiliaryInterpolantValue
import Hilbert16.ChartRoomContinuation.AuxiliaryInterpolation
import Hilbert16.ChartRoomContinuation.AuxiliaryInterpolationResidual
import Hilbert16.ChartRoomContinuation.InitialAuxiliaryRowKernel
import Hilbert16.ChartRoomContinuation.InterpolationInitialJetSize
import Hilbert16.ChartRoomContinuation.ModifiedInterpolationDatum
import Hilbert16.ImplicitRoots.InterpolationCoefficients
import Hilbert16.ImplicitRoots.InterpolationFunctions
import Hilbert16.ImplicitRoots.InterpolationScheme
import Hilbert16.ImplicitRoots.InterpolationTarget
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Formula
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Linear
/-! # Bounded interpolation from auxiliary coefficients -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.ImplicitRoots Hilbert16.InversePackets.DatumEstimates
open scoped BigOperators

private theorem interpolation_scale_height_le {n : ℕ} {b : Space n}
    (Q : OrdinaryInterpolationRequest n b) {g : ℝ} (height : |g| ≤ Q.width) :
    iScale Q * |g| ≤ Real.pi / 4 := by
  have compare := mul_le_mul_of_nonneg_left height (iScale_pos Q).le
  linarith [iScale_mul_width' Q, Real.pi_pos]

private theorem interpolation_tan_sq_le_one {n : ℕ} {b : Space n}
    (Q : OrdinaryInterpolationRequest n b) {g : ℝ} (height : |g| ≤ Q.width) :
    Real.tan (iScale Q * g) ^ 2 ≤ 1 := by
  have im : (Complex.I * (g : ℂ)).im = g := by simp
  have normTanh := norm_tanh_mul_le (iScale_pos Q).le
    (w := Complex.I * g) (by rw [im]; exact interpolation_scale_height_le Q height)
  rw [tanh_I_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs] at normTanh
  have sq := pow_le_pow_left₀ (abs_nonneg _) normTanh 2
  simpa only [sq_abs, one_pow] using sq

/-- Every real affine equation shared by the interpolation data and the two
targets is an equation of the selected complex ordinary function.
Source: `04-calculus.tex:695–745,775–784`. -/
def PreservesInterpolationAffineEquations {n : ℕ} {b : Space n}
    {Q : OrdinaryInterpolationRequest n b} (D : OrdinaryInterpolationDatum Q)
    (target : ComplexSpace n) (value : ℂ → ComplexSpace n) : Prop :=
  ∀ w : Space n,
    interpolationRealForm w (D.jet 0) = interpolationRealForm w b →
    (∀ a, 0 < a → a ≤ Q.matchOrder → interpolationRealForm w (D.jet a) = 0) →
    interpolationComplexForm w D.target = (interpolationRealForm w b : ℂ) →
    interpolationComplexForm w target = (interpolationRealForm w b : ℂ) →
    ∀ z, interpolationComplexForm w (value z) = (interpolationRealForm w b : ℂ)

set_option maxHeartbeats 1000000 in
/-- Assemble a bounded interpolant from a uniform auxiliary coefficient
solve. The larger height determines the smallness threshold and the window
for the Taylor comparison. Source `04-calculus.tex:695–745,751–784,795–812`. -/
theorem uniformAuxiliaryInterpolation_of_coefficients {n : ℕ} {b : Space n}
    (Q : OrdinaryInterpolationRequest n b) {K W : ℝ} {p : ℕ}
    (targetNonnegative : 0 ≤ K) (targetSlack : K < Q.targetError) (wn : 0 ≤ W)
    (positiveOrder : 1 ≤ p) (windowOrder : p + (Q.lowerOrder + 3) ≤ Q.errorOrder - 1)
    (matched : Q.lowerOrder + 4 ≤ Q.matchOrder)
    (admitted : OrdinaryInterpolationDatum Q → ℝ → ComplexSpace n → Prop)
    (solve : ∀ (D : OrdinaryInterpolationDatum Q) (c₀ g : ℝ)
      (hc₀ : 0 < c₀) (scale : c₀ ≤ iScale Q)
      (height : |D.height| < iRadius Q) (amplitude : interpolationAmplitude D c₀ < iRadius Q),
      |g| < iRadius Q → ∀ target : ComplexSpace n, admitted D g target →
        let J := iInterpolant Q D hc₀ scale height amplitude
        let z := (D.anchor : ℂ) + Complex.I * g
        ∃ ev od : Space n,
          (∀ j, (ev j : ℂ) * auxiliaryInterpolationBasis (iScale Q) c₀ D.anchor D.height
              (interpolationEven Q.lowerOrder) (interpolationPoint D) +
            (od j : ℂ) * auxiliaryInterpolationBasis (iScale Q) c₀ D.anchor D.height
              (interpolationOdd Q.lowerOrder) (interpolationPoint D) = 0) ∧
          (∀ j, (ev j : ℂ) * auxiliaryInterpolationBasis (iScale Q) c₀ D.anchor D.height
              (interpolationEven Q.lowerOrder) z +
            (od j : ℂ) * auxiliaryInterpolationBasis (iScale Q) c₀ D.anchor D.height
              (interpolationOdd Q.lowerOrder) z = target j - J.test.value z j) ∧
          ‖ev‖ + ‖od‖ ≤ W * (max |D.height| |g|) ^ p) :
    ∃ δ A L : ℝ, 0 < δ ∧ 0 < A ∧ 0 ≤ L ∧ ∀ (D : OrdinaryInterpolationDatum Q) (c₀ g : ℝ),
      0 < c₀ → c₀ ≤ iScale Q → interpolationAmplitude D c₀ < δ → max |D.height| |g| < δ →
      ‖D.target - (fun j => ∑ a ∈ Finset.range (Q.matchOrder + 1),
        (Complex.I * (D.height : ℂ)) ^ a / (a.factorial : ℂ) * (D.jet a j : ℂ))‖ ≤
          K * |D.height| ^ Q.errorOrder →
      ∀ target : ComplexSpace n, admitted D g target →
        ∃ (D' : OrdinaryInterpolationDatum Q) (J' : LowerJetInterpolant Q D' (iScale Q) c₀ (iConst Q)),
          D'.anchor = D.anchor ∧ D'.height = D.height ∧ D'.target = D.target ∧
          (∀ a, a ≤ Q.lowerOrder → D'.jet a = D.jet a) ∧
          J'.test.value ((D.anchor : ℂ) + Complex.I * g) = target ∧
          interpolationAmplitude D' c₀ ≤ A * (interpolationAmplitude D c₀ + max |D.height| |g|) ∧
          (g ≠ 0 → Real.tan (iScale Q * D.height) ^ 2 ≠ Real.tan (iScale Q * g) ^ 2 →
            PreservesInterpolationAffineEquations D target J'.test.value) ∧
          ∀ (v ρ : ℝ), max |D.height| |g| ≤ ρ → |v| ≤ ρ → ρ ≤ 1 → ρ < Q.width →
            ∀ compared : ComplexSpace n,
              (∀ j, ‖compared j - ∑ a ∈ Finset.range (Q.matchOrder + 1),
                (Complex.I * (v : ℂ)) ^ a / (a.factorial : ℂ) * (D.jet a j : ℂ)‖ ≤
                  K * ρ ^ (Q.errorOrder - 1)) →
              ‖compared - J'.test.value ((D.anchor : ℂ) + Complex.I * v)‖ ≤
                L * ρ ^ (p + (Q.lowerOrder + 3)) := by
  let c := iScale Q
  let U := coeffSum Q
  let B := bumpConst (Q.matchOrder + 1)
  let H := basisConst Q.width (Q.matchOrder + 1)
  let L := B + H * U
  let M := K + L + iConst Q * (1 + Q.targetError) * 2 ^ (Q.lowerOrder + 3)
  let P := ∑ a ∈ Finset.range (Q.matchOrder + 1), bumpConst a
  let S := ∑ a ∈ Finset.range (Q.matchOrder + 1), basisConst Q.width a
  let A := 1 + P + S * (U + 2 * W)
  let T := 2 * B + H * (2 * U + 2 * W)
  let residualBound := M + 2 ^ (Q.lowerOrder + 6) * W
  have cn := (iScale_pos Q).le
  have un : 0 ≤ U := coeffSum_nonneg Q
  have bn : 0 ≤ B := bumpConst_nonneg _
  have hn : 0 ≤ H := basisConst_nonneg Q.width_positive _
  have ln : 0 ≤ L := by dsimp [L]; positivity
  have mn : 0 ≤ M := by
    have := (iConst_pos Q).le
    have := Q.targetError_nonnegative
    dsimp [M]
    positivity
  have pn : 0 ≤ P := Finset.sum_nonneg fun a _ => bumpConst_nonneg a
  have sn : 0 ≤ S := Finset.sum_nonneg fun a _ => basisConst_nonneg Q.width_positive a
  have an : 0 < A := by dsimp [A]; positivity
  have tn : 0 ≤ T := by dsimp [T]; positivity
  have radiusPositive := iRadius_pos Q
  let δ := min (iRadius Q / (2 * A + 1)) ((Q.targetError - K) / (T + 1))
  have δPositive : 0 < δ := lt_min (div_pos radiusPositive (by positivity))
    (div_pos (sub_pos.mpr targetSlack) (by positivity))
  have δRadius : δ ≤ iRadius Q :=
    (min_le_left _ _).trans (div_le_self radiusPositive.le (by linarith))
  have δUnit : δ ≤ 1 := δRadius.trans ((iRadius_le_half Q).trans (by norm_num))
  have δWidth : δ < Q.width := by
    have := δRadius.trans (iRadius_le_width Q)
    linarith [Q.width_positive]
  have δBudget : δ * (T + 1) ≤ Q.targetError - K :=
    (le_div_iff₀ (by positivity : 0 < T + 1)).mp (min_le_right _ _)
  have δAmplitude : δ * (2 * A + 1) ≤ iRadius Q :=
    (le_div_iff₀ (by positivity : 0 < 2 * A + 1)).mp (min_le_left _ _)
  refine ⟨δ, A, residualBound, δPositive, an, by dsimp [residualBound]; positivity, ?_⟩
  intro D c₀ g hc₀ scale small short targetBound target allowed
  let x := interpolationAmplitude D c₀
  let y := max |D.height| |g|
  have heightLe : |D.height| ≤ y := le_max_left _ _
  have yn : 0 ≤ y := (abs_nonneg _).trans heightLe
  have height : |D.height| < iRadius Q := (heightLe.trans_lt short).trans_le δRadius
  have amplitude : x < iRadius Q := small.trans_le δRadius
  let J := iInterpolant Q D hc₀ scale height amplitude
  have gRadius : |g| < iRadius Q := ((le_max_right _ _).trans_lt short).trans_le δRadius
  have hWidth := heightLe.trans_lt (short.trans δWidth)
  have hShort := heightLe.trans (short.le.trans δUnit)
  have iYnonnegative := iY_nonneg hc₀ scale height amplitude
  have Xle : iX Q D c₀ ≤ x := (le_add_of_nonneg_right iYnonnegative).trans_eq (amplitude_eq Q D c₀).symm
  have offset : c₀ * ‖D.jet 0 - b‖ ≤ x :=
    (le_add_of_nonneg_right (positiveJetSize_nonneg Q.matchOrder D.jet)).trans Xle
  have xn : 0 ≤ x := (mul_nonneg hc₀.le (norm_nonneg _)).trans offset
  have oldMass : iSize Q J.coefficient 0 0 ≤ U * x := by
    change iSize Q (iCoeff Q D c₀) 0 0 ≤ _
    simpa only [iSize, norm_zero, add_zero] using
      (sum_iCoeff_le hc₀ scale height amplitude).trans (mul_le_mul_of_nonneg_left Xle un)
  have remainderConstant : B * c₀ * ‖D.jet 0 - b‖ + H * iSize Q J.coefficient 0 0 ≤ L := by
    calc
      _ = B * (c₀ * ‖D.jet 0 - b‖) + H * iSize Q J.coefficient 0 0 := by ring
      _ ≤ B * x + H * (U * x) := add_le_add (mul_le_mul_of_nonneg_left offset bn)
        (mul_le_mul_of_nonneg_left oldMass hn)
      _ = L * x := by dsimp [L]; ring
      _ ≤ L := mul_le_of_le_one_right ln (small.le.trans δUnit)
  let z : ℂ := (D.anchor : ℂ) + Complex.I * g
  obtain ⟨ev, od, primary, secondary, auxSize⟩ :=
    solve D c₀ g hc₀ scale height amplitude gRadius target allowed
  have auxiliarySize : ‖ev‖ + ‖od‖ ≤ W * y := auxSize.trans <|
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one yn (short.le.trans δUnit) positiveOrder) wn
      |>.trans_eq (by simp only [pow_one])
  let updated := auxiliaryInterpolationCoefficients c D.height Q.lowerOrder J.coefficient ev od
  have updatedMass : iSize Q updated 0 0 ≤ U * x + 2 * W * y := by
    calc
      _ ≤ iSize Q J.coefficient 0 0 + (1 + Real.tan (c * D.height) ^ 2) * (‖ev‖ + ‖od‖) :=
        auxiliaryInterpolation_size_le Q c D.height J.coefficient ev od
      _ ≤ U * x + 2 * (W * y) := add_le_add oldMass <|
        mul_le_mul (by linarith [interpolation_tan_sq_le_one Q hWidth.le]) auxiliarySize
          (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
      _ = _ := by ring
  obtain ⟨initial, lowerJets⟩ := auxiliaryInterpolation_initial_formula D c c₀ J.coefficient ev od matched
  have primaryInitial (j : Fin n) :
      interpolationInitial D c c₀ updated (interpolationPoint D) j =
        interpolationInitial D c c₀ J.coefficient (interpolationPoint D) j := by
    rw [initial, add_assoc]
    exact add_eq_left.mpr (primary j)
  have budget : K + 2 * (B * c₀ * ‖D.jet 0 - b‖) +
      H * (iSize Q J.coefficient 0 0 + iSize Q updated 0 0) ≤ Q.targetError := by
    calc
      _ = K + (2 * B) * (c₀ * ‖D.jet 0 - b‖) + H * (iSize Q J.coefficient 0 0 + iSize Q updated 0 0) := by ring
      _ ≤ K + (2 * B) * δ + H * (U * δ + (U * δ + 2 * W * δ)) := by
        have h₁ := mul_le_mul_of_nonneg_left small.le un
        have h₂ := mul_le_mul_of_nonneg_left short.le (by positivity : 0 ≤ 2 * W)
        exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (offset.trans small.le) (by positivity)))
          (mul_le_mul_of_nonneg_left (add_le_add (oldMass.trans h₁) (updatedMass.trans (add_le_add h₁ h₂))) hn)
      _ = K + δ * T := by dsimp [T]; ring
      _ ≤ Q.targetError := by
        have h : δ * T ≤ Q.targetError - K :=
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) δPositive.le).trans δBudget
        linarith only [h]
  obtain ⟨D', anchor, newHeight, valueJet, newTarget, jetMatch⟩ :=
    modifiedInterpolationDatum_exists D hc₀ scale hWidth hShort J updated primaryInitial targetBound budget
  have matchOldAnchor (a : ℕ) (j : Fin n) :
      realJet a (fun t => interpolationInitial D c c₀ updated t j) D.anchor = (D'.jet a j : ℂ) := by
    have sameFormula : (fun t : ℝ => interpolationInitial D' c c₀ updated t j) =
        fun t : ℝ => interpolationInitial D c c₀ updated t j := by
      funext t
      simp only [interpolationInitial, anchor, valueJet]
    rw [← sameFormula, ← anchor]
    exact jetMatch a j
  have newJetSize := interpolationJetSize_le_of_initial_match D D' hc₀ scale updated (fun a _ j => matchOldAnchor a j)
  have origTargetPart : c₀ * ‖D.jet 0 - b‖ + (1 + Q.targetError) * |D.height| ^ (Q.errorOrder - Q.lowerOrder - 2) ≤ x := by
    have h := positiveJetSize_nonneg Q.matchOrder D.jet
    dsimp [x, interpolationAmplitude]
    change 0 ≤ interpolationJetSize D at h
    linarith only [h]
  have newAmp : interpolationAmplitude D' c₀ ≤ A * (x + y) := by
    have mass := mul_le_mul_of_nonneg_left updatedMass sn
    have bump : P * c₀ * ‖D.jet 0 - b‖ ≤ P * x := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left offset pn
    have jetSize : interpolationJetSize D' ≤ P * x + S * (U * x + 2 * W * y) := newJetSize.trans (add_le_add bump mass)
    have xLe : x ≤ x + y := le_add_of_nonneg_right yn
    have yLe : y ≤ x + y := le_add_of_nonneg_left xn
    have massLe : U * x + 2 * W * y ≤ (U + 2 * W) * (x + y) := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left xLe un)
        (mul_le_mul_of_nonneg_left yLe (mul_nonneg (by norm_num) wn))
    calc
      _ = c₀ * ‖D.jet 0 - b‖ + (1 + Q.targetError) * |D.height| ^ (Q.errorOrder - Q.lowerOrder - 2) +
          interpolationJetSize D' := by rw [interpolationAmplitude, valueJet, newHeight]; ring
      _ ≤ x + (P * x + S * (U * x + 2 * W * y)) := add_le_add origTargetPart jetSize
      _ ≤ (x + y) + (P * (x + y) + S * ((U + 2 * W) * (x + y))) :=
        add_le_add xLe (add_le_add (mul_le_mul_of_nonneg_left xLe pn) (mul_le_mul_of_nonneg_left massLe sn))
      _ = A * (x + y) := by dsimp [A]; ring
  have newSmall : interpolationAmplitude D' c₀ < iRadius Q := by
    have h₁ : x + y < δ + δ := add_lt_add small short
    have h₂ : A * (δ + δ) ≤ iRadius Q := by
      calc
        _ = δ * (2 * A) := by ring
        _ ≤ δ * (2 * A + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) δPositive.le
        _ ≤ _ := δAmplitude
    exact (newAmp.trans_lt (mul_lt_mul_of_pos_left h₁ an)).trans_le h₂
  have newHeightSmall : |D'.height| < iRadius Q := by rwa [newHeight]
  let J' := iInterpolant Q D' hc₀ scale newHeightSmall newSmall
  have formula := lowerJetInterpolant_auxiliaryValue D D' (iScale_pos Q)
    (scale_height hc₀ scale height amplitude) J J' ev od matched anchor newHeight valueJet newTarget
    (fun a _ j => jetMatch a j) primary
  refine ⟨D', J', anchor, newHeight, newTarget, ?_, ?_, newAmp, ?_, ?_⟩
  · intro a ha
    funext j
    exact Complex.ofReal_injective ((matchOldAnchor a j).symm.trans
      ((lowerJets a ha j).trans (J.initial_match a (by omega) j)))
  · funext j
    change J'.test.value z j = target j
    rw [formula, add_assoc, secondary]
    ring
  · intro nonzero separated w valueRow jetRows primaryRow secondaryRow v
    let correction : ℂ → ComplexSpace n := fun s j =>
      (ev j : ℂ) * auxiliaryInterpolationBasis c c₀ D.anchor D.height (interpolationEven Q.lowerOrder) s +
      (od j : ℂ) * auxiliaryInterpolationBasis c c₀ D.anchor D.height (interpolationOdd Q.lowerOrder) s
    have main := interpolation_interpolant_affine D w hc₀ scale height amplitude valueRow jetRows primaryRow
    have atTarget : correction z = target - J.test.value z := funext secondary
    have kernel : interpolationComplexForm w (correction z) = 0 := by
      rw [atTarget, map_sub, secondaryRow, main z, sub_self]
    have pole : |c * g| < Real.pi / 2 := by
      have h := interpolation_scale_height_le Q ((le_max_right _ _).trans (short.trans δWidth).le)
      rw [abs_mul, abs_of_pos (iScale_pos Q)]
      exact h.trans_lt (by linarith only [Real.pi_pos])
    have row := initialAuxiliaryCorrection_rowKernel w ev od c c₀ D.anchor D.height g Q.lowerOrder
      (iScale_pos Q) nonzero pole separated kernel v
    have value : J'.test.value v = J.test.value v + correction v := by
      funext j
      rw [formula]
      exact (add_assoc _ _ _)
    rw [value, map_add, main v, row, add_zero]
  · intro v ρ auxiliaryWindow evaluationWindow unit width compared bounds
    let zv : ℂ := (D.anchor : ℂ) + Complex.I * v
    let perturbation : ComplexSpace n := fun j =>
      (ev j : ℂ) * auxiliaryInterpolationBasis c c₀ D.anchor D.height (interpolationEven Q.lowerOrder) zv +
      (od j : ℂ) * auxiliaryInterpolationBasis c c₀ D.anchor D.height (interpolationOdd Q.lowerOrder) zv
    have nonnegative : 0 ≤ ρ := yn.trans auxiliaryWindow
    have primaryWindow := heightLe.trans auxiliaryWindow
    have mainBound := lowerJetInterpolant_residual_on_vertical_window D hc₀ scale
      (iConst_pos Q).le targetNonnegative (evaluationWindow.trans_lt width)
      unit primaryWindow evaluationWindow J compared remainderConstant bounds
    have strip : c * ρ ≤ Real.pi / 4 := by
      simpa only [abs_of_nonneg nonnegative] using
        interpolation_scale_height_le Q (g := ρ) (by simpa only [abs_of_nonneg nonnegative] using width.le)
    obtain ⟨evenLow, evenHigh, oddLow, oddHigh⟩ := interpolation_correction_degrees Q.lowerOrder
    have evenBasis := auxiliaryInterpolationBasis_norm_on_vertical_window D.anchor hc₀.le scale
      (iScale_le_one Q) strip unit primaryWindow evaluationWindow evenLow evenHigh
    have oddBasis := auxiliaryInterpolationBasis_norm_on_vertical_window D.anchor hc₀.le scale
      (iScale_le_one Q) strip unit primaryWindow evaluationWindow oddLow oddHigh
    have perComponent (vector : Space n) (y : ℂ) (j : Fin n)
        (hy : ‖y‖ ≤ 2 ^ (Q.lowerOrder + 6) * ρ ^ (Q.lowerOrder + 3)) :
        ‖(vector j : ℂ) * y‖ ≤ ‖vector‖ * (2 ^ (Q.lowerOrder + 6) * ρ ^ (Q.lowerOrder + 3)) := by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul (norm_le_pi_norm _ j) hy (norm_nonneg _) (norm_nonneg _)
    have perturbationBound : ‖perturbation‖ ≤ W * 2 ^ (Q.lowerOrder + 6) * ρ ^ (p + (Q.lowerOrder + 3)) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
      calc
        ‖perturbation j‖ ≤ (‖ev‖ + ‖od‖) * (2 ^ (Q.lowerOrder + 6) * ρ ^ (Q.lowerOrder + 3)) := by
          unfold perturbation
          rw [add_mul]
          exact (norm_add_le _ _).trans
            (add_le_add (perComponent ev _ j evenBasis) (perComponent od _ j oddBasis))
        _ ≤ (W * ρ ^ p) *
            (2 ^ (Q.lowerOrder + 6) * ρ ^ (Q.lowerOrder + 3)) := by
          exact mul_le_mul_of_nonneg_right
            (auxSize.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ yn auxiliaryWindow _) wn)) (by positivity)
        _ = _ := by rw [pow_add]; ring
    have value : J'.test.value zv = J.test.value zv + perturbation := by
      funext j
      rw [formula]
      change _ = J.test.value zv j + (_ + _)
      ring
    change ‖compared - J'.test.value zv‖ ≤ _
    rw [value, ← sub_sub]
    calc
      _ ≤ ‖compared - J.test.value zv‖ + ‖perturbation‖ := norm_sub_le _ _
      _ ≤ M * ρ ^ (p + (Q.lowerOrder + 3)) + W * 2 ^ (Q.lowerOrder + 6) * ρ ^ (p + (Q.lowerOrder + 3)) :=
        add_le_add (mainBound.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one nonnegative unit windowOrder) mn)) perturbationBound
      _ = _ := by dsimp [residualBound]; ring

#print axioms uniformAuxiliaryInterpolation_of_coefficients

end Hilbert16.FramePolynomial.ChartRoomAssembly
