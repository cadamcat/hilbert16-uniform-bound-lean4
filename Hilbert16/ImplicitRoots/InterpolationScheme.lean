import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.ComplexPathJet
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationCorrectionDegrees
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationEven
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationInitial
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationJetSize
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationOdd
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationPoint
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.InterpolationAnchor
import Hilbert16.ImplicitRoots.InterpolationBasis
import Hilbert16.ImplicitRoots.InterpolationCoefficients
import Hilbert16.ImplicitRoots.InterpolationDecay
import Hilbert16.ImplicitRoots.InterpolationFunctions
import Hilbert16.ImplicitRoots.InterpolationTarget
import Hilbert16.ImplicitRoots.RealJetBridge
/-!
# Ordinary interpolation with fixed lower jets

The scale of the tanh basis is fixed by the strip width. Constants and the
admissible radius are fixed by the request. For each datum and bump scale the
triangular coefficients match all prescribed jets, the two corrections attain
the target, and the full-strip value, range, derivative and Taylor bounds hold.
-/

noncomputable section

namespace Hilbert16.ImplicitRoots

open Complex Set Filter Metric
open scoped Topology Real Nat
open Hilbert16.Blueprint

variable {n : ℕ} {b : Space n}

/-- The fixed basis scale for a request. -/
def iScale (Q : OrdinaryInterpolationRequest n b) : ℝ := min 1 (π / (16 * Q.width))

theorem iScale_pos (Q : OrdinaryInterpolationRequest n b) : 0 < iScale Q :=
  lt_min one_pos (div_pos Real.pi_pos (by have := Q.width_positive; positivity))

theorem iScale_le_one (Q : OrdinaryInterpolationRequest n b) : iScale Q ≤ 1 := min_le_left _ _

theorem iScale_mul_width (Q : OrdinaryInterpolationRequest n b) :
    iScale Q * Q.width ≤ π / 16 := by
  have hW := Q.width_positive
  calc iScale Q * Q.width ≤ π / (16 * Q.width) * Q.width :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hW.le
    _ = π / 16 := by field_simp

theorem iScale_mul_width' (Q : OrdinaryInterpolationRequest n b) :
    iScale Q * Q.width ≤ π / 8 := by
  linarith [iScale_mul_width Q, Real.pi_pos]

theorem mem_poleFree_of_im {Q : OrdinaryInterpolationRequest n b} {z : ℂ} (hz : |z.im| < Q.width) :
    z ∈ poleFree (iScale Q) := by
  show iScale Q * |z.im| < π / 2
  have := iScale_mul_width Q
  nlinarith [mul_le_mul_of_nonneg_left hz.le (iScale_pos Q).le, Real.pi_pos]

theorem iScale_mul_im_le {Q : OrdinaryInterpolationRequest n b} {z : ℂ} (hz : |z.im| ≤ Q.width) :
    iScale Q * |z.im| ≤ π / 4 := by
  have := iScale_mul_width Q
  nlinarith [mul_le_mul_of_nonneg_left hz (iScale_pos Q).le, Real.pi_pos]

/-- The matched initial jets give a Taylor approximation of the initial formula at the
interpolation point. -/
theorem init_taylor (Q : OrdinaryInterpolationRequest n b) (D : OrdinaryInterpolationDatum Q)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₀c : c₀ ≤ iScale Q) (hhW : |D.height| < Q.width) (j : Fin n) :
    ‖iFun D (iScale Q) c₀ (jetCoeff (iScale Q) c₀ D.jet (D.jet 0 - b)) 0 0 (interpolationPoint D) j -
      ∑ a ∈ Finset.range (Q.matchOrder + 1),
        (Complex.I * D.height) ^ a / (a ! : ℂ) * (D.jet a j : ℂ)‖ ≤
      (bumpConst (Q.matchOrder + 1) * c₀ * ‖D.jet 0 - b‖ + basisConst Q.width (Q.matchOrder + 1) *
        iSize Q (jetCoeff (iScale Q) c₀ D.jet (D.jet 0 - b)) 0 0) *
        |D.height| ^ (Q.matchOrder + 1) / (Q.matchOrder) ! := by
  set c := iScale Q
  set coeff := jetCoeff c c₀ D.jet (D.jet 0 - b)
  set f : ℂ → ℂ := fun z => iFun D c c₀ coeff 0 0 z j
  have hW := Q.width_positive
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (D.anchor : ℂ) + (t : ℂ) * (Complex.I * D.height) ∈
      poleFree c := by
    intro t ht
    apply mem_poleFree_of_im
    have : ((D.anchor : ℂ) + (t : ℂ) * (Complex.I * D.height)).im = t * D.height := by simp
    rw [this, abs_mul, abs_of_nonneg ht.1]
    nlinarith [ht.2, abs_nonneg D.height]
  have hT := norm_taylor_segment_le (poleFree_open c) (iFun_analyticOnNhd D hc₀.le hc₀c coeff 0 0 j)
    hseg Q.matchOrder (B := bumpConst (Q.matchOrder + 1) * c₀ * ‖D.jet 0 - b‖ +
      basisConst Q.width (Q.matchOrder + 1) * iSize Q coeff 0 0) (fun t ht => by
      apply norm_iteratedDeriv_iFun_le D hc₀ hc₀c (iScale_le_one Q) hW (iScale_mul_width' Q)
        coeff 0 0 j (by omega)
      have : ((D.anchor : ℂ) + (t : ℂ) * (Complex.I * D.height)).im = t * D.height := by simp
      rw [this, abs_mul, abs_of_nonneg ht.1]
      nlinarith [ht.2, abs_nonneg D.height])
  have hpt : (D.anchor : ℂ) + Complex.I * D.height = interpolationPoint D := rfl
  rw [hpt] at hT
  have hsum : ∑ k ∈ Finset.range (Q.matchOrder + 1), (Complex.I * D.height) ^ k / (k ! : ℂ) *
      iteratedDeriv k f D.anchor = ∑ a ∈ Finset.range (Q.matchOrder + 1),
        (Complex.I * D.height) ^ a / (a ! : ℂ) * (D.jet a j : ℂ) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [iteratedDeriv_iFun_anchor D hc₀.le hc₀c coeff 0 0 j k D.anchor,
      iteratedDeriv_iRef_anchor D (iScale_pos Q) c₀ 0 0 j (by simp at hk; omega)
        (Or.inr rfl) (Or.inr rfl)]
  rw [hsum] at hT
  refine hT.trans (le_of_eq ?_)
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

section Constants

variable (Q : OrdinaryInterpolationRequest n b)

/-- The coefficient constants. -/
def coeffConst (a : ℕ) : ℝ := Classical.choose (jetCoeff_bound (n := n) (iScale_pos Q) (iScale_le_one Q)
  Q.width_positive (iScale_mul_width' Q) Q.matchOrder a)

theorem coeffConst_nonneg (a : ℕ) : 0 ≤ coeffConst Q a :=
  (Classical.choose_spec (jetCoeff_bound (n := n) (iScale_pos Q) (iScale_le_one Q)
    Q.width_positive (iScale_mul_width' Q) Q.matchOrder a)).1

theorem coeffConst_spec (a : ℕ) {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₀c : c₀ ≤ iScale Q)
    (jet : ℕ → Space n) (δ : Space n) (ha : a ≤ Q.matchOrder) :
    ‖jetCoeff (iScale Q) c₀ jet δ a‖ ≤ coeffConst Q a * (c₀ * ‖δ‖ + positiveJetSize Q.matchOrder jet) :=
  (Classical.choose_spec (jetCoeff_bound (n := n) (iScale_pos Q) (iScale_le_one Q)
    Q.width_positive (iScale_mul_width' Q) Q.matchOrder a)).2 c₀ hc₀ hc₀c jet δ ha

def coeffSum : ℝ := ∑ a ∈ Finset.range (Q.matchOrder + 1), coeffConst Q a

theorem coeffSum_nonneg : 0 ≤ coeffSum Q :=
  Finset.sum_nonneg fun a _ => coeffConst_nonneg Q a

def taylorConst : ℝ :=
  bumpConst (Q.matchOrder + 1) + basisConst Q.width (Q.matchOrder + 1) * coeffSum Q

theorem taylorConst_nonneg : 0 ≤ taylorConst Q := by
  have := bumpConst_nonneg (Q.matchOrder + 1)
  have := basisConst_nonneg Q.width_positive (Q.matchOrder + 1)
  have := coeffSum_nonneg Q
  unfold taylorConst; positivity

def corrConst : ℝ := 2 * (1 + taylorConst Q) / iScale Q ^ (Q.lowerOrder + 2)

theorem corrConst_nonneg : 0 ≤ corrConst Q := by
  have := taylorConst_nonneg Q; have := iScale_pos Q
  unfold corrConst; positivity

def derConst : ℝ := ∑ k ∈ Finset.range (Q.derivativeOrder + 2),
  (bumpConst k + basisConst Q.width k * (coeffSum Q + corrConst Q))

theorem derConst_term_le {k : ℕ} (hk : k ≤ Q.derivativeOrder + 1) :
    bumpConst k + basisConst Q.width k * (coeffSum Q + corrConst Q) ≤ derConst Q := by
  have hnn : ∀ k, 0 ≤ bumpConst k + basisConst Q.width k * (coeffSum Q + corrConst Q) := by
    intro k
    have := bumpConst_nonneg k; have := basisConst_nonneg Q.width_positive k
    have := coeffSum_nonneg Q; have := corrConst_nonneg Q; positivity
  exact Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_range.mpr (by omega))

theorem derConst_nonneg : 0 ≤ derConst Q :=
  le_trans (by have := bumpConst_nonneg 0; have := basisConst_nonneg Q.width_positive 0
               have := coeffSum_nonneg Q; have := corrConst_nonneg Q; positivity)
    (derConst_term_le Q (Nat.zero_le _))

def devConst : ℝ := bumpConst 1 * Q.width + 2 * (coeffSum Q + corrConst Q)

theorem devConst_nonneg : 0 ≤ devConst Q := by
  have := bumpConst_nonneg 1; have := Q.width_positive; have := coeffSum_nonneg Q
  have := corrConst_nonneg Q; unfold devConst; positivity

theorem room_bounded : ∃ R, ∀ x ∈ closure Q.room.smaller, ‖x‖ ≤ R :=
  Q.room.compact_closure.isBounded.exists_norm_le

def roomBound : ℝ := Classical.choose (room_bounded Q)

theorem roomBound_spec {x : ComplexSpace n} (hx : x ∈ closure Q.room.smaller) :
    ‖x‖ ≤ roomBound Q := Classical.choose_spec (room_bounded Q) x hx

def iRadius : ℝ := min (Q.width / 4) (min (1 / 2) (Q.room.slack / (devConst Q + 1)))

theorem iRadius_pos : 0 < iRadius Q := by
  have := Q.width_positive; have := Q.room.slack_positive; have := devConst_nonneg Q
  unfold iRadius; exact lt_min (by positivity) (lt_min (by norm_num) (by positivity))

theorem iRadius_le_width : iRadius Q ≤ Q.width / 4 := min_le_left _ _

theorem iRadius_le_half : iRadius Q ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)

theorem iRadius_dev : devConst Q * iRadius Q < Q.room.slack := by
  have hs := Q.room.slack_positive
  have hd := devConst_nonneg Q
  have h1 : iRadius Q ≤ Q.room.slack / (devConst Q + 1) :=
    (min_le_right _ _).trans (min_le_right _ _)
  calc devConst Q * iRadius Q ≤ devConst Q * (Q.room.slack / (devConst Q + 1)) :=
        mul_le_mul_of_nonneg_left h1 hd
    _ < Q.room.slack := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith

def iConst : ℝ := coeffSum Q + corrConst Q + derConst Q + |roomBound Q| + Q.room.slack + 1

theorem iConst_pos : 0 < iConst Q := by
  have := coeffSum_nonneg Q; have := corrConst_nonneg Q; have := derConst_nonneg Q
  have := Q.room.slack_positive
  unfold iConst; positivity

end Constants

theorem strip_convex (W : ℝ) : Convex ℝ {w : ℂ | |w.im| < W} := by
  have : {w : ℂ | |w.im| < W} = Complex.imLm ⁻¹' Ioo (-W) W := by
    ext w; simp [abs_lt]
  rw [this]
  exact (convex_Ioo _ _).linear_preimage _

section Datum

variable (Q : OrdinaryInterpolationRequest n b) (D : OrdinaryInterpolationDatum Q) (c₀ : ℝ)

def iCoeff : ℕ → Space n := jetCoeff (iScale Q) c₀ D.jet (D.jet 0 - b)

def iDefect : ComplexSpace n :=
  D.target - iFun D (iScale Q) c₀ (iCoeff Q D c₀) 0 0 (interpolationPoint D)

def iEv : Space n := evenCorr (iScale Q) c₀ D.height Q.lowerOrder (iDefect Q D c₀)

def iOd : Space n := oddCorr (iScale Q) c₀ D.height Q.lowerOrder (iDefect Q D c₀)

def iValue : ℂ → ComplexSpace n := iFun D (iScale Q) c₀ (iCoeff Q D c₀) (iEv Q D c₀) (iOd Q D c₀)

/-- The jet part of the amplitude. -/
def iX : ℝ := c₀ * ‖D.jet 0 - b‖ + positiveJetSize Q.matchOrder D.jet

/-- The target part of the amplitude. -/
def iY : ℝ := (1 + Q.targetError) * |D.height| ^ (Q.errorOrder - Q.lowerOrder - 2)

theorem amplitude_eq : interpolationAmplitude D c₀ = iX Q D c₀ + iY Q D := by
  unfold interpolationAmplitude iX iY; rfl

variable {Q D c₀} (hc₀ : 0 < c₀) (hc₀c : c₀ ≤ iScale Q) (hh : |D.height| < iRadius Q)
  (hamp : interpolationAmplitude D c₀ < iRadius Q)
include hc₀ hc₀c hh hamp

theorem iX_nonneg : 0 ≤ iX Q D c₀ := by
  have := positiveJetSize_nonneg Q.matchOrder D.jet; unfold iX; positivity

theorem iY_nonneg : 0 ≤ iY Q D := by
  have := Q.targetError_nonnegative; unfold iY; positivity

theorem iX_le : iX Q D c₀ ≤ 1 / 2 := by
  have := iY_nonneg hc₀ hc₀c hh hamp
  rw [amplitude_eq] at hamp
  linarith [iRadius_le_half Q]

theorem height_le : |D.height| ≤ 1 / 2 := hh.le.trans (iRadius_le_half Q)

theorem height_lt_width : |D.height| < Q.width := by
  have := Q.width_positive
  linarith [iRadius_le_width Q]

theorem scale_height : |iScale Q * D.height| < π / 2 := by
  rw [abs_mul, abs_of_pos (iScale_pos Q)]
  have := iScale_mul_width Q
  have := mul_le_mul_of_nonneg_left (height_lt_width hc₀ hc₀c hh hamp).le (iScale_pos Q).le
  linarith [Real.pi_pos]

theorem sum_iCoeff_le : ∑ a ∈ Finset.range (Q.matchOrder + 1), ‖iCoeff Q D c₀ a‖ ≤
    coeffSum Q * iX Q D c₀ := by
  rw [coeffSum, Finset.sum_mul]
  exact Finset.sum_le_sum fun a ha => coeffConst_spec Q a hc₀ hc₀c D.jet _
    (by simp at ha; omega)

theorem norm_iDefect_le : ‖iDefect Q D c₀‖ ≤
    (1 + taylorConst Q) * (1 + Q.targetError) * |D.height| ^ Q.errorOrder := by
  have hW := height_lt_width hc₀ hc₀c hh hamp
  have hh1 : |D.height| ≤ 1 := (height_le hc₀ hc₀c hh hamp).trans (by norm_num)
  have hX := iX_le hc₀ hc₀c hh hamp
  have hX0 := iX_nonneg hc₀ hc₀c hh hamp
  have hτ := Q.targetError_nonnegative
  have hT := taylorConst_nonneg Q
  have hpow : |D.height| ^ (Q.matchOrder + 1) ≤ |D.height| ^ Q.errorOrder :=
    pow_le_pow_of_le_one (abs_nonneg _) hh1 Q.matched_remainder
  have hEpow : 0 ≤ |D.height| ^ Q.errorOrder := by positivity
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  set S : ComplexSpace n := fun j => ∑ a ∈ Finset.range (Q.matchOrder + 1),
    (Complex.I * D.height) ^ a / (a ! : ℂ) * (D.jet a j : ℂ)
  have h1 : ‖D.target j - S j‖ ≤ Q.targetError * |D.height| ^ Q.errorOrder :=
    (norm_le_pi_norm (D.target - S) j).trans D.target_error
  have h2 := init_taylor Q D hc₀ hc₀c hW j
  have hsize : iSize Q (iCoeff Q D c₀) 0 0 ≤ coeffSum Q * iX Q D c₀ := by
    unfold iSize; simpa using sum_iCoeff_le hc₀ hc₀c hh hamp
  have h3 : (bumpConst (Q.matchOrder + 1) * c₀ * ‖D.jet 0 - b‖ + basisConst Q.width (Q.matchOrder + 1) *
      iSize Q (iCoeff Q D c₀) 0 0) * |D.height| ^ (Q.matchOrder + 1) / (Q.matchOrder) ! ≤
      taylorConst Q * |D.height| ^ Q.errorOrder := by
    have hfac : (1 : ℝ) ≤ (Q.matchOrder) ! := by exact_mod_cast Nat.factorial_pos _
    have hB : bumpConst (Q.matchOrder + 1) * c₀ * ‖D.jet 0 - b‖ + basisConst Q.width (Q.matchOrder + 1) *
        iSize Q (iCoeff Q D c₀) 0 0 ≤ taylorConst Q := by
      have hc0d : c₀ * ‖D.jet 0 - b‖ ≤ iX Q D c₀ := by
        have := positiveJetSize_nonneg Q.matchOrder D.jet; unfold iX; linarith
      have hb := bumpConst_nonneg (Q.matchOrder + 1)
      have hbc := basisConst_nonneg Q.width_positive (Q.matchOrder + 1)
      have hcs := coeffSum_nonneg Q
      calc _ ≤ bumpConst (Q.matchOrder + 1) * iX Q D c₀ +
            basisConst Q.width (Q.matchOrder + 1) * (coeffSum Q * iX Q D c₀) := by
            rw [mul_assoc]; gcongr
        _ = taylorConst Q * iX Q D c₀ := by unfold taylorConst; ring
        _ ≤ taylorConst Q * 1 := by gcongr; linarith
        _ = taylorConst Q := mul_one _
    have hB0 : 0 ≤ bumpConst (Q.matchOrder + 1) * c₀ * ‖D.jet 0 - b‖ +
        basisConst Q.width (Q.matchOrder + 1) * iSize Q (iCoeff Q D c₀) 0 0 := by
      have := bumpConst_nonneg (Q.matchOrder + 1)
      have := basisConst_nonneg Q.width_positive (Q.matchOrder + 1)
      have := iSize_nonneg Q (iCoeff Q D c₀) 0 0
      positivity
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ taylorConst Q * |D.height| ^ Q.errorOrder := by gcongr
      _ ≤ taylorConst Q * |D.height| ^ Q.errorOrder * (Q.matchOrder) ! :=
          le_mul_of_one_le_right (by positivity) hfac
  have hΔ : iDefect Q D c₀ j = (D.target j - S j) +
      (S j - iFun D (iScale Q) c₀ (iCoeff Q D c₀) 0 0 (interpolationPoint D) j) := by
    simp [iDefect]
  rw [hΔ]
  refine (norm_add_le _ _).trans ?_
  rw [norm_sub_rev (S j)]
  calc _ ≤ Q.targetError * |D.height| ^ Q.errorOrder + taylorConst Q * |D.height| ^ Q.errorOrder :=
        add_le_add h1 (h2.trans h3)
    _ ≤ _ := by
        have : (1 + taylorConst Q) * (1 + Q.targetError) * |D.height| ^ Q.errorOrder -
            (Q.targetError * |D.height| ^ Q.errorOrder + taylorConst Q * |D.height| ^ Q.errorOrder) =
            (1 + taylorConst Q * Q.targetError) * |D.height| ^ Q.errorOrder := by ring
        have : 0 ≤ (1 + taylorConst Q * Q.targetError) * |D.height| ^ Q.errorOrder := by positivity
        linarith

theorem corr_le : ‖iEv Q D c₀‖ + ‖iOd Q D c₀‖ ≤ corrConst Q * iY Q D := by
  have h := norm_corr_le (c₀ := c₀) (iScale_pos Q) (iScale_le_one Q) Q.lowerOrder Q.errorOrder
    Q.error_margin D.height_ne ((height_le hc₀ hc₀c hh hamp).trans (by norm_num))
    (scale_height hc₀ hc₀c hh hamp) (norm_iDefect_le hc₀ hc₀c hh hamp)
  refine h.trans (le_of_eq ?_)
  unfold corrConst iY
  ring_nf

theorem iSize_le : iSize Q (iCoeff Q D c₀) (iEv Q D c₀) (iOd Q D c₀) ≤
    coeffSum Q * iX Q D c₀ + corrConst Q * iY Q D := by
  unfold iSize
  have h1 := sum_iCoeff_le hc₀ hc₀c hh hamp
  have h2 := corr_le hc₀ hc₀c hh hamp
  linarith

theorem iValue_target : iValue Q D c₀ (interpolationPoint D) = D.target := by
  rw [iValue, iEv, iOd, iFun_corrected_point D (iScale_pos Q) _ _ (scale_height hc₀ hc₀c hh hamp)
    D.height_ne, iDefect]
  abel

theorem iValue_range {z : ℂ} (hz : z ∈ interpolationStrip Q.width) :
    iValue Q D c₀ z ∈ Q.room.larger ∧ ‖iValue Q D c₀ z‖ ≤ |roomBound Q| + Q.room.slack := by
  have hW := Q.width_positive
  have hzW : |z.im| < Q.width := hz
  set c := iScale Q
  set u := D.anchor
  set tR := bumpR c₀ (z.re - u)
  have htR0 : 0 ≤ tR := by
    have := Real.tanh_sq_lt_one (c₀ * (z.re - u)); simp only [tR, bumpR]; linarith
  have htR1 : tR ≤ 1 := by
    have := sq_nonneg (Real.tanh (c₀ * (z.re - u))); simp only [tR, bumpR]; linarith
  set p : ComplexSpace n := (1 - tR) • (fun j => (b j : ℂ)) + tR • (fun j => (D.jet 0 j : ℂ))
  have hp : p ∈ Q.room.smaller :=
    Q.room.smaller_convex Q.room.contains_germ D.value_room (by linarith) htR0 (by ring)
  have hpj : ∀ j, p j = (b j : ℂ) + (tR : ℂ) * ((D.jet 0 j - b j : ℝ) : ℂ) := by
    intro j
    simp only [p, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    push_cast; ring
  have hc₀W : c₀ * Q.width ≤ π / 8 :=
    le_trans (mul_le_mul_of_nonneg_right hc₀c hW.le) (iScale_mul_width' Q)
  -- the bump deviation along the vertical segment
  have hbumpdev : ‖bumpC c₀ (z - u) - (tR : ℂ)‖ ≤ bumpConst 1 * c₀ * Q.width := by
    have hS := strip_convex Q.width
    have hdiff : ∀ w ∈ {w : ℂ | |w.im| < Q.width}, DifferentiableAt ℂ (bumpC c₀) w := fun w hw =>
      (bumpC_analyticOnNhd hc₀.le w (by
        show c₀ * |w.im| < π / 2
        have : c₀ * |w.im| ≤ c₀ * Q.width := mul_le_mul_of_nonneg_left (le_of_lt hw) hc₀.le
        linarith [Real.pi_pos])).differentiableAt
    have hbd : ∀ w ∈ {w : ℂ | |w.im| < Q.width}, ‖deriv (bumpC c₀) w‖ ≤ bumpConst 1 * c₀ := by
      intro w hw
      rw [← iteratedDeriv_one]
      exact norm_iteratedDeriv_bumpC_le' hc₀ (hc₀c.trans (iScale_le_one Q)) hc₀W one_ne_zero hw
    have hx : (((z.re - u : ℝ)) : ℂ) ∈ {w : ℂ | |w.im| < Q.width} := by simp [hW]
    have hy : z - (u : ℂ) ∈ {w : ℂ | |w.im| < Q.width} := by simpa using hzW
    have := hS.norm_image_sub_le_of_norm_deriv_le hdiff hbd hx hy
    rw [bumpC_ofReal] at this
    refine this.trans ?_
    have hnorm : ‖z - (u : ℂ) - ((z.re - u : ℝ) : ℂ)‖ = |z.im| := by
      have : z - (u : ℂ) - ((z.re - u : ℝ) : ℂ) = (z.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left hzW.le (mul_nonneg (bumpConst_nonneg 1) hc₀.le)
  have hsize := iSize_le hc₀ hc₀c hh hamp
  have hdist : ‖iValue Q D c₀ z - p‖ ≤ devConst Q * interpolationAmplitude D c₀ := by
    rw [amplitude_eq]
    have hX := iX_nonneg hc₀ hc₀c hh hamp
    have hY := iY_nonneg hc₀ hc₀c hh hamp
    have hcs := coeffSum_nonneg Q
    have hcc := corrConst_nonneg Q
    refine (pi_norm_le_iff_of_nonneg (by have := devConst_nonneg Q; positivity)).2 fun j => ?_
    have hsplit : iValue Q D c₀ z j - p j = (iValue Q D c₀ z j -
        ((b j : ℂ) + bumpC c₀ (z - u) * ((D.jet 0 j - b j : ℝ) : ℂ))) +
        (bumpC c₀ (z - u) - (tR : ℂ)) * ((D.jet 0 j - b j : ℝ) : ℂ) := by
      rw [hpj]; ring
    rw [Pi.sub_apply, hsplit]
    have h1 := norm_iFun_sub_le D hc₀.le hc₀c (iCoeff Q D c₀) (iEv Q D c₀) (iOd Q D c₀) j
      (z := z) (iScale_mul_im_le hzW.le)
    have h1' : ‖bumpC c₀ (z - u)‖ ≤ 2 := norm_bumpC_le hc₀.le (by
      have : c₀ * |(z - (u : ℂ)).im| ≤ c₀ * Q.width := by
        simpa using mul_le_mul_of_nonneg_left hzW.le hc₀.le
      linarith [Real.pi_pos])
    have h2 : ‖(bumpC c₀ (z - u) - (tR : ℂ)) * ((D.jet 0 j - b j : ℝ) : ℂ)‖ ≤
        bumpConst 1 * Q.width * (c₀ * ‖D.jet 0 - b‖) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖bumpC c₀ (z - u) - (tR : ℂ)‖ * |D.jet 0 j - b j|
          ≤ (bumpConst 1 * c₀ * Q.width) * ‖D.jet 0 - b‖ :=
            mul_le_mul hbumpdev (abs_sub_le_norm_offset D j) (abs_nonneg _)
              (by have := bumpConst_nonneg 1; positivity)
        _ = _ := by ring
    have hc0d : c₀ * ‖D.jet 0 - b‖ ≤ iX Q D c₀ := by
      have := positiveJetSize_nonneg Q.matchOrder D.jet; unfold iX; linarith
    have hiS := iSize_nonneg Q (iCoeff Q D c₀) (iEv Q D c₀) (iOd Q D c₀)
    calc _ ≤ ‖bumpC c₀ (z - u)‖ * iSize Q (iCoeff Q D c₀) (iEv Q D c₀) (iOd Q D c₀) +
          bumpConst 1 * Q.width * (c₀ * ‖D.jet 0 - b‖) := (norm_add_le _ _).trans
            (add_le_add h1 h2)
      _ ≤ 2 * (coeffSum Q * iX Q D c₀ + corrConst Q * iY Q D) +
          bumpConst 1 * Q.width * iX Q D c₀ := by
          exact add_le_add (mul_le_mul h1' hsize hiS (by norm_num))
            (mul_le_mul_of_nonneg_left hc0d (mul_nonneg (bumpConst_nonneg 1) hW.le))
      _ ≤ devConst Q * (iX Q D c₀ + iY Q D) := by
          unfold devConst
          nlinarith [mul_nonneg (bumpConst_nonneg 1) hW.le]
  have hlt : ‖iValue Q D c₀ z - p‖ < Q.room.slack := by
    refine hdist.trans_lt ?_
    calc devConst Q * interpolationAmplitude D c₀ ≤ devConst Q * iRadius Q :=
          mul_le_mul_of_nonneg_left hamp.le (devConst_nonneg Q)
      _ < _ := iRadius_dev Q
  refine ⟨Q.room.slack_ball p (subset_closure hp) (by rwa [mem_ball, dist_eq_norm]), ?_⟩
  calc ‖iValue Q D c₀ z‖ = ‖p + (iValue Q D c₀ z - p)‖ := by rw [add_sub_cancel]
    _ ≤ ‖p‖ + ‖iValue Q D c₀ z - p‖ := norm_add_le _ _
    _ ≤ |roomBound Q| + Q.room.slack :=
        add_le_add ((roomBound_spec Q (subset_closure hp)).trans (le_abs_self _)) hlt.le

theorem iValue_deriv_le (j : Fin n) {k : ℕ} (hk : k ≠ 0) (hkN : k ≤ Q.derivativeOrder + 1)
    {z : ℂ} (hz : |z.im| < Q.width) :
    ‖iteratedDeriv k (fun w => iValue Q D c₀ w j) z‖ ≤
      derConst Q * interpolationAmplitude D c₀ := by
  have h := norm_iteratedDeriv_iFun_le D hc₀ hc₀c (iScale_le_one Q) Q.width_positive
    (iScale_mul_width' Q) (iCoeff Q D c₀) (iEv Q D c₀) (iOd Q D c₀) j hk hz
  refine h.trans ?_
  rw [amplitude_eq]
  have hX := iX_nonneg hc₀ hc₀c hh hamp
  have hY := iY_nonneg hc₀ hc₀c hh hamp
  have hc0d : c₀ * ‖D.jet 0 - b‖ ≤ iX Q D c₀ := by
    have := positiveJetSize_nonneg Q.matchOrder D.jet; unfold iX; linarith
  have hb := bumpConst_nonneg k
  have hbc := basisConst_nonneg Q.width_positive k
  have hcs := coeffSum_nonneg Q
  have hcc := corrConst_nonneg Q
  calc _ ≤ bumpConst k * iX Q D c₀ +
        basisConst Q.width k * (coeffSum Q * iX Q D c₀ + corrConst Q * iY Q D) := by
        rw [mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_left hc0d hb)
          (mul_le_mul_of_nonneg_left (iSize_le hc₀ hc₀c hh hamp) hbc)
    _ ≤ (bumpConst k + basisConst Q.width k * (coeffSum Q + corrConst Q)) *
        (iX Q D c₀ + iY Q D) := by nlinarith [mul_nonneg hbc hcs, mul_nonneg hbc hcc]
    _ ≤ derConst Q * (iX Q D c₀ + iY Q D) :=
        mul_le_mul_of_nonneg_right (derConst_term_le Q hkN) (by positivity)

theorem iValue_taylor (j : Fin n) (u v : ℝ)
    (huv : (u : ℂ) + Complex.I * v ∈ interpolationStrip Q.width) :
    ‖iValue Q D c₀ ((u : ℂ) + Complex.I * v) j - realTaylor Q.derivativeOrder
      (fun w => (iRef D (iScale Q) c₀ (iCoeff Q D c₀) (iEv Q D c₀) (iOd Q D c₀) w j : ℂ)) u v‖ ≤
      iConst Q * interpolationAmplitude D c₀ * |v| ^ (Q.derivativeOrder + 1) := by
  have hv : |v| < Q.width := by simpa [interpolationStrip] using huv
  set F : ℂ → ℂ := fun z => iValue Q D c₀ z j
  have hFan : AnalyticOnNhd ℂ F (poleFree (iScale Q)) :=
    iFun_analyticOnNhd D hc₀.le hc₀c _ _ _ j
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (u : ℂ) + (t : ℂ) * (Complex.I * v) ∈ poleFree (iScale Q) := by
    intro t ht
    apply mem_poleFree_of_im
    have : ((u : ℂ) + (t : ℂ) * (Complex.I * v)).im = t * v := by simp
    rw [this, abs_mul, abs_of_nonneg ht.1]
    nlinarith [ht.2, abs_nonneg v]
  have hT := norm_taylor_segment_le (poleFree_open _) hFan hseg Q.derivativeOrder
    (B := derConst Q * interpolationAmplitude D c₀) (fun t ht => by
      apply iValue_deriv_le hc₀ hc₀c hh hamp j (by omega) le_rfl
      have : ((u : ℂ) + (t : ℂ) * (Complex.I * v)).im = t * v := by simp
      rw [this, abs_mul, abs_of_nonneg ht.1]
      nlinarith [ht.2, abs_nonneg v])
  have hsum : realTaylor Q.derivativeOrder
      (fun w => (iRef D (iScale Q) c₀ (iCoeff Q D c₀) (iEv Q D c₀) (iOd Q D c₀) w j : ℂ)) u v =
      ∑ k ∈ Finset.range (Q.derivativeOrder + 1), (Complex.I * v) ^ k / (k ! : ℂ) *
        iteratedDeriv k F u := by
    unfold realTaylor
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    have h1 := realJet_restrict (poleFree_open _) hFan k (x := u)
      (by show iScale Q * |(u : ℂ).im| < π / 2; simp [Real.pi_pos])
    rw [← h1]
    congr 1
    funext s
    simp only [F, iValue, iFun_ofReal]
  rw [hsum]
  refine hT.trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hfac : (1 : ℝ) ≤ (Q.derivativeOrder) ! := by exact_mod_cast Nat.factorial_pos _
  have hamp0 : 0 ≤ interpolationAmplitude D c₀ := by
    rw [amplitude_eq]; have := iX_nonneg hc₀ hc₀c hh hamp; have := iY_nonneg hc₀ hc₀c hh hamp
    positivity
  have hD0 := derConst_nonneg Q
  have hDC : derConst Q ≤ iConst Q := by
    have := coeffSum_nonneg Q; have := corrConst_nonneg Q; have := Q.room.slack_positive
    unfold iConst; linarith [abs_nonneg (roomBound Q)]
  rw [div_le_iff₀ (by positivity)]
  calc derConst Q * interpolationAmplitude D c₀ * |v| ^ (Q.derivativeOrder + 1)
      ≤ iConst Q * interpolationAmplitude D c₀ * |v| ^ (Q.derivativeOrder + 1) := by gcongr
    _ ≤ iConst Q * interpolationAmplitude D c₀ * |v| ^ (Q.derivativeOrder + 1) *
        (Q.derivativeOrder) ! := le_mul_of_one_le_right (by
          have := iConst_pos Q; positivity) hfac

end Datum

end Hilbert16.ImplicitRoots

namespace Hilbert16.ImplicitRoots

open Complex Set Filter Metric
open scoped Topology Real Nat
open Hilbert16.Blueprint

variable {n : ℕ} {b : Space n}

/-- The constructed interpolant for one datum and bump scale. -/
def iInterpolant (Q : OrdinaryInterpolationRequest n b) (D : OrdinaryInterpolationDatum Q)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₀c : c₀ ≤ iScale Q) (hh : |D.height| < iRadius Q)
    (hamp : interpolationAmplitude D c₀ < iRadius Q) :
    LowerJetInterpolant Q D (iScale Q) c₀ (iConst Q) where
  coefficient := iCoeff Q D c₀
  evenCorrection := iEv Q D c₀
  oddCorrection := iOd Q D c₀
  initial_match := fun a ha j => by
    have hf : (fun u : ℝ => interpolationInitial D (iScale Q) c₀ (iCoeff Q D c₀) (u : ℂ) j) =
        fun u => (iRef D (iScale Q) c₀ (iCoeff Q D c₀) 0 0 u j : ℂ) := by
      funext u; rw [← iFun_zero, iFun_ofReal]
    rw [hf, realJet_ofReal]
    simp only
    exact congrArg (fun x : ℝ => (x : ℂ))
      (iteratedDeriv_iRef_anchor D (iScale_pos Q) c₀ 0 0 j ha (Or.inr rfl) (Or.inr rfl))
  coefficient_bound := fun a _ ha => by
    refine (coeffConst_spec Q a hc₀ hc₀c D.jet _ ha).trans ?_
    have hX : 0 ≤ c₀ * ‖D.jet 0 - b‖ + positiveJetSize Q.matchOrder D.jet := by
      have := positiveJetSize_nonneg Q.matchOrder D.jet; positivity
    have h1 : coeffConst Q a ≤ coeffSum Q :=
      Finset.single_le_sum (fun i _ => coeffConst_nonneg Q i) (Finset.mem_range.mpr (by omega))
    have h2 : coeffSum Q ≤ iConst Q := by
      have := corrConst_nonneg Q; have := derConst_nonneg Q; have := Q.room.slack_positive
      unfold iConst; linarith [abs_nonneg (roomBound Q)]
    exact mul_le_mul_of_nonneg_right (h1.trans h2) hX
  correction_bound := by
    refine (corr_le hc₀ hc₀c hh hamp).trans ?_
    have h2 : corrConst Q ≤ iConst Q := by
      have := coeffSum_nonneg Q; have := derConst_nonneg Q; have := Q.room.slack_positive
      unfold iConst; linarith [abs_nonneg (roomBound Q)]
    have hY := iY_nonneg hc₀ hc₀c hh hamp
    unfold iY at hY ⊢
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 hY
  test := {
    domain := interpolationStrip Q.width
    domain_open := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    value := iValue Q D c₀
    holomorphic := fun z hz => by
      have : iValue Q D c₀ = fun z => fun j => iValue Q D c₀ z j := rfl
      rw [this]
      exact analyticAt_pi_iff.2 fun j =>
        iFun_analyticAt D hc₀.le hc₀c _ _ _ j (mem_poleFree_of_im hz)
    real_symmetric := fun z _ _ => by
      simp only [iValue, Complex.star_def]
      exact iFun_conj D _ _ _ _ _ z
    start := D.anchor - Q.backstep
    halfWidth := Q.width
    halfWidth_positive := Q.width_positive
    forward_domain := fun z _ hz => hz
    real_reference := iRef D (iScale Q) c₀ (iCoeff Q D c₀) (iEv Q D c₀) (iOd Q D c₀)
    real_agreement := fun u _ => iFun_ofReal D _ _ _ _ _ u
    return_to_germ := iFun_return D hc₀ hc₀c Q.width_positive (iScale_mul_width' Q) _ _ _
    slow_jets := fun j a ha _ =>
      iFun_slow_jets D hc₀ hc₀c Q.width_positive (iScale_mul_width' Q) _ _ _ j ha }
  domain := rfl
  start := rfl
  width := rfl
  formula := fun _ _ => rfl
  target := iValue_target hc₀ hc₀c hh hamp
  lower_jets := fun a ha j => by
    show realJet a (fun u => (iRef D (iScale Q) c₀ (iCoeff Q D c₀) (iEv Q D c₀) (iOd Q D c₀) u j : ℂ))
      D.anchor = _
    rw [realJet_ofReal]
    simp only
    have hlm : Q.lowerOrder ≤ Q.matchOrder := by
      have := Q.error_margin; have := Q.matched_remainder; omega
    obtain ⟨he, -, ho, -⟩ := interpolation_correction_degrees Q.lowerOrder
    exact congrArg (fun x : ℝ => (x : ℂ))
      (iteratedDeriv_iRef_anchor D (iScale_pos Q) c₀ (iEv Q D c₀) (iOd Q D c₀) j (ha.trans hlm)
        (Or.inl (by omega)) (Or.inl (by omega)))
  ordinary_range := fun z hz => (iValue_range hc₀ hc₀c hh hamp hz).1
  value_bound := fun z hz => by
    refine (iValue_range hc₀ hc₀c hh hamp hz).2.trans ?_
    have := coeffSum_nonneg Q; have := corrConst_nonneg Q; have := derConst_nonneg Q
    unfold iConst; linarith
  derivative_bound := fun a ha haN j z hz => by
    show ‖complexPathJet a (fun w => iValue Q D c₀ w j) z‖ ≤ _
    have hcp : complexPathJet a (fun w => iValue Q D c₀ w j) =
        iteratedDeriv a (fun w => iValue Q D c₀ w j) := by
      rw [iteratedDeriv_eq_iterate]; rfl
    rw [hcp]
    refine (iValue_deriv_le hc₀ hc₀c hh hamp j (by omega) haN hz).trans ?_
    have hamp0 : 0 ≤ interpolationAmplitude D c₀ := by
      rw [amplitude_eq]; have := iX_nonneg hc₀ hc₀c hh hamp; have := iY_nonneg hc₀ hc₀c hh hamp
      positivity
    have : derConst Q ≤ iConst Q := by
      have := coeffSum_nonneg Q; have := corrConst_nonneg Q; have := Q.room.slack_positive
      unfold iConst; linarith [abs_nonneg (roomBound Q)]
    exact mul_le_mul_of_nonneg_right this hamp0
  taylor_error := fun j u v huv => iValue_taylor hc₀ hc₀c hh hamp j u v huv

end Hilbert16.ImplicitRoots

namespace Hilbert16.Blueprint.Packages

open Hilbert16.ImplicitRoots

theorem ordinary_fixed_jet_interpolation_proof {n : ℕ} {b : Space n}
    (Q : OrdinaryInterpolationRequest n b) : Nonempty (OrdinaryInterpolationScheme Q) :=
  ⟨{ scale := iScale Q
     scale_positive := iScale_pos Q
     pole_margin := by
       have := iScale_mul_width Q
       nlinarith [Real.pi_pos]
     radius := iRadius Q
     radius_positive := iRadius_pos Q
     radius_small := by
       have := iRadius_le_width Q; have := iRadius_le_half Q; have := Q.width_positive
       exact lt_min (by linarith) (by linarith)
     constant := iConst Q
     constant_positive := iConst_pos Q
     interpolate := fun D _ hc₀ hc₀c hh hamp => iInterpolant Q D hc₀ hc₀c hh hamp }⟩

#print axioms Hilbert16.Blueprint.Packages.ordinary_fixed_jet_interpolation_proof

end Hilbert16.Blueprint.Packages
