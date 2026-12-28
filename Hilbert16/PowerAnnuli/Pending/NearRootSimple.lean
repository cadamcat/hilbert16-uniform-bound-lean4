import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.ZeroNozero.LogPath
import Hilbert16.PowerAnnuli.NearRootBase
import Hilbert16.PowerAnnuli.NearRootData
import Hilbert16.PowerAnnuli.Pending.FactorNearOne
import Hilbert16.PowerAnnuli.Pending.NearRootArgAnalytic
import Hilbert16.PowerAnnuli.Pending.NearRootProfileBound
import Hilbert16.PowerAnnuli.Pending.NearRootStateBound
import Hilbert16.PowerAnnuli.Pending.RealRootNearOne
import Hilbert16.PowerAnnuli.UnitDefinable
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.L3Cell
import Hilbert16.TerminalAnnuli.MixedField
/-!
# The simple root of the near-root box

For every profile vector near the realized one, the box factor
`G(Y, z) = F(ω, (Y + χ') z^β, 0) - z` has a real root within `ε'/2` of one
with derivative of absolute value at least one half; at the realized profiles
the actual state lies within `ε'` of it.
Source: 10-terminal.tex:196-252, 404-416.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (argOrdC argProfC)
open Hilbert16.ScalarSubdivision

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

private theorem nearRoot_cpow_norm_le_exp (ζ : ℂ) (b B : ℝ)
    (hζ : ζ ∈ ball (1 : ℂ) (1 / 4)) (hb : |b| ≤ B) :
    ‖ζ ^ (b : ℂ)‖ ≤ Real.exp B := by
  have hdist : ‖ζ - 1‖ < 1 / 4 := by
    simpa [mem_ball, dist_eq_norm] using hζ
  have hlo : (3 / 4 : ℝ) ≤ ‖ζ‖ := by
    have h := norm_sub_norm_le (1 : ℂ) ζ
    rw [norm_one, norm_sub_rev] at h
    linarith
  have hhi : ‖ζ‖ ≤ (4 / 3 : ℝ) := by
    have h := norm_le_norm_add_norm_sub' ζ (1 : ℂ)
    rw [norm_one] at h
    linarith
  have hζpos : 0 < ‖ζ‖ := by linarith
  have hinv : ‖ζ‖⁻¹ ≤ (4 / 3 : ℝ) := by
    rw [← one_div]
    rw [div_le_iff₀ hζpos]
    norm_num
    nlinarith
  have hE : (4 / 3 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    norm_num at h ⊢
    linarith
  have hpow (t : ℝ) (ht : 0 ≤ t) :
      (4 / 3 : ℝ) ^ t ≤ Real.exp t := by
    calc
      (4 / 3 : ℝ) ^ t ≤ (Real.exp 1) ^ t :=
        Real.rpow_le_rpow (by norm_num) hE ht
      _ = Real.exp t := Real.exp_one_rpow t
  have hbase : ‖ζ‖ ^ b ≤ (4 / 3 : ℝ) ^ |b| := by
    by_cases hb0 : 0 ≤ b
    · rw [abs_of_nonneg hb0]
      by_cases hle : ‖ζ‖ ≤ 1
      · calc
          ‖ζ‖ ^ b ≤ 1 ^ b := Real.rpow_le_rpow (norm_nonneg _) hle hb0
          _ = 1 := by simp
          _ ≤ (4 / 3 : ℝ) ^ b := by
            calc
              1 = (1 : ℝ) ^ b := by simp
              _ ≤ (4 / 3 : ℝ) ^ b :=
                Real.rpow_le_rpow (by norm_num) (by norm_num) hb0
      · exact Real.rpow_le_rpow (norm_nonneg _) hhi hb0
    · have hneg : b < 0 := lt_of_not_ge hb0
      have hrewrite : ‖ζ‖ ^ b = (‖ζ‖⁻¹) ^ (-b) := by
        calc
          ‖ζ‖ ^ b = ‖ζ‖ ^ (-(-b)) := by congr 1 <;> ring
          _ = (‖ζ‖⁻¹) ^ (-b) := Real.rpow_neg_eq_inv_rpow ‖ζ‖ (-b)
      calc
        ‖ζ‖ ^ b = (‖ζ‖⁻¹) ^ (-b) := hrewrite
        _ ≤ (4 / 3 : ℝ) ^ (-b) :=
          Real.rpow_le_rpow (inv_nonneg.mpr (le_of_lt hζpos)) hinv
            (le_of_lt (neg_pos.mpr hneg))
        _ = (4 / 3 : ℝ) ^ |b| := by rw [abs_of_neg hneg]
  calc
    ‖ζ ^ (b : ℂ)‖ = ‖ζ‖ ^ b := by rw [Complex.norm_cpow_real]
    _ ≤ (4 / 3 : ℝ) ^ |b| := hbase
    _ ≤ Real.exp |b| := hpow |b| (abs_nonneg _)
    _ ≤ Real.exp B := Real.exp_le_exp.mpr hb

/- Proof sketch. Write `K := N.factor.field.bound ≤ F.analyticBound`,
`r_N := N.factor.radius ≥ F.room`, `B := nrExp F` (so `|β_j| ≤ B` by
`abs_le_nrExp F (hfit.1.2 j)`), `χ'(p) := fun j => if nrRate N j = 0 then nrCoef N j p else 0`.
Root selection: `root p Y := if h : ∃ t : ℝ, |t - 1| ≤ ε'/2 ∧ fac.value p Y t = 0 ∧
1/2 ≤ |deriv (fac.value p Y) t| then Classical.choose h else 1`; every property
below then follows from the existence of such a `t`.
Existence for `x ∈ Q.region` and `Y` with `‖Y‖ < 2 ε e^B + ϱ`, where
`ϱ := ε' * F.room / (16 * (F.analyticBound + 1) * Real.exp B)` is the radius of the
profile room: put `g ζ := N.factor.field.value (Fin.append (Fin.append
((s₀⁻¹ : ℂ) • complexify (s₀ • N.factor.ordinary p)) (fun j => ((Y j + χ' p j : ℝ) : ℂ) *
ζ ^ ((β_j : ℝ) : ℂ))) 0)`; then `fac.value p Y t = (g t).re - t` for every real `t`
(unfold `ScalarFactor.value`, `realValue`, `nearRootField`, `nearRootValue`,
`nearRootArg`; `funext`), so the derivatives agree. The first block equals
`complexify (ordinary p)` (`s₀ ≠ 0`). For `‖ζ - 1‖ < 1/4`, `V ζ := (Y + χ') ζ^β`
has `‖V ζ‖ ≤ (‖Y‖ + ‖χ'‖) e^B` (`‖ζ^β‖ = ‖ζ‖^β ≤ (4/3)^{|β|} ≤ e^B`), with
`‖χ'‖ < ε e^B` (`nearRoot_profile_bound` with `ρ₀ ≤ 1`); `hsmall` and the choice of
`ϱ` give `‖V ζ‖ < r_N` and `η := K (3 ε e^B + ϱ) e^B / F.room ≤ ε'/8 ≤ 1/64`, and
`factor_near_one` gives `‖g ζ - 1‖ ≤ K ‖V ζ‖ / r_N ≤ η`. `g` is analytic on the disk
(composition of the factor field, analytic on its domain, which contains the
points by `N.room`, with `AnalyticAt.cpow`) and real on the real axis
(`N.factor.field.real_values`, `Complex.ofReal_cpow`). `real_root_near_one`
gives the root `t` with `|t - 1| ≤ 2η ≤ ε'/4`.
Realized profiles: `‖X‖ < ε e^B` by `nearRoot_profile_bound` (each entry is the
diagonal monomial or `0`); `Y = 0` is covered too. Closeness of the state:
`|z - 1| ≤ 2ρ₀ ≤ ε'/4` (`nearRoot_state_bound`, `nearRootPiece_coordinate`) and
`|root - 1| ≤ ε'/2`, so `|z - root| < ε'` (strict since `2ρ₀ < ε'/2`). Profile room:
radius `ϱ`; `‖Y - X‖ < ϱ` gives `‖Y‖ < ε e^B + ϱ`. -/
theorem nearRoot_simple (F : TerminalAnalyticFrame) (N : AnnulusData P ε) (hfit : N.FitsFrame F)
    (hc : N.clockPower = 1) (hm : N.statePower = 0) (hA : AmplitudeDefinable N)
    {ρ₀ ε' : ℝ} (hρ₀ : 0 < ρ₀) (hρ₀1 : ρ₀ ≤ 1) (hρε : 8 * ρ₀ ≤ ε') (hε' : ε' ≤ 1 / 16)
    (hε0 : 0 < ε)
    (hsmall : 64 * (F.analyticBound + 1) * Real.exp (2 * nrExp F) * ε ≤ ε' * F.room)
    {s₀ : ℝ} (hs₀ : 0 < s₀) (c : ComplexSpace N.factor.ordinaryCount) (R : ℝ) (hR : 0 < R)
    (hroom : ball (nearRootCenter N s₀ c) (2 * R) ⊆ nearRootDomain N s₀) :
    ∃ root : Space a → Space N.profiles.count → ℝ,
      (∀ x ∈ (nearRootPiece N ρ₀ hA).region,
        let p := fun j : Fin a => x (Fin.castAdd 2 j)
        let X := (nearRootProfiles N).value p ((nearRootPiece N ρ₀ hA).coordinate x).1 1
        (nearRootFactor N s₀ c R hR hroom).value p X (root p X) = 0 ∧
        1 / 2 ≤ |deriv ((nearRootFactor N s₀ c R hR hroom).value p X) (root p X)| ∧
        |((nearRootPiece N ρ₀ hA).coordinate x).2 - root p X| < ε' ∧
        (nearRootFactor N s₀ c R hR hroom).value p 0 (root p 0) = 0 ∧
        1 / 2 ≤ |deriv ((nearRootFactor N s₀ c R hR hroom).value p 0) (root p 0)|) ∧
      ScalarRootProfileRoom (nearRootPiece N ρ₀ hA) (nearRootProfiles N)
        (nearRootFactor N s₀ c R hR hroom) root (1 / 2) := by
  classical
  let Q := nearRootPiece N ρ₀ hA
  let fac := nearRootFactor N s₀ c R hR hroom
  let B := nrExp F
  let ϱ := ε' * F.room / (16 * (F.analyticBound + 1) * Real.exp B)
  let Good : Space a → Space N.profiles.count → Prop := fun p Y =>
    ∃ t : ℝ, |t - 1| ≤ ε' / 2 ∧ fac.value p Y t = 0 ∧
      1 / 2 ≤ |deriv (fac.value p Y) t|
  let root : Space a → Space N.profiles.count → ℝ := fun p Y =>
    if h : Good p Y then Classical.choose h else 1
  have hB : ∀ j, |(N.profiles.statePower j : ℝ)| ≤ B := by
    intro j
    exact abs_le_nrExp F (hfit.1.2 j)
  have hϱpos : 0 < ϱ := by
    have he' : 0 < ε' := by linarith [hρ₀, hρε]
    have hA : 0 < F.analyticBound + 1 := by linarith [F.analyticBound_positive]
    dsimp [ϱ]
    exact div_pos (mul_pos he' F.room_positive)
      (mul_pos (mul_pos (by norm_num) hA) (Real.exp_pos _))
  have hεexp : 0 < ε * Real.exp B := mul_pos hε0 (Real.exp_pos _)
  have hroot_exists : ∀ x ∈ Q.region, ∀ Y : Space N.profiles.count,
      ‖Y‖ < 2 * ε * Real.exp B + ϱ →
      Good (fun j : Fin a => x (Fin.castAdd 2 j)) Y := by
    intro x hx Y hY
    let p : Space a := fun j : Fin a => x (Fin.castAdd 2 j)
    let χ : Space N.profiles.count := fun j =>
      if nrRate N j = 0 then nrCoef N j p else 0
    have hxQ : x ∈ P.region ∩ nearRootSet N ρ₀ := by
      change x ∈ (nearRootPiece N ρ₀ hA).region at hx
      simpa only [nearRootPiece_region] using hx
    have hxP : x ∈ P.region := hxQ.1
    have hχj : ∀ j, |χ j| < ε * Real.exp B := by
      intro j
      by_cases hj : nrRate N j = 0
      · have h := nearRoot_profile_bound N hρ₀1 hB x hxQ j
        simpa [χ, hj, Real.rpow_zero] using h
      · simpa [χ, hj] using hεexp
    have hχnorm : ‖χ‖ < ε * Real.exp B := by
      rw [pi_norm_lt_iff hεexp]
      intro j
      simpa [Real.norm_eq_abs] using hχj j
    let w : ℂ → ComplexSpace (nrOrdCount N + N.profiles.count + 1) := fun ζ =>
      Fin.append (Fin.append (complexify (nearRootOrdinary N s₀ p)) (complexify Y))
        (fun _ : Fin 1 => ζ)
    let g : ℂ → ℂ := fun ζ => N.factor.field.value (nearRootArg N s₀ (w ζ))
    have hlast (ζ : ℂ) : w ζ (Fin.last _) = ζ := by
      change Fin.append (Fin.append (complexify (nearRootOrdinary N s₀ p)) (complexify Y))
        (fun _ : Fin 1 => ζ) (Fin.last (nrOrdCount N + N.profiles.count)) = ζ
      rw [Fin.append_right_eq_snoc]
      exact Fin.snoc_last _ _
    let η : ℝ := F.analyticBound * ε' / (8 * (F.analyticBound + 1))
    have hApos : 0 < F.analyticBound := F.analyticBound_positive
    have hA1pos : 0 < F.analyticBound + 1 := by linarith
    have he' : 0 < ε' := by linarith [hρ₀, hρε]
    have hfrac : F.analyticBound / (F.analyticBound + 1) ≤ 1 := by
      rw [div_le_iff₀ hA1pos]
      nlinarith
    have hηeq : η = (F.analyticBound / (F.analyticBound + 1)) * (ε' / 8) := by
      dsimp [η]
      field_simp [ne_of_gt hA1pos]
    have hηle : η ≤ ε' / 8 := by
      rw [hηeq]
      have hε8 : 0 ≤ ε' / 8 := by positivity
      simpa using mul_le_mul_of_nonneg_right hfrac hε8
    have hη0 : 0 ≤ η := by
      dsimp [η]
      positivity
    have hη : η ≤ 1 / 64 := by
      calc
        η ≤ ε' / 8 := hηle
        _ ≤ 1 / 128 := by nlinarith [hε']
        _ ≤ 1 / 64 := by norm_num
    have hM0 : (3 * ε * Real.exp B + ϱ) * Real.exp B ≤
        ε' * F.room / (8 * (F.analyticBound + 1)) := by
      have hs := hsmall
      rw [show 2 * nrExp F = nrExp F + nrExp F by ring, Real.exp_add] at hs
      have hsmall' : 64 * (F.analyticBound + 1) * (Real.exp B) ^ 2 * ε ≤
          ε' * F.room := by
        nlinarith [hs]
      have hterm : 3 * ε * (Real.exp B) ^ 2 ≤
          3 * ε' * F.room / (64 * (F.analyticBound + 1)) := by
        apply (le_div_iff₀ (by positivity : 0 < 64 * (F.analyticBound + 1))).2
        nlinarith [hsmall']
      have hρE : ϱ * Real.exp B =
          ε' * F.room / (16 * (F.analyticBound + 1)) := by
        dsimp [ϱ]
        field_simp [ne_of_gt (Real.exp_pos B), ne_of_gt hA1pos]
      calc
        (3 * ε * Real.exp B + ϱ) * Real.exp B =
            3 * ε * (Real.exp B) ^ 2 + ϱ * Real.exp B := by ring
        _ ≤ 3 * ε' * F.room / (64 * (F.analyticBound + 1)) +
              ε' * F.room / (16 * (F.analyticBound + 1)) := by
          rw [hρE]
          exact add_le_add hterm le_rfl
        _ ≤ ε' * F.room / (8 * (F.analyticBound + 1)) := by
          have hnum : 0 ≤ ε' * F.room := mul_nonneg he'.le F.room_positive.le
          have hden : 0 < 64 * (F.analyticBound + 1) := by positivity
          have hratio :
              3 * ε' * F.room / (64 * (F.analyticBound + 1)) +
                ε' * F.room / (16 * (F.analyticBound + 1)) =
              7 * ε' * F.room / (64 * (F.analyticBound + 1)) := by
            field_simp [ne_of_gt hA1pos]
            ring
          rw [hratio]
          field_simp [ne_of_gt hA1pos]
          nlinarith
    have hprofileRoom : ε' * F.room / (8 * (F.analyticBound + 1)) < F.room := by
      have hden : 8 ≤ 8 * (F.analyticBound + 1) := by nlinarith [hApos]
      have hfrac' : ε' / (8 * (F.analyticBound + 1)) ≤ ε' / 8 :=
        div_le_div_of_nonneg_left he'.le (by norm_num) hden
      calc
        ε' * F.room / (8 * (F.analyticBound + 1)) =
            F.room * (ε' / (8 * (F.analyticBound + 1))) := by ring
        _ ≤ F.room * (ε' / 8) :=
          mul_le_mul_of_nonneg_left hfrac' F.room_positive.le
        _ < F.room := by
          calc
            F.room * (ε' / 8) = (ε' / 8) * F.room := by ring
            _ < 1 * F.room := mul_lt_mul_of_pos_right (by nlinarith [hε']) F.room_positive
            _ = F.room := by ring
    have hVbound : ∀ ζ ∈ ball (1 : ℂ) (1 / 4),
        ‖(fun j => ((Y j + χ j : ℝ) : ℂ) *
          ζ ^ (((N.profiles.statePower j : ℝ) : ℂ)))‖ <
          (3 * ε * Real.exp B + ϱ) * Real.exp B := by
      intro ζ hζ
      let V : ComplexSpace N.profiles.count := fun j =>
        ((Y j + χ j : ℝ) : ℂ) * ζ ^ (((N.profiles.statePower j : ℝ) : ℂ))
      have hMnonneg : 0 ≤ (‖Y‖ + ‖χ‖) * Real.exp B := by positivity
      have hVj : ∀ j, ‖V j‖ ≤ (‖Y‖ + ‖χ‖) * Real.exp B := by
        intro j
        have hcoeff : ‖((Y j + χ j : ℝ) : ℂ)‖ ≤ ‖Y‖ + ‖χ‖ := by
          calc
            ‖((Y j + χ j : ℝ) : ℂ)‖ = ‖(Y j : ℂ) + (χ j : ℂ)‖ := by
              rw [Complex.ofReal_add]
            _ ≤ ‖(Y j : ℂ)‖ + ‖(χ j : ℂ)‖ := norm_add_le _ _
            _ ≤ ‖Y‖ + ‖χ‖ := add_le_add
              (by simpa [Real.norm_eq_abs] using norm_le_pi_norm Y j)
              (by simpa [Real.norm_eq_abs] using norm_le_pi_norm χ j)
        calc
          ‖V j‖ = ‖((Y j + χ j : ℝ) : ℂ)‖ *
              ‖ζ ^ (((N.profiles.statePower j : ℝ) : ℂ))‖ := norm_mul _ _
          _ ≤ (‖Y‖ + ‖χ‖) * Real.exp B := by
            calc
              ‖((Y j + χ j : ℝ) : ℂ)‖ *
                  ‖ζ ^ (((N.profiles.statePower j : ℝ) : ℂ))‖ ≤
                  ‖((Y j + χ j : ℝ) : ℂ)‖ * Real.exp B :=
                    mul_le_mul_of_nonneg_left
                      (nearRoot_cpow_norm_le_exp ζ _ B hζ (hB j)) (norm_nonneg _)
              _ ≤ (‖Y‖ + ‖χ‖) * Real.exp B :=
                    mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos B).le
      have hVnorm : ‖V‖ ≤ (‖Y‖ + ‖χ‖) * Real.exp B :=
        (pi_norm_le_iff_of_nonneg hMnonneg).2 hVj
      have hsum : ‖Y‖ + ‖χ‖ < 3 * ε * Real.exp B + ϱ := by
        linarith [hY, hχnorm]
      have hstrict : (‖Y‖ + ‖χ‖) * Real.exp B <
          (3 * ε * Real.exp B + ϱ) * Real.exp B :=
        mul_lt_mul_of_pos_right hsum (Real.exp_pos B)
      change ‖V‖ < (3 * ε * Real.exp B + ϱ) * Real.exp B
      exact lt_of_le_of_lt hVnorm hstrict
    have hargEq (ζ : ℂ) :
        nearRootArg N s₀ (w ζ) =
          Fin.append (Fin.append (complexify (N.factor.ordinary p))
            (fun j => ((Y j + χ j : ℝ) : ℂ) *
              ζ ^ (((N.profiles.statePower j : ℝ) : ℂ)))
            ) (fun _ : Fin 1 => (0 : ℂ)) := by
      ext i
      refine Fin.addCases (m := N.factor.ordinaryCount + N.profiles.count) (n := 1)
        (fun i => ?_) (fun i => ?_) i
      · refine Fin.addCases (m := N.factor.ordinaryCount) (n := N.profiles.count)
          (fun i => ?_) (fun j => ?_) i
        · simp [nearRootArg, w, nearRootOrdinary, nearRootFactor, fac, argOrdC,
            complexify, nrOrdCount, Fin.append_left, Fin.append_right] <;>
            field_simp [Complex.ofReal_ne_zero.mpr hs₀.ne']
        · have hprof : argProfC (w ζ) j = (Y j : ℂ) := by
            simp [argProfC, w, Fin.append_left, Fin.append_right, complexify]
          have htail : argOrdC (w ζ) (Fin.natAdd N.factor.ordinaryCount j) =
              (χ j : ℂ) := by
            simp [argOrdC, w, nearRootOrdinary, nearRootFactor, fac, χ,
              Fin.append_left, Fin.append_right, complexify]
          simp only [nearRootArg, Fin.append_left, Fin.append_right]
          rw [hprof, htail, hlast, Complex.ofReal_add]
      ·
        have hi : i = Fin.last 0 := Subsingleton.elim _ _
        subst i
        simp [nearRootArg, w, nearRootOrdinary, nearRootFactor, fac, argOrdC,
          argProfC, complexify, nrOrdCount, Fin.append_left, Fin.append_right]
    have hdomain : ∀ ζ ∈ ball (1 : ℂ) (1 / 4),
        nearRootArg N s₀ (w ζ) ∈ N.factor.field.domain := by
      intro ζ hζ
      have hV := hVbound ζ hζ
      let V : ComplexSpace N.profiles.count := fun j =>
        ((Y j + χ j : ℝ) : ℂ) * ζ ^ (((N.profiles.statePower j : ℝ) : ℂ))
      have hVroom : ‖V‖ < N.factor.radius := by
        have hM := hM0
        dsimp [V] at hV
        calc
          ‖V‖ < (3 * ε * Real.exp B + ϱ) * Real.exp B := by simpa [V] using hV
          _ ≤ ε' * F.room / (8 * (F.analyticBound + 1)) := hM
          _ < F.room := hprofileRoom
          _ ≤ N.factor.radius := hfit.2.1.2.2
      have hnorm :
          dist (Fin.append (Fin.append (complexify (N.factor.ordinary p)) V)
            (fun _ : Fin 1 => (0 : ℂ)))
            (cellCenter (r := N.profiles.count) (N.factor.ordinary p)) ≤ ‖V‖ := by
        rw [dist_eq_norm]
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg V)]
        intro i
        refine Fin.addCases (m := N.factor.ordinaryCount + N.profiles.count) (n := 1)
          (fun i => ?_) (fun i => ?_) i
        · refine Fin.addCases (m := N.factor.ordinaryCount) (n := N.profiles.count)
            (fun j => ?_) (fun j => ?_) i
          · simp [cellCenter, complexify, Fin.append_left, Fin.append_right]
          · simpa [cellCenter, complexify, Fin.append_left, Fin.append_right] using
              (norm_le_pi_norm V j)
        ·
          have hi : i = Fin.last 0 := Subsingleton.elim _ _
          subst i
          simp [cellCenter, complexify, Fin.append_left, Fin.append_right]
      apply N.room x hxP
      rw [hargEq ζ]
      rw [Metric.mem_ball]
      exact lt_of_le_of_lt hnorm (lt_trans hVroom (by linarith [N.factor.radius_positive]))
    have hψanalytic (ζ : ℂ) : AnalyticAt ℂ w ζ := by
      apply analyticAt_pi_iff.mpr
      intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · have hcoord : (fun z : ℂ => w z (Fin.last _)) = fun z => z := by
          funext z
          exact hlast z
        rw [hcoord]
        exact analyticAt_id
      · have hcoord :
            (fun z : ℂ => w z (Fin.castSucc i)) =
              fun _ : ℂ => Fin.append (complexify (nearRootOrdinary N s₀ p))
                (complexify Y) i := by
          funext z
          change Fin.append
              (Fin.append (complexify (nearRootOrdinary N s₀ p)) (complexify Y))
              (fun _ : Fin 1 => z) (Fin.castAdd 1 i) =
            Fin.append (complexify (nearRootOrdinary N s₀ p)) (complexify Y) i
          rw [Fin.append_left]
        rw [hcoord]
        exact analyticAt_const
    have hganalytic : AnalyticOnNhd ℂ g (ball (1 : ℂ) (1 / 4)) := by
      intro ζ hζ
      have hstate : (w ζ) (Fin.last _) ∈ ball (1 : ℂ) (1 / 2) := by
        have hζ' : dist ζ 1 < 1 / 2 := lt_trans (by simpa [mem_ball] using hζ) (by norm_num)
        rw [hlast]
        exact Metric.mem_ball.mpr hζ'
      have hw : w ζ ∈ nearRootDomain N s₀ := ⟨hstate, hdomain ζ hζ⟩
      have hargan : AnalyticAt ℂ (nearRootArg N s₀) (w ζ) :=
        nearRootArg_analyticAt N s₀ (w ζ) hstate
      exact AnalyticAt.comp (N.factor.field.analytic _ (hdomain ζ hζ))
        (AnalyticAt.comp hargan (hψanalytic ζ))
    have hgreal : ∀ t : ℝ, |t - 1| < 1 / 4 → (g t).im = 0 := by
      intro t ht
      have htball : (t : ℂ) ∈ ball (1 : ℂ) (1 / 4) := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hcast : (t : ℂ) - 1 = ((t - 1 : ℝ) : ℂ) := by norm_cast
        rw [hcast, Complex.norm_real, Real.norm_eq_abs]
        exact ht
      have htdom : (w (t : ℂ)) ∈ nearRootDomain N s₀ := by
        have hstate : (w (t : ℂ)) (Fin.last _) ∈ ball (1 : ℂ) (1 / 2) := by
          have hdist : dist (t : ℂ) 1 < 1 / 2 := by
            have h := Metric.mem_ball.mp htball
            linarith
          rw [hlast]
          exact Metric.mem_ball.mpr hdist
        exact ⟨hstate, hdomain (t : ℂ) htball⟩
      let xr : Space (nrOrdCount N + N.profiles.count + 1) := fac.arguments p Y t
      have hwEq : w (t : ℂ) = complexify xr := by
        simp [w, xr, ScalarFactor.arguments, fac, nearRootFactor, complexify_append,
          Fin.append_left, Fin.append_right] <;> rfl
      have hxdom : complexify xr ∈ nearRootDomain N s₀ := by rw [← hwEq]; exact htdom
      have hreal := (nearRootField N s₀).real_values xr hxdom
      change (nearRootValue N s₀ (complexify xr)).im = 0 at hreal
      rw [nearRootValue, ← hwEq] at hreal
      rw [hlast] at hreal
      simpa [g, Complex.sub_im] using hreal
    have hfun : (fun t : ℝ => fac.value p Y t) =
        (fun t : ℝ => (g (t : ℂ)).re - t) := by
      funext t
      let xr : Space (nrOrdCount N + N.profiles.count + 1) := fac.arguments p Y t
      have hwEq : w (t : ℂ) = complexify xr := by
        simp [w, xr, ScalarFactor.arguments, fac, nearRootFactor, complexify_append,
          Fin.append_left, Fin.append_right] <;> rfl
      change (nearRootValue N s₀ (complexify xr)).re =
        (g (t : ℂ)).re - t
      rw [nearRootValue, ← hwEq, hlast]
      simp [g, Complex.sub_re]
    have hgbound : ∀ ζ ∈ ball (1 : ℂ) (1 / 4), ‖g ζ - 1‖ ≤ η := by
      intro ζ hζ
      let V : ComplexSpace N.profiles.count := fun j =>
        ((Y j + χ j : ℝ) : ℂ) * ζ ^ (((N.profiles.statePower j : ℝ) : ℂ))
      have hV := hVbound ζ hζ
      have hVroom : ‖V‖ < N.factor.radius := by
        calc
          ‖V‖ < (3 * ε * Real.exp B + ϱ) * Real.exp B := by simpa [V] using hV
          _ ≤ ε' * F.room / (8 * (F.analyticBound + 1)) := hM0
          _ < F.room := hprofileRoom
          _ ≤ N.factor.radius := hfit.2.1.2.2
      have hnear := factor_near_one N x hxP V hVroom
      have hnum : N.factor.field.bound * ‖V‖ ≤
          η * N.factor.radius := by
        have hbound : N.factor.field.bound ≤ F.analyticBound := hfit.2.1.2.1
        have hVle : ‖V‖ ≤ ε' * F.room / (8 * (F.analyticBound + 1)) := by
          exact le_trans (le_of_lt hV) hM0
        have hn : N.factor.field.bound * ‖V‖ ≤
            F.analyticBound * (ε' * F.room / (8 * (F.analyticBound + 1))) := by
          exact (mul_le_mul hbound hVle (norm_nonneg V)
            (le_of_lt hApos))
        calc
          N.factor.field.bound * ‖V‖ ≤
              F.analyticBound * (ε' * F.room / (8 * (F.analyticBound + 1))) := hn
          _ = η * F.room := by
            dsimp [η]
            field_simp [ne_of_gt hA1pos]
          _ ≤ η * N.factor.radius :=
            mul_le_mul_of_nonneg_left hfit.2.1.2.2 hη0
      calc
        ‖g ζ - 1‖ ≤ N.factor.field.bound * ‖V‖ / N.factor.radius := by
          simpa [g, hargEq ζ, p, V] using hnear
        _ ≤ η := (div_le_iff₀ N.factor.radius_positive).2 hnum
    obtain ⟨t, ht, hzero, hderiv⟩ :=
      real_root_near_one g hganalytic hgreal hη0 hη hgbound
    have ht' : |t - 1| ≤ ε' / 2 := by
      have hηbound : 2 * η ≤ ε' / 2 := by
        calc
          2 * η ≤ 2 * (ε' / 8) := mul_le_mul_of_nonneg_left hηle (by norm_num)
          _ ≤ ε' / 2 := by nlinarith [he']
      exact ht.trans hηbound
    have hzero' : fac.value p Y t = 0 := by
      rw [congrFun hfun t]
      exact hzero
    have hderiv' : 1 / 2 ≤ |deriv (fac.value p Y) t| := by
      simpa [hfun] using hderiv
    exact ⟨t, ht', hzero', hderiv'⟩
  refine ⟨root, ?_, ?_⟩
  · intro x hx
    let p : Space a := fun j : Fin a => x (Fin.castAdd 2 j)
    let X : Space N.profiles.count :=
      (nearRootProfiles N).value p (Q.coordinate x).1 1
    have hxQ : x ∈ P.region ∩ nearRootSet N ρ₀ := by
      change x ∈ (nearRootPiece N ρ₀ hA).region at hx
      rw [nearRootPiece_region] at hx
      exact hx
    have hXj : ∀ j, |X j| < ε * Real.exp B := by
      intro j
      by_cases hj : nrRate N j = 0
      · have : X j = 0 := by simp [X, nearRootProfiles, ScalarProfiles.value, hj]
        rw [this]
        simpa using hεexp
      · have h := nearRoot_profile_bound N hρ₀1 hB x hxQ j
        simpa [X, p, Q, nearRootPiece_coordinate, nearRootProfiles,
          ScalarProfiles.value, hj] using h
    have hXnorm : ‖X‖ < ε * Real.exp B := by
      rw [pi_norm_lt_iff hεexp]
      intro j
      simpa [Real.norm_eq_abs] using hXj j
    have hgoodX : Good p X := by
      apply hroot_exists x hx X
      linarith [hXnorm, hεexp, hϱpos]
    have hselX := Classical.choose_spec hgoodX
    rcases hselX with ⟨hrootX, hzeroX, hderivX⟩
    have hrootEqX : root p X = Classical.choose hgoodX := by
      dsimp [root]
      rw [dif_pos hgoodX]
    have hgood0 : Good p 0 := by
      apply hroot_exists x hx 0
      simpa using (by positivity : 0 < 2 * ε * Real.exp B + ϱ)
    have hsel0 := Classical.choose_spec hgood0
    rcases hsel0 with ⟨hroot0, hzero0, hderiv0⟩
    have hrootEq0 : root p 0 = Classical.choose hgood0 := by
      dsimp [root]
      rw [dif_pos hgood0]
    have hstate := nearRoot_state_bound N hρ₀1 x hxQ
    have hstate' : |(Q.coordinate x).2 - 1| ≤ 2 * ρ₀ := by
      simpa [Q, nearRootPiece_coordinate] using hstate
    have hcloseChoice : |(Q.coordinate x).2 - Classical.choose hgoodX| < ε' := by
      calc
        |(Q.coordinate x).2 - Classical.choose hgoodX| ≤
            |(Q.coordinate x).2 - 1| + |1 - Classical.choose hgoodX| := abs_sub_le _ _ _
        _ = |(Q.coordinate x).2 - 1| +
              |Classical.choose hgoodX - 1| := by
                congr 1
                calc
                  |1 - Classical.choose hgoodX| = |-(Classical.choose hgoodX - 1)| := by
                    congr 1 <;> ring
                  _ = |Classical.choose hgoodX - 1| := abs_neg _
        _ ≤ 2 * ρ₀ + ε' / 2 := add_le_add hstate' hrootX
        _ < ε' := by linarith [hρε, hρ₀]
    have hclose : |(Q.coordinate x).2 - root p X| < ε' := by
      rw [hrootEqX]
      exact hcloseChoice
    refine ⟨?_, ?_, hclose, ?_, ?_⟩
    · rw [hrootEqX]
      exact hzeroX
    · rw [hrootEqX]
      exact hderivX
    · rw [hrootEq0]
      exact hzero0
    · rw [hrootEq0]
      exact hderiv0
  · refine ⟨ϱ, hϱpos, ?_⟩
    intro x hx
    dsimp only
    let p : Space a := fun j : Fin a => x (Fin.castAdd 2 j)
    let X : Space N.profiles.count :=
      (nearRootProfiles N).value p (Q.coordinate x).1 1
    change ∀ Y : Space N.profiles.count, ‖Y - X‖ < ϱ →
      fac.value p Y (root p Y) = 0 ∧
        1 / 2 ≤ |deriv (fac.value p Y) (root p Y)|
    intro Y hY
    have hXj : ∀ j, |X j| < ε * Real.exp B := by
      intro j
      by_cases hj : nrRate N j = 0
      · have : X j = 0 := by simp [X, nearRootProfiles, ScalarProfiles.value, hj]
        rw [this]
        simpa using hεexp
      · have hxQ : x ∈ P.region ∩ nearRootSet N ρ₀ := by
          change x ∈ (nearRootPiece N ρ₀ hA).region at hx
          rw [nearRootPiece_region] at hx
          exact hx
        have h := nearRoot_profile_bound N hρ₀1 hB x hxQ j
        simpa [X, p, Q, nearRootPiece_coordinate, nearRootProfiles,
          ScalarProfiles.value, hj] using h
    have hXnorm : ‖X‖ < ε * Real.exp B := by
      rw [pi_norm_lt_iff hεexp]
      intro j
      simpa [Real.norm_eq_abs] using hXj j
    have hYsmall : ‖Y‖ < 2 * ε * Real.exp B + ϱ := by
      have htri : ‖Y‖ ≤ ‖Y - X‖ + ‖X‖ := by
        calc
          ‖Y‖ = ‖(Y - X) + X‖ := by congr 1 <;> abel
          _ ≤ ‖Y - X‖ + ‖X‖ := norm_add_le _ _
      calc
        ‖Y‖ ≤ ‖Y - X‖ + ‖X‖ := htri
        _ < ϱ + ε * Real.exp B := add_lt_add hY hXnorm
        _ < 2 * ε * Real.exp B + ϱ := by linarith [hεexp, hϱpos]
    have hgood := hroot_exists x hx Y hYsmall
    rcases Classical.choose_spec hgood with ⟨_, hzero, hderiv⟩
    dsimp [root]
    rw [dif_pos hgood]
    exact ⟨hzero, hderiv⟩

end Hilbert16.PowerAnnuli
