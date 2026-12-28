import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.Additive.AdditivePoint
import Hilbert16.PowerAnnuli.Additive.AdditiveSpec
import Hilbert16.PowerAnnuli.Additive.Pending.ResidualField
import Hilbert16.PowerAnnuli.Additive.ResidualBase
import Hilbert16.PowerAnnuli.Additive.ResidualLemmas
import Hilbert16.PowerAnnuli.Additive.ResidualPath
import Hilbert16.PowerAnnuli.AnnularDiagonal
import Hilbert16.PowerAnnuli.LogBase
import Hilbert16.PowerAnnuli.PowerAdmitKernel
import Hilbert16.PowerAnnuli.PowerLayout
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.L3Cell
import Hilbert16.TerminalAnnuli.MixedField
/-!
# Residual additive points of large-ratio passages are admitted
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (argOrdC argProfC baseBoxC mkArg mkArgC)

private theorem addPhys_rpow_abs_bound {x y : ℝ} (hxlo : 1 / 2 ≤ x) (hxhi : x ≤ 2) :
    |Real.rpow x y| ≤ Real.rpow 2 |y| := by
  have hx : 0 < x := by linarith
  have hloglo : -Real.log 2 ≤ Real.log x := by
    have h := Real.log_le_log (by norm_num : 0 < (1 / 2 : ℝ)) hxlo
    have hid : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    rw [hid] at h
    exact h
  have hloghi : Real.log x ≤ Real.log 2 :=
    Real.log_le_log hx hxhi
  have hyprod : Real.log x * y ≤ Real.log 2 * |y| := by
    by_cases hy : 0 ≤ y
    · calc
        Real.log x * y ≤ Real.log 2 * y := mul_le_mul_of_nonneg_right hloghi hy
        _ = Real.log 2 * |y| := by rw [abs_of_nonneg hy]
    · have hy' : y ≤ 0 := le_of_not_ge hy
      calc
        Real.log x * y ≤ (-Real.log 2) * y := mul_le_mul_of_nonpos_right hloglo hy'
        _ = Real.log 2 * |y| := by rw [abs_of_nonpos hy']; ring
  calc
    |Real.rpow x y| = Real.rpow x y := abs_of_pos (Real.rpow_pos_of_pos hx y)
    _ = Real.exp (Real.log x * y) := Real.rpow_def_of_pos hx y
    _ ≤ Real.exp (Real.log 2 * |y|) := Real.exp_le_exp.mpr hyprod
    _ = Real.rpow 2 |y| := (Real.rpow_def_of_pos (by norm_num : 0 < (2 : ℝ)) _).symm

private theorem addPhys_complexify_re {n : ℕ} (z : ComplexSpace n)
    (hz : ∀ i, (z i).im = 0) :
    complexify (fun i => (z i).re) = z := by
  funext i
  apply Complex.ext
  · simp [complexify]
  · simp [complexify, hz i]

private theorem addPhys_argOrd_complexify {k r : ℕ} (x : Space (k + r + 1)) :
    argOrdC (complexify x) =
      complexify (fun i => x (Fin.castAdd 1 (Fin.castAdd r i))) := by
  funext i
  rfl

private theorem addPhys_zeroProf_imag {k r : ℕ} (w : ComplexSpace (k + r + 1))
    (hw : ∀ i, (w i).im = 0) : ∀ i, (zeroProfA w i).im = 0 := by
  intro i
  refine Fin.addCases (fun m => ?_) (fun m => ?_) i
  · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
    · simpa [zeroProfA, mkArgC, argOrdC] using
        hw (Fin.castAdd 1 (Fin.castAdd r l))
    · simp [zeroProfA, mkArgC]
  · have hm : m = 0 := Subsingleton.elim _ _
    subst hm
    simpa [zeroProfA, mkArgC] using hw (Fin.last _)

/- Proof sketch. Let `amax = Σ_{q ∈ Q} |q.1|`, `bmax = Σ_{q ∈ Q} |q.2|` and
`K₁ = 64 C · e · 2^{amax} + bmax Kz + 4 Kz + 64 C`. On the path `‖X‖ < ε` (`N.bounds`), so by
`shift_lin`, `slot_size`, `ratio_size`, `base_eq`, `diag_near`: `|h - 1| ≤ C ε`, `|H₀ - 1| ≤ 1/2`,
`|slot_j| ≤ C ε`, `|δ| = |Re ratioA(tq)| ≤ C ε` (`γ / w = R / (H₀ h)`).
Clocks: `w = w₀ H₀ h` with `w₀ = weightAt`; `w(tp)/w(tq) ≥ 8 (1 - C ε)/(1 + C ε) ≥ 6`, so
`w(tq) < w(tp)`; `q = w(tq)/D ≥ w₀(tq) / (4 D) ≥ thr` with strictness from `H₀ h > 1/4`;
`Q = p + δ q log (p/q) ≥ p (1 - |δ|/e) > 4 q` (`x log (1/x) ≤ 1/e`).
Amplitudes: `Q/p ∈ [1 - |δ|, 1 + |δ|]`, so `(Q/p)^{a_j} ≤ 2^{amax}`; `|ζ| ≤ Kz ε ≤ 1/bmax`
gives `e^{|b_j| |ζ|} ≤ e`; every slow, left and right amplitude is `≤ C ε e 2^{amax} < amp`,
`|δ| < amp`; the input `|ζ(tq) - 0| ≤ Kz ε < inRad` (`0` when `tr = tq`); the ordinary block
is within `pSlack` of `ω₀`. Membership in `admitBox`: unfold through the layout projections
(`additiveLayout_*` lemmas, `LinearEquiv.apply_symm_apply`) and the sup norms
(`pi_norm_lt_iff`). -/
set_option maxHeartbeats 5000000 in
/-- On an actual residual path with a large end-weight ratio and the residual below
a multiple of the tolerance, the residual additive point of the passage between the
ends is admitted by every room whose threshold, amplitude and input radius clear the
tolerance. Source: 10-terminal.tex:486-517. -/
theorem addPhysPoint_admitted (Q : Finset (ℚ × ℚ)) (C Kz : ℝ) (hC : 1 ≤ C) (hKz : 0 < Kz) :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
      {ε : ℝ} {N : AnnulusData P ε} {ω₀ : Space N.factor.ordinaryCount} {ρ₁ ρ₃ M : ℝ}
      (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C),
      (∀ j, (N.profiles.clockPower j, N.profiles.statePower j) ∈ Q) → 0 < ε → K₁ * ε ≤ 1 →
      ∀ {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ},
        ResidualPath Rd V curve start finish →
        ∀ {tq tp tr : ℝ}, tq ∈ Icc start finish → tp ∈ Icc start finish → (tr = tq ∨ tr = tp) →
        8 * weightAt N V (curve tq) ≤ weightAt N V (curve tp) →
        ∀ (κ : ℝ) {D : ℕ} {thr amp inRad pSlack : ℝ}, 0 < D →
        4 * D * thr ≤ weightAt N V (curve tq) → 1 < thr → K₁ * ε < amp → K₁ * ε < inRad →
        ‖N.factor.ordinary (A.parameter V) - ω₀‖ < pSlack →
        (∀ s ∈ Icc start finish, |Rd.zAt V curve tr s| ≤ Kz * ε) →
        Rd.wAt V curve tq < Rd.wAt V curve tp ∧
          Rd.addPhysPoint κ D V curve tq tp tr ∈ admitBox (N.profiles.count + 1)
            N.profiles.count N.profiles.count N.factor.ordinaryCount thr amp inRad pSlack 0 ω₀ := by
  classical
  let amax : ℝ := ∑ x ∈ Q, |(x.1 : ℝ)|
  let bmax : ℝ := ∑ x ∈ Q, |(x.2 : ℝ)|
  let K₁ : ℝ := 64 * C * Real.exp 1 * Real.rpow 2 amax + bmax * Kz +
    4 * Kz + 64 * C
  have ha0 : 0 ≤ amax := by dsimp [amax]; positivity
  have hb0 : 0 ≤ bmax := by dsimp [bmax]; positivity
  have hK₁pos : 0 < K₁ := by dsimp [K₁]; positivity
  have hpow2pos : 0 < Real.rpow 2 amax := Real.rpow_pos_of_pos (by norm_num) _
  have hAmpTerm : 0 ≤ 64 * C * Real.exp 1 * Real.rpow 2 amax := by positivity
  have hBterm : 0 ≤ bmax * Kz := mul_nonneg hb0 hKz.le
  have h4term : 0 ≤ 4 * Kz := by positivity
  have h64term : 0 ≤ 64 * C := by positivity
  have hK₁_64C : 64 * C ≤ K₁ := by
    change 64 * C ≤ 64 * C * Real.exp 1 * Real.rpow 2 amax + bmax * Kz + 4 * Kz + 64 * C
    linarith [hAmpTerm, hBterm, h4term]
  have hK₁_bKz : bmax * Kz ≤ K₁ := by
    change bmax * Kz ≤ 64 * C * Real.exp 1 * Real.rpow 2 amax + bmax * Kz + 4 * Kz + 64 * C
    linarith [hAmpTerm, h4term, h64term]
  have hK₁_4Kz : 4 * Kz ≤ K₁ := by
    change 4 * Kz ≤ 64 * C * Real.exp 1 * Real.rpow 2 amax + bmax * Kz + 4 * Kz + 64 * C
    linarith [hAmpTerm, hBterm, h64term]
  have hK₁_amp : 64 * C * Real.exp 1 * Real.rpow 2 amax ≤ K₁ := by
    change 64 * C * Real.exp 1 * Real.rpow 2 amax ≤
      64 * C * Real.exp 1 * Real.rpow 2 amax + bmax * Kz + 4 * Kz + 64 * C
    linarith [hBterm, h4term, h64term]
  refine ⟨K₁, hK₁pos, ?_⟩
  intro d a A P ε N ω₀ ρ₁ ρ₃ M Rd hQ hε hK₁ε V curve start finish hpath
    tq tp tr htq htp htr hratio κ D thr amp inRad pSlack hD hthreshold hthr hamp hin hparam hz
  have hCpos : 0 < C := by linarith
  have hCnonneg : 0 ≤ C := le_of_lt hCpos
  have hK₁εpos : 0 < K₁ * ε := mul_pos hK₁pos hε
  have hCε : C * ε ≤ 1 / 64 := by
    have hmul := mul_le_mul_of_nonneg_right hK₁_64C (le_of_lt hε)
    nlinarith [hK₁ε]
  have hKzε : Kz * ε ≤ K₁ * ε / 4 := by
    have hmul := mul_le_mul_of_nonneg_right hK₁_4Kz (le_of_lt hε)
    nlinarith
  have hKzε_lt : Kz * ε < K₁ * ε := by
    have hmul : 4 * (Kz * ε) ≤ K₁ * ε := by
      calc
        4 * (Kz * ε) = (4 * Kz) * ε := by ring
        _ ≤ K₁ * ε := mul_le_mul_of_nonneg_right hK₁_4Kz (le_of_lt hε)
    have hKzεpos : 0 < Kz * ε := mul_pos hKz hε
    nlinarith
  have hCε_lt : C * ε < K₁ * ε := by
    have hmul : 64 * (C * ε) ≤ K₁ * ε := by
      calc
        64 * (C * ε) = (64 * C) * ε := by ring
        _ ≤ K₁ * ε := mul_le_mul_of_nonneg_right hK₁_64C (le_of_lt hε)
    have hCεpos : 0 < C * ε := mul_pos hCpos hε
    nlinarith
  have hbmaxKzε : bmax * Kz * ε ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right hK₁_bKz (le_of_lt hε)
    nlinarith [hK₁ε]
  have hAmax (j : Fin N.profiles.count) :
      |((N.profiles.clockPower j : ℚ) : ℝ)| ≤ amax := by
    have hj := hQ j
    dsimp [amax]
    calc
      |((N.profiles.clockPower j : ℚ) : ℝ)| =
          (fun x : ℚ × ℚ => |(x.1 : ℝ)|)
            (N.profiles.clockPower j, N.profiles.statePower j) := by simp
      _ ≤ ∑ x ∈ Q, |(x.1 : ℝ)| :=
        Finset.single_le_sum (fun x hx => abs_nonneg (x.1 : ℝ)) hj
  have hBmax (j : Fin N.profiles.count) :
      |((N.profiles.statePower j : ℚ) : ℝ)| ≤ bmax := by
    have hj := hQ j
    dsimp [bmax]
    calc
      |((N.profiles.statePower j : ℚ) : ℝ)| =
          (fun x : ℚ × ℚ => |(x.2 : ℝ)|)
            (N.profiles.clockPower j, N.profiles.statePower j) := by simp
      _ ≤ ∑ x ∈ Q, |(x.2 : ℝ)| :=
        Finset.single_le_sum (fun x hx => abs_nonneg (x.2 : ℝ)) hj
  have hρ₁pos : 0 < ρ₁ := by
    have hbox := hpath.box tq htq
    exact lt_of_le_of_lt (norm_nonneg _) hbox.1
  have hρ₃pos : 0 < ρ₃ := by
    have hsmall := hpath.small tq htq
    have hmin : 0 < min ρ₃ (1 / 2) / C :=
      lt_of_le_of_lt (norm_nonneg _) hsmall
    have hmin' : 0 < min ρ₃ (1 / 2) := by
      by_contra hn
      have hn' : min ρ₃ (1 / 2) ≤ 0 := le_of_not_gt hn
      have hdiv : min ρ₃ (1 / 2) / C ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hn' hCnonneg
      linarith
    exact lt_of_lt_of_le hmin' (min_le_left _ _)
  have hprof (s : ℝ) (hs : s ∈ Icc start finish) :
      ‖argProfC (argAt N V curve s)‖ < ε := by
    have harg : argProfC (argAt N V curve s) =
        complexify (N.profiles.value (A.parameter V)
          (chartAlong P V curve s).1 (chartAlong P V curve s).2) := by
      funext j
      simp [argAt, annArgC, argProfC, mkArg, complexify]
    rw [harg, norm_complexify]
    obtain ⟨hsmall, -, -⟩ := N.bounds _ (hpath.region s hs)
    rw [append_castAdd_param] at hsmall
    exact (pi_norm_lt_iff hε).2 fun j => by
      rw [Real.norm_eq_abs]
      exact hsmall j
  let H : ℝ → ℝ := fun s => (Rd.pot (zeroProfA (argAt N V curve s))).re
  let sh : ℝ → ℝ := fun s => (Rd.shift (argAt N V curve s)).re
  have hzeroBox (s : ℝ) (hs : s ∈ Icc start finish) :
      zeroProfA (argAt N V curve s) ∈ baseBoxC (complexify ω₀) ρ₁ :=
    zeroProfA_mem hρ₁pos (hpath.box s hs)
  have hHnear (s : ℝ) (hs : s ∈ Icc start finish) : |H s - 1| ≤ 1 / 2 := by
    have hbase := Rd.base_eq (argAt N V curve s) (hpath.box s hs)
    have hdiag := Rd.diag_near (zeroProfA (argAt N V curve s)) (hzeroBox s hs)
    have hnorm : ‖Rd.pot (zeroProfA (argAt N V curve s)) - 1‖ ≤ 1 / 2 := by
      rw [hbase]
      exact hdiag
    have hre : (Rd.pot (zeroProfA (argAt N V curve s)) - 1).re = H s - 1 := by
      simp [H]
    rw [← hre]
    exact (Complex.abs_re_le_norm _).trans hnorm
  have hHlow (s : ℝ) (hs : s ∈ Icc start finish) : 1 / 2 ≤ H s := by
    have := abs_le.mp (hHnear s hs)
    linarith
  have hHup (s : ℝ) (hs : s ∈ Icc start finish) : H s ≤ 3 / 2 := by
    have := abs_le.mp (hHnear s hs)
    linarith
  have hshiftBound (s : ℝ) (hs : s ∈ Icc start finish) :
      |sh s - 1| ≤ C * ε := by
    have hlin := Rd.shift_lin (argAt N V curve s) (hpath.box s hs)
    have hlin' : ‖Rd.shift (argAt N V curve s) - 1‖ ≤ C * ε :=
      hlin.trans (mul_le_mul_of_nonneg_left (hprof s hs).le hCnonneg)
    have hre : (Rd.shift (argAt N V curve s) - 1).re = sh s - 1 := by
      simp [sh]
    rw [← hre]
    exact (Complex.abs_re_le_norm _).trans hlin'
  have hshqBounds : 63 / 64 ≤ sh tq ∧ sh tq ≤ 65 / 64 := by
    have h := abs_le.mp (hshiftBound tq htq)
    constructor <;> nlinarith [hCε]
  have hshpBounds : 63 / 64 ≤ sh tp ∧ sh tp ≤ 65 / 64 := by
    have h := abs_le.mp (hshiftBound tp htp)
    constructor <;> nlinarith [hCε]
  have hshqpos : 0 < sh tq := by linarith [hshqBounds.1]
  have hshppos : 0 < sh tp := by linarith [hshpBounds.1]
  have hHqpos : 0 < H tq := lt_of_lt_of_le (by norm_num) (hHlow tq htq)
  have hHpPos : 0 < H tp := lt_of_lt_of_le (by norm_num) (hHlow tp htp)
  have hHsame : H tq = H tp := by
    have hOrdArg (s : ℝ) : argOrdC (argAt N V curve s) =
        complexify (N.factor.ordinary (A.parameter V)) := by
      change argOrdC (complexify
        (mkArg (N.factor.ordinary (A.parameter V))
          (N.profiles.value (A.parameter V) (chartAlong P V curve s).1
            (chartAlong P V curve s).2) 0)) = _
      rw [addPhys_argOrd_complexify]
      have hreal : (fun i =>
          mkArg (N.factor.ordinary (A.parameter V))
            (N.profiles.value (A.parameter V) (chartAlong P V curve s).1
              (chartAlong P V curve s).2) 0
            (Fin.castAdd 1 (Fin.castAdd N.profiles.count i))) =
          N.factor.ordinary (A.parameter V) := by
        funext i
        simp [mkArg]
      rw [hreal]
    have hOrd (s : ℝ) : argOrdC (zeroProfA (argAt N V curve s)) =
        complexify (N.factor.ordinary (A.parameter V)) := by
      rw [zeroProfA, ordA_mkArgC, hOrdArg s]
    have hProf (s : ℝ) : argProfC (zeroProfA (argAt N V curve s)) = 0 := by
      rw [zeroProfA, profA_mkArgC]
    apply congrArg Complex.re
    apply Rd.pot_read
    · rw [hOrd tq, hOrd tp]
    · rw [hProf tq, hProf tp]
  have hweightEq (s : ℝ) :
      weightAt N V (curve s) = |N.amplitude (A.parameter V)| * (chartAlong P V curve s).1 := by
    simp [weightAt, logPowerWeight, chartAlong]
  have hweightPos (s : ℝ) (hs : s ∈ Icc start finish) :
      0 < weightAt N V (curve s) := by
    have hreg := hpath.region s hs
    have hA0 : N.amplitude (A.parameter V) ≠ 0 := by
      have h := N.amplitude_nonzero (Fin.append (A.parameter V) (planeCoordinates (curve s))) hreg
      simpa using h
    have hτ : 0 < (chartAlong P V curve s).1 := P.positive_clock _ hreg
    rw [hweightEq]
    exact mul_pos (abs_pos.mpr hA0) hτ
  have hWformula (s : ℝ) :
      Rd.wAt V curve s = weightAt N V (curve s) * H s * sh s := by
    rw [AnnularResidual.wAt, hweightEq]
  have hGammaFormula (s : ℝ) :
      Rd.gammaAt V curve s = weightAt N V (curve s) *
        (Rd.rest (argAt N V curve s)).re := by
    rw [AnnularResidual.gammaAt, hweightEq]
  have hwqpos : 0 < Rd.wAt V curve tq := by
    rw [hWformula tq]
    exact mul_pos (mul_pos (hweightPos tq htq) hHqpos) hshqpos
  have hwppos : 0 < Rd.wAt V curve tp := by
    rw [hWformula tp]
    exact mul_pos (mul_pos (hweightPos tp htp) hHpPos) hshppos
  have hwtRatio : 8 * weightAt N V (curve tq) ≤ weightAt N V (curve tp) := hratio
  have hwqUpper : weightAt N V (curve tq) * H tq * sh tq ≤
      weightAt N V (curve tq) * H tq * (65 / 64) := by
    calc
      _ = (weightAt N V (curve tq) * H tq) * sh tq := by ring
      _ ≤ (weightAt N V (curve tq) * H tq) * (65 / 64) :=
        mul_le_mul_of_nonneg_left hshqBounds.2
          (mul_nonneg (le_of_lt (hweightPos tq htq)) (le_of_lt hHqpos))
      _ = _ := by ring
  have hwpLower : weightAt N V (curve tp) * H tq * (63 / 64) ≤
      Rd.wAt V curve tp := by
    calc
      _ = (weightAt N V (curve tp) * H tp) * (63 / 64) := by rw [← hHsame]
      _ ≤ (weightAt N V (curve tp) * H tp) * sh tp :=
        mul_le_mul_of_nonneg_left hshpBounds.1
          (mul_nonneg (le_of_lt (hweightPos tp htp)) (le_of_lt hHpPos))
      _ = Rd.wAt V curve tp := by rw [hWformula tp]
  have hnum : 6 * (weightAt N V (curve tq) * H tq * (65 / 64)) ≤
      8 * weightAt N V (curve tq) * H tq * (63 / 64) := by
    have hn : 6 * (65 / 64 : ℝ) ≤ 8 * (63 / 64 : ℝ) := by norm_num
    calc
      _ = (weightAt N V (curve tq) * H tq) * (6 * (65 / 64)) := by ring
      _ ≤ (weightAt N V (curve tq) * H tq) * (8 * (63 / 64)) :=
        mul_le_mul_of_nonneg_left hn
          (mul_nonneg (le_of_lt (hweightPos tq htq)) (le_of_lt hHqpos))
      _ = _ := by ring
  have hratioLower : 8 * weightAt N V (curve tq) * H tq * (63 / 64) ≤
      weightAt N V (curve tp) * H tq * (63 / 64) := by
    calc
      _ = (8 * weightAt N V (curve tq)) * (H tq * (63 / 64)) := by ring
      _ ≤ weightAt N V (curve tp) * (H tq * (63 / 64)) :=
        mul_le_mul_of_nonneg_right hwtRatio
          (mul_nonneg (le_of_lt hHqpos) (by norm_num))
      _ = _ := by ring
  have hweightSix : 6 * Rd.wAt V curve tq ≤ Rd.wAt V curve tp := by
    calc
      _ = 6 * (weightAt N V (curve tq) * H tq * sh tq) := by rw [hWformula tq]
      _ ≤ 6 * (weightAt N V (curve tq) * H tq * (65 / 64)) :=
        mul_le_mul_of_nonneg_left hwqUpper (by norm_num)
      _ ≤ 8 * weightAt N V (curve tq) * H tq * (63 / 64) := hnum
      _ ≤ weightAt N V (curve tp) * H tq * (63 / 64) := hratioLower
      _ ≤ Rd.wAt V curve tp := hwpLower
  have hweightStrict : Rd.wAt V curve tq < Rd.wAt V curve tp := by
    linarith [hweightSix, hwqpos]
  have hDreal : 0 < (D : ℝ) := by exact_mod_cast hD
  let q : ℝ := Rd.wAt V curve tq / D
  let p : ℝ := Rd.wAt V curve tp / D
  let δ : ℝ := Rd.deltaAt V curve tq
  let r : ℝ := Rd.wAt V curve tp / Rd.wAt V curve tq
  let Qout : ℝ := Rd.outerAt D V curve tq tp
  have hqpos : 0 < q := by dsimp [q]; exact div_pos hwqpos hDreal
  have hrpos : 0 < r := by dsimp [r]; exact div_pos hwppos hwqpos
  have hr6 : 6 ≤ r := by
    apply (le_div_iff₀ hwqpos).2
    nlinarith [hweightSix]
  have hδC : |δ| ≤ C * ε := by
    have hArgImag (s : ℝ) : ∀ i, (argAt N V curve s i).im = 0 := by
      intro i
      simp [argAt, annArgC, mkArg, complexify]
    let zq : ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1) := argAt N V curve tq
    let xq : Space (N.factor.ordinaryCount + N.profiles.count + 1) := fun i => (zq i).re
    have hxq : complexify xq = zq := by
      exact addPhys_complexify_re zq (hArgImag tq)
    let zq0 : ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1) := zeroProfA zq
    let xq0 : Space (N.factor.ordinaryCount + N.profiles.count + 1) := fun i => (zq0 i).re
    have hzeroImag : ∀ i, (zq0 i).im = 0 :=
      addPhys_zeroProf_imag zq (hArgImag tq)
    have hxq0 : complexify xq0 = zq0 :=
      addPhys_complexify_re zq0 hzeroImag
    have hboxq0 : zq0 ∈ baseBoxC (complexify ω₀) ρ₁ := by
      exact hzeroBox tq htq
    have hrestIm : (Rd.rest zq).im = 0 := by
      have h := Rd.rest_real xq (by rw [hxq]; exact hpath.box tq htq)
      simpa only [hxq] using h
    have hshiftIm : (Rd.shift zq).im = 0 := by
      have h := Rd.shift_real xq (by rw [hxq]; exact hpath.box tq htq)
      simpa only [hxq] using h
    have hpotIm : (Rd.pot zq0).im = 0 := by
      have h := Rd.pot_real xq0 (by rw [hxq0]; exact hboxq0)
      simpa only [hxq0] using h
    have hrestC : Rd.rest zq = ((Rd.rest zq).re : ℂ) := by
      apply Complex.ext
      · simp
      · exact hrestIm
    have hshiftC : Rd.shift zq = (sh tq : ℂ) := by
      apply Complex.ext
      · simp [sh, zq]
      · exact hshiftIm
    have hpotC : Rd.pot zq0 = (H tq : ℂ) := by
      apply Complex.ext
      · simp [H, zq, zq0]
      · exact hpotIm
    have hratioC : ratioA Rd.pot Rd.rest Rd.shift zq =
        (((Rd.rest zq).re / (H tq * sh tq)) : ℂ) := by
      unfold ratioA
      rw [hrestC, hpotC, hshiftC]
      rfl
    have hratioRe : (ratioA Rd.pot Rd.rest Rd.shift zq).re =
        (Rd.rest zq).re / (H tq * sh tq) := by
      rw [hratioC, ← Complex.ofReal_mul, Complex.div_ofReal_re]
      rfl
    have hdeltaQuot : Rd.deltaAt V curve tq =
        (Rd.rest zq).re / (H tq * sh tq) := by
      unfold AnnularResidual.deltaAt
      rw [hGammaFormula tq, hWformula tq]
      field_simp [ne_of_gt (hweightPos tq htq), ne_of_gt hHqpos,
        ne_of_gt hshqpos]
      <;> ring
    have hdeltaRatio : Rd.deltaAt V curve tq =
        (ratioA Rd.pot Rd.rest Rd.shift zq).re := by
      rw [hdeltaQuot, hratioRe]
    have hsize := Rd.ratio_size zq (hpath.box tq htq)
    calc
      |δ| = |(ratioA Rd.pot Rd.rest Rd.shift zq).re| := by
        dsimp [δ, zq]
        rw [hdeltaRatio]
      _ ≤ ‖ratioA Rd.pot Rd.rest Rd.shift zq‖ := Complex.abs_re_le_norm _
      _ ≤ C * ‖argProfC zq‖ := hsize
      _ ≤ C * ε := mul_le_mul_of_nonneg_left (hprof tq htq).le hCnonneg
  have hδsmall : |δ| ≤ 1 / 64 := hδC.trans hCε
  have hδlower : -(1 / 64 : ℝ) ≤ δ := by
    have := (abs_le.mp hδsmall).1
    linarith
  have hlogpos : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
  have hlogle : Real.log r ≤ r := by
    have h := Real.log_le_sub_one_of_pos hrpos
    linarith
  have hdeltaLog : -(1 / 64 : ℝ) * r ≤ δ * Real.log r := by
    calc
      -(1 / 64 : ℝ) * r ≤ -(1 / 64 : ℝ) * Real.log r :=
        mul_le_mul_of_nonpos_left hlogle (by norm_num)
      _ ≤ δ * Real.log r := mul_le_mul_of_nonneg_right hδlower hlogpos
  have hinner : 4 < r + δ * Real.log r := by
    nlinarith [hdeltaLog, hr6]
  have hOuterEq : Qout = q * (r + δ * Real.log r) := by
    change Rd.wAt V curve tp / (D : ℝ) +
        Rd.gammaAt V curve tq / (D : ℝ) * Real.log
          (Rd.wAt V curve tp / Rd.wAt V curve tq) =
      (Rd.wAt V curve tq / (D : ℝ)) *
        (Rd.wAt V curve tp / Rd.wAt V curve tq +
          (Rd.gammaAt V curve tq / Rd.wAt V curve tq) *
            Real.log (Rd.wAt V curve tp / Rd.wAt V curve tq))
    field_simp [ne_of_gt hDreal, ne_of_gt hwqpos]
    <;> ring
  have hQlt : 4 * q < Qout := by
    rw [hOuterEq]
    have hmul := mul_lt_mul_of_pos_left hinner hqpos
    nlinarith
  have hfactor : 1 / 4 < H tq * sh tq := by
    have h := mul_le_mul (hHlow tq htq) hshqBounds.1 (by norm_num) hHqpos.le
    norm_num at h
    linarith
  have hqbase : thr ≤ weightAt N V (curve tq) / (4 * (D : ℝ)) := by
    apply (le_div_iff₀ (by positivity)).2
    have h := hthreshold
    nlinarith
  have hqfactor : weightAt N V (curve tq) / (4 * (D : ℝ)) < q := by
    dsimp [q]
    apply (div_lt_div_iff₀ (by positivity) hDreal).2
    rw [hWformula tq]
    have h := mul_lt_mul_of_pos_left hfactor (hweightPos tq htq)
    have hmul := mul_lt_mul_of_pos_right h hDreal
    nlinarith [hmul]
  have hqthr : thr < q := lt_of_le_of_lt hqbase hqfactor
  have hpq : p = q * r := by
    change Rd.wAt V curve tp / (D : ℝ) =
      (Rd.wAt V curve tq / (D : ℝ)) *
        (Rd.wAt V curve tp / Rd.wAt V curve tq)
    field_simp [ne_of_gt hDreal, ne_of_gt hwqpos]
    <;> ring
  have hQOverP : Qout / p = 1 + δ * (Real.log r / r) := by
    rw [hOuterEq, hpq]
    field_simp [ne_of_gt hqpos, ne_of_gt hrpos]
    <;> ring
  have hlogratio0 : 0 ≤ Real.log r / r := div_nonneg hlogpos hrpos.le
  have hlogratio1 : Real.log r / r ≤ 1 := by
    apply (div_le_iff₀ hrpos).2
    simpa using hlogle
  have htermAbs : |δ * (Real.log r / r)| ≤ |δ| := by
    calc
      |δ * (Real.log r / r)| = |δ| * (Real.log r / r) := by
        rw [abs_mul, abs_of_nonneg hlogratio0]
      _ ≤ |δ| * 1 := mul_le_mul_of_nonneg_left hlogratio1 (abs_nonneg _)
      _ = |δ| := by ring
  have hQpLower : 1 / 2 ≤ Qout / p := by
    rw [hQOverP]
    have h := abs_le.mp htermAbs
    nlinarith [hδsmall]
  have hQpUpper : Qout / p ≤ 2 := by
    rw [hQOverP]
    have h := abs_le.mp htermAbs
    nlinarith [hδsmall]
  let pow2max : ℝ := Real.rpow 2 amax
  let ampBase : ℝ := C * ε * Real.exp 1 * pow2max
  have hEone : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hpow2one : 1 ≤ pow2max := by
    dsimp [pow2max]
    exact Real.one_le_rpow (by norm_num) ha0
  have hCεBase : C * ε ≤ ampBase := by
    dsimp [ampBase]
    calc
      C * ε = (C * ε) * 1 := by ring
      _ ≤ (C * ε) * Real.exp 1 :=
        mul_le_mul_of_nonneg_left hEone (by positivity)
      _ = (C * ε * Real.exp 1) * 1 := by ring
      _ ≤ (C * ε * Real.exp 1) * pow2max :=
        mul_le_mul_of_nonneg_left hpow2one (by positivity)
  have hAmpBasePos : 0 < ampBase := by dsimp [ampBase, pow2max]; positivity
  have hAmpBaseMul : 64 * ampBase ≤ K₁ * ε := by
    have hmul := mul_le_mul_of_nonneg_right hK₁_amp (le_of_lt hε)
    dsimp [ampBase, pow2max] at hmul ⊢
    nlinarith [hmul]
  have hAmpBaseLt : ampBase < K₁ * ε := by
    have h := hAmpBaseMul
    nlinarith [hAmpBasePos]
  have hslotAbs (s : ℝ) (hs : s ∈ Icc start finish) (j : Fin N.profiles.count) :
      |Rd.slotAt V curve s j| ≤ C * ε := by
    have hsize := Rd.slot_size (argAt N V curve s) (hpath.box s hs) j
    have hcoord : ‖argProfC (argAt N V curve s) j‖ ≤ ε :=
      le_trans (norm_le_pi_norm (argProfC (argAt N V curve s)) j) (hprof s hs).le
    unfold AnnularResidual.slotAt
    calc
      |(argProfC (argAt N V curve s) j *
          Rd.shift (argAt N V curve s) ^ (((N.profiles.clockPower j : ℚ) : ℂ))).re|
        ≤ ‖argProfC (argAt N V curve s) j *
            Rd.shift (argAt N V curve s) ^ (((N.profiles.clockPower j : ℚ) : ℂ))‖ :=
          Complex.abs_re_le_norm _
      _ ≤ C * ‖argProfC (argAt N V curve s) j‖ := hsize
      _ ≤ C * ε := mul_le_mul_of_nonneg_left hcoord hCnonneg
  have hpowBound (j : Fin N.profiles.count) :
      |Rd.outerPow D V curve tq tp j| ≤ pow2max := by
    unfold AnnularResidual.outerPow
    calc
      |Real.rpow (Qout / p) ((N.profiles.clockPower j : ℚ) : ℝ)| ≤
          Real.rpow 2 |((N.profiles.clockPower j : ℚ) : ℝ)| :=
        addPhys_rpow_abs_bound hQpLower hQpUpper
      _ ≤ pow2max := by
        dsimp [pow2max]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hAmax j)
  have hexpBound (j : Fin N.profiles.count) (s : ℝ)
      (hs : s ∈ Icc start finish) :
      Real.exp (-(N.profiles.statePower j : ℝ) * Rd.zAt V curve tr s) ≤ Real.exp 1 := by
    apply Real.exp_le_exp.mpr
    have hz' := hz s hs
    have hprod : |((N.profiles.statePower j : ℚ) : ℝ)| *
        |Rd.zAt V curve tr s| ≤ bmax * (Kz * ε) :=
      mul_le_mul (hBmax j) hz' (abs_nonneg _) hb0
    calc
      -(N.profiles.statePower j : ℝ) * Rd.zAt V curve tr s =
          -(((N.profiles.statePower j : ℚ) : ℝ) * Rd.zAt V curve tr s) := by ring
      _ ≤ |((N.profiles.statePower j : ℚ) : ℝ) * Rd.zAt V curve tr s| := by
        simpa only [abs_neg] using le_abs_self
          (-(((N.profiles.statePower j : ℚ) : ℝ) * Rd.zAt V curve tr s))
      _ = |((N.profiles.statePower j : ℚ) : ℝ)| *
          |Rd.zAt V curve tr s| := abs_mul _ _
      _ ≤ bmax * (Kz * ε) := hprod
      _ = bmax * Kz * ε := by ring
      _ ≤ 1 := hbmaxKzε
  have hleftCoord (j : Fin N.profiles.count) :
      |Rd.leftAmpAt κ V curve tq tr j| ≤ ampBase := by
    unfold AnnularResidual.leftAmpAt
    split_ifs with hside
    · have hs := hslotAbs tq htq j
      have he := hexpBound j tq htq
      calc
        |Rd.slotAt V curve tq j *
            Real.exp (-(N.profiles.statePower j : ℝ) * Rd.zAt V curve tr tq)| =
            |Rd.slotAt V curve tq j| *
              Real.exp (-(N.profiles.statePower j : ℝ) * Rd.zAt V curve tr tq) := by
                rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ (C * ε) * Real.exp 1 :=
            mul_le_mul hs he (le_of_lt (Real.exp_pos _)) (by positivity)
        _ ≤ ampBase := by
            have hnonneg : 0 ≤ (C * ε) * Real.exp 1 := by positivity
            calc
              (C * ε) * Real.exp 1 = ((C * ε) * Real.exp 1) * 1 := by ring
              _ ≤ ((C * ε) * Real.exp 1) * pow2max :=
                mul_le_mul_of_nonneg_left hpow2one hnonneg
    · simpa using hAmpBasePos.le
  have hrightCoord (j : Fin N.profiles.count) :
      |Rd.rightAmpAt κ D V curve tq tp tr j| ≤ ampBase := by
    unfold AnnularResidual.rightAmpAt
    split_ifs with hside
    · have hs := hslotAbs tp htp j
      have he := hexpBound j tp htp
      have hpw := hpowBound j
      have hse : |Rd.slotAt V curve tp j *
          Real.exp (-(N.profiles.statePower j : ℝ) * Rd.zAt V curve tr tp)| ≤
          (C * ε) * Real.exp 1 := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul hs he (le_of_lt (Real.exp_pos _)) (by positivity)
      calc
        |Rd.slotAt V curve tp j *
            Real.exp (-(N.profiles.statePower j : ℝ) * Rd.zAt V curve tr tp) *
            Rd.outerPow D V curve tq tp j| =
            |Rd.slotAt V curve tp j *
              Real.exp (-(N.profiles.statePower j : ℝ) * Rd.zAt V curve tr tp)| *
              |Rd.outerPow D V curve tq tp j| := abs_mul _ _
        _ ≤ ((C * ε) * Real.exp 1) * pow2max :=
            mul_le_mul hse hpw (abs_nonneg _) (by positivity)
        _ = ampBase := rfl
    · simpa using hAmpBasePos.le
  have hslowSlot (j : Fin N.profiles.count) :
      |Rd.slowAmpAt D V curve tq tp (Fin.castSucc j)| ≤ ampBase := by
    simp only [AnnularResidual.slowAmpAt, Fin.snoc_castSucc]
    split_ifs with hzstate hneg
    · exact (hslotAbs tq htq j).trans hCεBase
    · have hs := hslotAbs tp htp j
      have hpw := hpowBound j
      have hmul : |Rd.slotAt V curve tp j * Rd.outerPow D V curve tq tp j| ≤
          (C * ε) * pow2max := by
        rw [abs_mul]
        exact mul_le_mul hs hpw (abs_nonneg _) (by positivity)
      calc
        |Rd.slotAt V curve tp j * Rd.outerPow D V curve tq tp j| ≤
            (C * ε) * pow2max := hmul
        _ ≤ ampBase := by
            have hnonneg : 0 ≤ (C * ε) * pow2max := by positivity
            calc
              (C * ε) * pow2max = (C * ε) * 1 * pow2max := by ring
              _ ≤ (C * ε) * Real.exp 1 * pow2max :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hEone (by positivity)) (by positivity)
              _ = ampBase := rfl
    · simpa using hAmpBasePos.le
  have hdeltaAmp : |δ| < amp := by
    exact lt_trans (lt_of_le_of_lt hδC hCε_lt) hamp
  have hamp0 : 0 < amp := lt_trans hK₁εpos hamp
  have hslowNorm : ‖Rd.slowAmpAt D V curve tq tp‖ < amp := by
    rw [pi_norm_lt_iff hamp0]
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [AnnularResidual.slowAmpAt, Fin.snoc_last, Real.norm_eq_abs]
      exact lt_trans (lt_of_le_of_lt hδC hCε_lt) hamp
    · simp only [AnnularResidual.slowAmpAt, Fin.snoc_castSucc, Real.norm_eq_abs]
      have hbound : |Rd.slowAmpAt D V curve tq tp (Fin.castSucc j)| < amp :=
        lt_of_le_of_lt (hslowSlot j) (lt_trans hAmpBaseLt hamp)
      simpa only [AnnularResidual.slowAmpAt, Fin.snoc_castSucc] using hbound
  have hleftNorm : ‖Rd.leftAmpAt κ V curve tq tr‖ < amp := by
    rw [pi_norm_lt_iff hamp0]
    intro j
    rw [Real.norm_eq_abs]
    exact lt_of_le_of_lt (hleftCoord j) (lt_trans hAmpBaseLt hamp)
  have hrightNorm : ‖Rd.rightAmpAt κ D V curve tq tp tr‖ < amp := by
    rw [pi_norm_lt_iff hamp0]
    intro j
    rw [Real.norm_eq_abs]
    exact lt_of_le_of_lt (hrightCoord j) (lt_trans hAmpBaseLt hamp)
  have hinput : |Rd.zAt V curve tr tq| < inRad := by
    exact lt_trans (lt_of_le_of_lt (hz tq htq) hKzε_lt) hin
  let pt := Rd.addPhysPoint κ D V curve tq tp tr
  have hcoords : additiveLayout (N.profiles.count + 1) N.profiles.count
      N.profiles.count N.factor.ordinaryCount pt =
      (Rd.wAt V curve tq / D, Rd.outerAt D V curve tq tp, Rd.deltaAt V curve tq,
        Rd.slowAmpAt D V curve tq tp, Rd.leftAmpAt κ V curve tq tr,
        Rd.rightAmpAt κ D V curve tq tp tr, Rd.zAt V curve tr tq,
        N.factor.ordinary (A.parameter V)) := by
    simp [pt, AnnularResidual.addPhysPoint, LinearEquiv.apply_symm_apply]
  have hLayClock : layClock (N.profiles.count + 1) N.profiles.count N.profiles.count
      N.factor.ordinaryCount pt = q := by
    rw [← additiveLayout_clock (N.profiles.count + 1) N.profiles.count
      N.profiles.count N.factor.ordinaryCount pt, hcoords]
  have hLayOuter : layOuter (N.profiles.count + 1) N.profiles.count N.profiles.count
      N.factor.ordinaryCount pt = Qout := by
    rw [← additiveLayout_outer (N.profiles.count + 1) N.profiles.count
      N.profiles.count N.factor.ordinaryCount pt, hcoords]
  have hLayAction : layAction (N.profiles.count + 1) N.profiles.count N.profiles.count
      N.factor.ordinaryCount pt = δ := by
    rw [← additiveLayout_action (N.profiles.count + 1) N.profiles.count
      N.profiles.count N.factor.ordinaryCount pt, hcoords]
  have hLaySlow : laySlow (N.profiles.count + 1) N.profiles.count N.profiles.count
      N.factor.ordinaryCount pt = Rd.slowAmpAt D V curve tq tp := by
    rw [← additiveLayout_slow (N.profiles.count + 1) N.profiles.count
      N.profiles.count N.factor.ordinaryCount pt, hcoords]
  have hLayLeft : layLeft (N.profiles.count + 1) N.profiles.count N.profiles.count
      N.factor.ordinaryCount pt = Rd.leftAmpAt κ V curve tq tr := by
    rw [← additiveLayout_left (N.profiles.count + 1) N.profiles.count
      N.profiles.count N.factor.ordinaryCount pt, hcoords]
  have hLayRight : layRight (N.profiles.count + 1) N.profiles.count N.profiles.count
      N.factor.ordinaryCount pt = Rd.rightAmpAt κ D V curve tq tp tr := by
    rw [← additiveLayout_right (N.profiles.count + 1) N.profiles.count
      N.profiles.count N.factor.ordinaryCount pt, hcoords]
  have hLayState : layState (N.profiles.count + 1) N.profiles.count N.profiles.count
      N.factor.ordinaryCount pt = Rd.zAt V curve tr tq := by
    rw [← additiveLayout_state (N.profiles.count + 1) N.profiles.count
      N.profiles.count N.factor.ordinaryCount pt, hcoords]
  have hLayParam : layParam (N.profiles.count + 1) N.profiles.count N.profiles.count
      N.factor.ordinaryCount pt = N.factor.ordinary (A.parameter V) := by
    rw [← additiveLayout_param (N.profiles.count + 1) N.profiles.count
      N.profiles.count N.factor.ordinaryCount pt, hcoords]
  have hmember : pt ∈ admitBox (N.profiles.count + 1) N.profiles.count
      N.profiles.count N.factor.ordinaryCount thr amp inRad pSlack 0 ω₀ := by
    unfold admitBox
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
    rw [hLayClock, hLayOuter, hLayAction, hLaySlow, hLayLeft, hLayRight,
      hLayState, hLayParam]
    refine ⟨hqthr, hQlt, hdeltaAmp, hslowNorm, hleftNorm, hrightNorm, ?_, hparam⟩
    simpa [sub_zero] using hinput
  exact ⟨hweightStrict, by simpa [pt] using hmember⟩

end Hilbert16.PowerAnnuli
