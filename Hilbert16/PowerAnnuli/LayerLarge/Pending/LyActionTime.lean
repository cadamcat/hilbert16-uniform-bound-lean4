import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.Family
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.Additive.Pending.GammaConst
import Hilbert16.PowerAnnuli.Additive.ResidualBase
import Hilbert16.PowerAnnuli.Additive.ResidualLemmas
import Hilbert16.PowerAnnuli.Additive.ResidualPath
import Hilbert16.PowerAnnuli.AnnularDiagonal
import Hilbert16.PowerAnnuli.LayerLarge.FieldDefs
import Hilbert16.PowerAnnuli.LayerLarge.Point
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalModels.BoundedActionInverse
import Hilbert16.TerminalModels.BoundedActionRoot
import Hilbert16.TerminalModels.BoundedActionTime
import Hilbert16.TerminalModels.ComplexActionTime
/-!
# Residual layer passages: the action coordinate at a time of the passage
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.TerminalModels
open Hilbert16.BoxKernels (sgnB argOrdC argProfC baseBoxC mkArg mkArgC)

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : AnnulusData P ε} {ω₀ : Space N.factor.ordinaryCount} {ρ₁ ρ₃ M C : ℝ}
variable (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C)

private theorem complexify_mkArg_aux {m n : ℕ} (u : Space m) (v : Space n) (z : ℝ) :
    complexify (Hilbert16.BoxKernels.mkArg u v z) =
      Hilbert16.BoxKernels.mkArgC (complexify u) (complexify v) (z : ℂ) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      simp [Hilbert16.BoxKernels.mkArg, Hilbert16.BoxKernels.mkArgC, complexify]
  · simp [Hilbert16.BoxKernels.mkArg, Hilbert16.BoxKernels.mkArgC, complexify]

private theorem complexify_re_eq {n : ℕ} (z : ComplexSpace n) (hz : ∀ i, (z i).im = 0) :
    complexify (fun i => (z i).re) = z := by
  funext i
  exact Complex.ext (by simp [complexify]) (by simpa [complexify] using (hz i).symm)

/- Proof sketch. The argument `argAt` is a complexified real point of the base box; the readings
`pot` at the zeroed argument, `rest` and `shift` are real there (`pot_real`, `rest_real`,
`shift_real`), so `ratioA = rest / (pot₀ · shift)` is the real quotient. The clock `wAt` and the
invariant `gammaAt` are `|A| T` times `Re pot₀ · Re shift` and `Re rest`, so cancelling `|A| T ≠ 0`
(`N.amplitude_nonzero`, `P.positive_clock`) gives the same quotient for `γ / w`. -/
private theorem ratioA_eq_ratio {V : PolynomialVectorField} {curve : ℝ → Plane}
    {start finish : ℝ} (h : ResidualPath Rd V curve start finish) {t : ℝ}
    (ht : t ∈ Icc start finish) :
    ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve t) =
      ((Rd.gammaAt V curve t / Rd.wAt V curve t : ℝ) : ℂ) := by
  set p : Space a := A.parameter V with hp
  set y : Plane := chartAlong P V curve t with hy
  set x : Space (N.factor.ordinaryCount + N.profiles.count + 1) :=
    Hilbert16.BoxKernels.mkArg (N.factor.ordinary p) (N.profiles.value p y.1 y.2) 0 with hx
  have harg : argAt N V curve t = complexify x := rfl
  have hbox : argAt N V curve t ∈ baseBoxC (complexify ω₀) ρ₁ := h.box t ht
  have hxbox : complexify x ∈ baseBoxC (complexify ω₀) ρ₁ := by rw [← harg]; exact hbox
  have hρ₁ : 0 < ρ₁ := lt_of_le_of_lt (norm_nonneg _) hbox.2
  have hw0 : zeroProfA (argAt N V curve t) ∈ baseBoxC (complexify ω₀) ρ₁ :=
    zeroProfA_mem hρ₁ hbox
  have hz0 : ∀ i, (zeroProfA (argAt N V curve t) i).im = 0 := by
    intro i
    refine Fin.addCases (fun m => ?_) (fun m => ?_) i
    · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
      · simp [zeroProfA, mkArgC, argOrdC, argAt, annArgC, complexify]
      · simp [zeroProfA, mkArgC]
    · simp [zeroProfA, mkArgC, argAt, annArgC, complexify]
  have hpotIm : (Rd.pot (zeroProfA (argAt N V curve t))).im = 0 := by
    have hcr := complexify_re_eq (zeroProfA (argAt N V curve t)) hz0
    have hmem : complexify (fun i => (zeroProfA (argAt N V curve t) i).re) ∈
        baseBoxC (complexify ω₀) ρ₁ := by rw [hcr]; exact hw0
    have h := Rd.pot_real (fun i => (zeroProfA (argAt N V curve t) i).re) hmem
    rwa [hcr] at h
  have hrestIm : (Rd.rest (argAt N V curve t)).im = 0 := by
    rw [harg]
    exact Rd.rest_real x hxbox
  have hshiftIm : (Rd.shift (argAt N V curve t)).im = 0 := by
    rw [harg]
    exact Rd.shift_real x hxbox
  have hpotR : Rd.pot (zeroProfA (argAt N V curve t)) =
      ((Rd.pot (zeroProfA (argAt N V curve t))).re : ℂ) := by
    apply Complex.ext <;> simp [hpotIm]
  have hrestR : Rd.rest (argAt N V curve t) =
      ((Rd.rest (argAt N V curve t)).re : ℂ) := by
    apply Complex.ext <;> simp [hrestIm]
  have hshiftR : Rd.shift (argAt N V curve t) =
      ((Rd.shift (argAt N V curve t)).re : ℂ) := by
    apply Complex.ext <;> simp [hshiftIm]
  have hgw : Rd.gammaAt V curve t / Rd.wAt V curve t =
      (Rd.rest (argAt N V curve t)).re /
        ((Rd.pot (zeroProfA (argAt N V curve t))).re *
          (Rd.shift (argAt N V curve t)).re) := by
    have hamp : |N.amplitude (A.parameter V)| ≠ 0 := by
      refine abs_ne_zero.mpr ?_
      simpa only [append_castAdd_param] using
        N.amplitude_nonzero (Fin.append (A.parameter V) (planeCoordinates (curve t)))
          (h.region t ht)
    have hT : (chartAlong P V curve t).1 ≠ 0 :=
      (P.positive_clock _ (h.region t ht)).ne'
    simp only [AnnularResidual.gammaAt, AnnularResidual.wAt]
    field_simp
  have hratioC : ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve t) =
      (((Rd.rest (argAt N V curve t)).re /
        ((Rd.pot (zeroProfA (argAt N V curve t))).re *
          (Rd.shift (argAt N V curve t)).re) : ℝ) : ℂ) := by
    unfold ratioA
    conv_lhs => rw [hrestR, hpotR, hshiftR, ← Complex.ofReal_mul, ← Complex.ofReal_div]
  rw [hratioC, hgw]

/- Proof sketch. Positivity: `wAt = |A| T Re pot₀ Re shift` with `|A| ≠ 0`
(`N.amplitude_nonzero`), `T > 0` (`P.positive_clock`), `Re pot₀ ≥ 1/2` (`base_eq` turns the
potential at the zeroed argument into `diagInput` there and `diag_near` bounds it by `1/2`) and
`Re shift ≥ 1/2` (`shift_near`). Ratio: `γ / w = ratioA` (`ratioA_eq_ratio`), so by `ratio_size`
and `h.small` its modulus is at most `C · ‖argProfC‖ < min ρ₃ (1/2) ≤ 1/2` when `C > 0`, and
`= 0` when `C ≤ 0`. -/
private theorem wAt_pos_local {V : PolynomialVectorField} {curve : ℝ → Plane}
    {start finish : ℝ} (h : ResidualPath Rd V curve start finish) {t : ℝ}
    (ht : t ∈ Icc start finish) :
    0 < Rd.wAt V curve t ∧ |Rd.gammaAt V curve t / Rd.wAt V curve t| < 1 / 2 := by
  have hbox : argAt N V curve t ∈ baseBoxC (complexify ω₀) ρ₁ := h.box t ht
  have hρ₁ : 0 < ρ₁ := lt_of_le_of_lt (norm_nonneg _) hbox.2
  have hw0 : zeroProfA (argAt N V curve t) ∈ baseBoxC (complexify ω₀) ρ₁ :=
    zeroProfA_mem hρ₁ hbox
  have hpos : 0 < Rd.wAt V curve t := by
    have hamp : N.amplitude (A.parameter V) ≠ 0 := by
      simpa only [append_castAdd_param] using
        N.amplitude_nonzero (Fin.append (A.parameter V) (planeCoordinates (curve t)))
          (h.region t ht)
    have hT : 0 < (chartAlong P V curve t).1 := P.positive_clock _ (h.region t ht)
    have hpot : (1 / 2 : ℝ) ≤ (Rd.pot (zeroProfA (argAt N V curve t))).re := by
      have heq := Rd.base_eq (argAt N V curve t) hbox
      have hd := Rd.diag_near (zeroProfA (argAt N V curve t)) hw0
      have hre : |(Rd.pot (zeroProfA (argAt N V curve t))).re - 1| ≤ 1 / 2 := by
        calc |(Rd.pot (zeroProfA (argAt N V curve t))).re - 1|
            = |(Hilbert16.PowerAnnuli.diagInput N.factor.field.value
                N.profiles.statePower (zeroProfA (argAt N V curve t))).re - 1| := by
                rw [heq]
          _ ≤ ‖Hilbert16.PowerAnnuli.diagInput N.factor.field.value N.profiles.statePower
                (zeroProfA (argAt N V curve t)) - 1‖ := by
                simpa using Complex.abs_re_le_norm (Hilbert16.PowerAnnuli.diagInput
                  N.factor.field.value N.profiles.statePower
                  (zeroProfA (argAt N V curve t)) - 1)
          _ ≤ 1 / 2 := hd
      have := (abs_le.mp hre).1
      linarith only [this]
    have hshift : (1 / 2 : ℝ) ≤ (Rd.shift (argAt N V curve t)).re := by
      have hn := Rd.shift_near (argAt N V curve t) hbox
      have hre : |(Rd.shift (argAt N V curve t)).re - 1| ≤ 1 / 2 := by
        refine le_trans ?_ hn
        simpa using Complex.abs_re_le_norm (Rd.shift (argAt N V curve t) - 1)
      have := (abs_le.mp hre).1
      linarith only [this]
    simp only [AnnularResidual.wAt]
    exact mul_pos (mul_pos (mul_pos (abs_pos.mpr hamp) hT)
      (lt_of_lt_of_le (by norm_num) hpot)) (lt_of_lt_of_le (by norm_num) hshift)
  refine ⟨hpos, ?_⟩
  have hratio := ratioA_eq_ratio Rd h ht
  have hnorm : |Rd.gammaAt V curve t / Rd.wAt V curve t| =
      ‖ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve t)‖ := by
    rw [hratio, Complex.norm_real, Real.norm_eq_abs]
  have hsize := Rd.ratio_size (argAt N V curve t) hbox
  have hsmall := h.small t ht
  rw [hnorm]
  by_cases hC : C ≤ 0
  · have hzero : ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve t) = 0 := by
      have hle : C * ‖argProfC (argAt N V curve t)‖ ≤ 0 := by
        have hnn := norm_nonneg (argProfC (argAt N V curve t))
        nlinarith only [hC, hnn]
      have hb := le_trans hsize hle
      exact norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))
    rw [hzero, norm_zero]
    norm_num
  · have hCpos : 0 < C := lt_of_not_ge hC
    have hminpos : 0 < min ρ₃ (1 / 2) := by
      have hp : 0 < min ρ₃ (1 / 2) / C := lt_of_le_of_lt (norm_nonneg _) hsmall
      have hm := mul_pos hp hCpos
      rwa [div_mul_cancel₀ _ hCpos.ne'] at hm
    calc ‖ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve t)‖
        ≤ C * ‖argProfC (argAt N V curve t)‖ := hsize
      _ < C * (min ρ₃ (1 / 2) / C) := mul_lt_mul_of_pos_left hsmall hCpos
      _ = min ρ₃ (1 / 2) := by field_simp
      _ ≤ 1 / 2 := min_le_right _ _

private theorem actInc_sub {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (h : ResidualPath Rd V curve start finish) {u v : ℝ} (hu : u ∈ Icc start finish)
    (hv : v ∈ Icc start finish) (hsv : start ∈ Icc start finish) :
    Rd.actInc V curve start u - Rd.actInc V curve start v =
      Rd.wAt V curve u - Rd.wAt V curve v +
        Rd.gammaAt V curve start * Real.log (Rd.wAt V curve u / Rd.wAt V curve v) := by
  have hpu : 0 < Rd.wAt V curve u := (wAt_pos_local Rd h hu).1
  have hpv : 0 < Rd.wAt V curve v := (wAt_pos_local Rd h hv).1
  have hps : 0 < Rd.wAt V curve start := (wAt_pos_local Rd h hsv).1
  simp only [AnnularResidual.actInc]
  rw [Real.log_div (ne_of_gt hpu) (ne_of_gt hpv),
    Real.log_div (ne_of_gt hpu) (ne_of_gt hps),
    Real.log_div (ne_of_gt hpv) (ne_of_gt hps)]
  ring

private theorem innerTime_ofReal (σ : Bool) (t : ℝ) :
    innerTime σ ((t : ℝ) : ℂ) = (((if σ then t else 1 - t) : ℝ) : ℂ) := by
  cases σ <;> simp [innerTime]

/- Proof outline. Write `w = wAt`, `γ = gammaAt γ α`, `A = actInc α`, `t_in = lyIn σ t₁ t₂`,
`Y = w s / w t_in`, `δ = γ / w t_in`, `L = lyLen α t₁ t₂`, `M' = L / w t_in` and
`τ' = if σ then τ else 1 - τ`. From `hsign` the length is `L = sgnB σ (A t₂ - A t₁)`, and the
fraction condition gives `A s - A t_in = τ' L`. Since `γ` is constant along the passage
(`gamma_const`) and `w` is positive there, dividing `A s - A t_in = w s - w t_in +
γ log (w s / w t_in)` (`Real.log_div`) by `w t_in` gives `Y + δ log Y = 1 + M' τ'`.
The passage estimates `w > 0` and `|γ / w| < 1/2` (`wAt_pos_local`) give `Y > 2 |δ|`, hence
`Y > 1/2`: otherwise `Y + δ log Y < 1`, because `log Y ≤ 0` for `δ ≥ 0` and
`log (1 / Y) ≤ 1 / Y - 1` for `δ < 0`. The map `t ↦ exp t + δ t` is strictly monotone on
`Ioi (-log 2)` (`strictMonoOn_boundedLogAction`), so `log Y` is the root defining
`boundedActionTime (δ, M') τ'` (`boundedLogActionRoot_spec`); `complexActionTime_real` then
transfers the real identity to the holomorphic coordinate. -/
/-- At a time of a residual layer passage whose action is the fraction `τ` of the way from
`t₁` to `t₂`, the holomorphic action coordinate at `(γ / w_in, L / w_in)` and the inner clock is the
action ratio `w / w_in`. Source: 10-terminal.tex:333-347, 519-530. -/
theorem AnnularResidual.ly_action_time (hc : N.clockPower = 1) (hm : N.statePower = 1)
    {V : PolynomialVectorField} {γ : ℝ → Plane} {α β : ℝ} (h : ResidualPath Rd V γ α β)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc α β) (ht₂ : t₂ ∈ Icc α β) (h₁₂ : t₁ < t₂) (σ : Bool)
    (hsign : 0 < sgnB σ * (Rd.actInc V γ α t₂ - Rd.actInc V γ α t₁))
    (hδ : |Rd.gammaAt V γ α / Rd.wAt V γ (AnnularResidual.lyIn σ t₁ t₂)| < 1 / 4)
    {s τ : ℝ} (hs : s ∈ Icc t₁ t₂) (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hsτ : Rd.actInc V γ α s =
      Rd.actInc V γ α t₁ + τ * (Rd.actInc V γ α t₂ - Rd.actInc V γ α t₁)) :
    complexActionTime
      ((((Rd.gammaAt V γ α / Rd.wAt V γ (AnnularResidual.lyIn σ t₁ t₂) : ℝ) : ℂ),
        ((Rd.lyLen V γ α t₁ t₂ / Rd.wAt V γ (AnnularResidual.lyIn σ t₁ t₂) : ℝ) : ℂ)),
        innerTime σ (τ : ℂ)) =
      ((Rd.wAt V γ s / Rd.wAt V γ (AnnularResidual.lyIn σ t₁ t₂) : ℝ) : ℂ) := by
  have _ := h₁₂
  set win : ℝ := Rd.wAt V γ (AnnularResidual.lyIn σ t₁ t₂) with hwin
  set gam : ℝ := Rd.gammaAt V γ α with hgam
  set L : ℝ := Rd.lyLen V γ α t₁ t₂ with hL
  set Aa : ℝ → ℝ := fun t => Rd.actInc V γ α t with hAa
  set tau' : ℝ := if σ then τ else 1 - τ with htau'
  set Y : ℝ := Rd.wAt V γ s / win with hY
  set dd : ℝ := gam / win with hdd
  set MM : ℝ := L / win with hMM
  have hαβ : α ≤ β := le_trans ht₁.1 ht₁.2
  have hα : α ∈ Icc α β := ⟨le_rfl, hαβ⟩
  have hin : AnnularResidual.lyIn σ t₁ t₂ ∈ Icc α β := by
    cases σ
    · simpa [AnnularResidual.lyIn] using ht₂
    · simpa [AnnularResidual.lyIn] using ht₁
  have hsβ : s ∈ Icc α β := ⟨le_trans ht₁.1 hs.1, le_trans hs.2 ht₂.2⟩
  have hanch := wAt_pos_local Rd h hsβ
  have hwinpos : 0 < win := (wAt_pos_local Rd h hin).1
  have hwinne : win ≠ 0 := hwinpos.ne'
  have hδin : |dd| < 1 / 4 := by rw [hdd, hgam, hwin]; exact hδ
  -- the action identity
  have hAs : Aa s = Aa t₁ + τ * (Aa t₂ - Aa t₁) := by rw [hAa]; exact hsτ
  have hLabs : L = |Aa t₂ - Aa t₁| := by simp only [hL, hAa, AnnularResidual.lyLen]
  have hact : Aa s - Aa (AnnularResidual.lyIn σ t₁ t₂) = tau' * L := by
    have hsgn : 0 < sgnB σ * (Aa t₂ - Aa t₁) := by rw [hAa]; exact hsign
    by_cases hσ : σ = true
    · have hb : sgnB σ = 1 := by rw [hσ]; rfl
      have hsgn' : (0 : ℝ) < Aa t₂ - Aa t₁ := by rw [hb, one_mul] at hsgn; exact hsgn
      have hLp : L = Aa t₂ - Aa t₁ := by rw [hLabs]; exact abs_of_pos hsgn'
      have ht' : tau' = τ := by rw [htau', hσ]; simp
      have hly : AnnularResidual.lyIn σ t₁ t₂ = t₁ := by rw [hσ]; rfl
      rw [hly, ht', hLp]
      linarith only [hAs]
    · have hσf : σ = false := by cases σ <;> simp_all
      have hb : sgnB σ = -1 := by rw [hσf]; rfl
      have hsgn' : Aa t₂ - Aa t₁ < 0 := by
        rw [hb, neg_one_mul] at hsgn
        exact neg_pos.mp hsgn
      have hLn : L = -(Aa t₂ - Aa t₁) := by rw [hLabs]; exact abs_of_neg hsgn'
      have ht' : tau' = 1 - τ := by rw [htau', hσf]; simp
      have hly : AnnularResidual.lyIn σ t₁ t₂ = t₂ := by rw [hσf]; rfl
      rw [hly, ht', hLn]
      linarith only [hAs]
  have hγin : Rd.gammaAt V γ (AnnularResidual.lyIn σ t₁ t₂) = gam := by
    rw [hgam]
    exact Rd.gamma_const hc hm h _ hin α hα
  have hdiff : Rd.actInc V γ α s - Rd.actInc V γ α (AnnularResidual.lyIn σ t₁ t₂) =
      Rd.wAt V γ s - win + gam * Real.log (Rd.wAt V γ s / win) := by
    have h := actInc_sub Rd h hsβ hin hα
    simpa only [← hwin, ← hgam] using h
  have h1' : (Aa s - Aa (AnnularResidual.lyIn σ t₁ t₂)) / win = Y - 1 + dd * Real.log Y := by
    rw [hAa, hdiff]
    simp only [hY, hdd]
    field_simp
  have h1'' : (Aa s - Aa (AnnularResidual.lyIn σ t₁ t₂)) / win = tau' * MM := by
    rw [hact]
    simp only [hMM]
    field_simp
  have hkey : Y + dd * Real.log Y = 1 + MM * tau' := by
    have h : Y - 1 + dd * Real.log Y = tau' * MM := by rw [← h1', h1'']
    linarith only [h, mul_comm tau' MM]
  -- the two comparison points lie above `|δ|`
  have hYpos : 0 < Y := by rw [hY]; exact div_pos hanch.1 hwinpos
  have hYgt : 2 * |dd| < Y := by
    have hws : 0 < Rd.wAt V γ s := hanch.1
    have hγs : Rd.gammaAt V γ s = gam := by
      rw [hgam]
      exact Rd.gamma_const hc hm h s hsβ α hα
    have hratio : |dd| / Y = |Rd.gammaAt V γ s / Rd.wAt V γ s| := by
      rw [hdd, hY, abs_div, abs_div, abs_of_pos hwinpos, abs_of_pos hws, hγs]
      field_simp
    have hh : |dd| / Y < 1 / 2 := by rw [hratio]; exact hanch.2
    have h3 : |dd| < Y / 2 := by
      rw [div_lt_iff₀ hYpos] at hh
      linarith only [hh]
    linarith only [h3]
  have hMMnonneg : 0 ≤ MM := by
    rw [hMM]; exact div_nonneg (abs_nonneg _) hwinpos.le
  have htau'nonneg : 0 ≤ tau' := by
    rw [htau']
    split <;> linarith [hτ.1, hτ.2]
  have hu : (3 / 4 : ℝ) < 1 + MM * tau' := by
    have := mul_nonneg hMMnonneg htau'nonneg
    linarith only [this]
  -- the ratio sits above one half, so the positive branch is the log-branch root
  have hYhalf : (1 / 2 : ℝ) < Y := by
    by_contra hnot
    have hle : Y ≤ 1 / 2 := le_of_not_gt hnot
    have hddlt : |dd| < Y / 2 := by linarith only [hYgt]
    have hlt : Y + dd * Real.log Y < 1 := by
      by_cases hdd0 : 0 ≤ dd
      · have hlogY : Real.log Y ≤ 0 := Real.log_nonpos hYpos.le (by linarith only [hle])
        have hb : dd * Real.log Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hdd0 hlogY
        linarith only [hb, hle]
      · push_neg at hdd0
        have hY1 : 0 < 1 / Y := by positivity
        have hlog : Real.log Y = -Real.log (1 / Y) := by
          rw [one_div, Real.log_inv, neg_neg]
        have hne : (1 : ℝ) / Y ≠ 1 := by
          intro hc
          have hYeq1 : Y = 1 := by
            field_simp at hc
            linarith only [hc]
          linarith only [hYeq1, hle]
        have hloglt : Real.log (1 / Y) < 1 / Y - 1 := Real.log_lt_sub_one_of_pos hY1 hne
        have hdpos : 0 < |dd| := abs_pos.mpr (ne_of_lt hdd0)
        have hb : dd * Real.log Y = |dd| * Real.log (1 / Y) := by
          rw [hlog, abs_of_neg hdd0]; ring
        have hbnd : |dd| * Real.log (1 / Y) < 1 / 2 := by
          have h1 := mul_lt_mul_of_pos_left hloglt hdpos
          have h2 : |dd| * (1 / Y - 1) = |dd| / Y - |dd| := by
            field_simp
          have h3 : |dd| / Y < 1 / 2 := by
            rw [div_lt_iff₀ hYpos]
            linarith only [hddlt]
          rw [h2] at h1
          linarith only [h1, h3, hdpos]
        rw [hb]
        linarith only [hbnd, hle]
    have hge : 1 ≤ 1 + MM * tau' := by
      have hmul := mul_nonneg hMMnonneg htau'nonneg
      linarith only [hmul]
    linarith only [hkey, hlt, hge]
  have hlogY : -Real.log 2 < Real.log Y := by
    rw [← Real.exp_lt_exp (x := -Real.log 2) (y := Real.log Y), Real.exp_log hYpos,
      exp_neg_log_two]
    exact hYhalf
  have hbounded : boundedLogAction dd (Real.log Y) = 1 + MM * tau' := by
    simp only [boundedLogAction, Real.exp_log hYpos]
    exact hkey
  have hYeq : Y = boundedActionTime (dd, MM) tau' := by
    have hspec := boundedLogActionRoot_spec dd (1 + MM * tau') hδin hu
    have hroot : Real.log Y = boundedLogActionRoot dd (1 + MM * tau') :=
      (strictMonoOn_boundedLogAction dd hδin).injOn hlogY hspec.1
        (hbounded.trans hspec.2.symm)
    simp only [boundedActionTime, boundedActionArgument, boundedActionCoordinate,
      boundedActionLogCoordinate]
    rw [← hroot, Real.exp_log hYpos]
  -- assemble
  have hdom : (((dd, MM) : ℝ × ℝ), tau') ∈ boundedActionTimeDomain := ⟨hδin, hu⟩
  have hct := complexActionTime_real (((dd, MM) : ℝ × ℝ), tau') hdom
  have harg : ((((gam / win : ℝ) : ℂ), ((L / win : ℝ) : ℂ)), innerTime σ ((τ : ℝ) : ℂ)) =
      actionComplexify (((dd, MM) : ℝ × ℝ), tau') := by
    simp only [actionComplexify, ← hdd, ← hMM, ← htau', innerTime_ofReal]
  rw [harg, hct, ← hYeq, hY]

end Hilbert16.PowerAnnuli
