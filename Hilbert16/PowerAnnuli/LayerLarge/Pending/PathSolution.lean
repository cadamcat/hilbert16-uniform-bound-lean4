import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.BoxPath
import Hilbert16.BoxKernels.PowerNozero.Family
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.Additive.AdditivePoint
import Hilbert16.PowerAnnuli.Additive.AdditiveSpec
import Hilbert16.PowerAnnuli.Additive.Pending.ActionDeriv
import Hilbert16.PowerAnnuli.Additive.Pending.GammaConst
import Hilbert16.PowerAnnuli.Additive.Pending.ResidFlow
import Hilbert16.PowerAnnuli.Additive.Pending.ResidualDeriv
import Hilbert16.PowerAnnuli.Additive.ResidualBase
import Hilbert16.PowerAnnuli.Additive.ResidualLemmas
import Hilbert16.PowerAnnuli.Additive.ResidualPath
import Hilbert16.PowerAnnuli.AnnularDiagonal
import Hilbert16.PowerAnnuli.LayerLarge.Field
import Hilbert16.PowerAnnuli.LayerLarge.FieldDefs
import Hilbert16.PowerAnnuli.LayerLarge.Pending.LyActionRoom
import Hilbert16.PowerAnnuli.LayerLarge.Pending.LyActionTime
import Hilbert16.PowerAnnuli.LayerLarge.Pending.LyDomainOpen
import Hilbert16.PowerAnnuli.LayerLarge.Pending.LyLargerRoom
import Hilbert16.PowerAnnuli.LayerLarge.Pending.LyValueAnalytic
import Hilbert16.PowerAnnuli.LayerLarge.Pending.LyValueReal
import Hilbert16.PowerAnnuli.LayerLarge.Point
import Hilbert16.PowerAnnuli.LayerLarge.RoomDefs
import Hilbert16.PowerAnnuli.LayerLarge.Spec
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LayerSolution
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.ZeroBase
import Hilbert16.TerminalModels.BoundedActionRoot
import Hilbert16.TerminalModels.BoundedActionTime
import Hilbert16.TerminalModels.ComplexActionProfiles
import Hilbert16.TerminalModels.ComplexActionTime
/-!
# Residual layer passages along actual paths: `ly_path_solution`
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.TerminalModels
open Hilbert16.BoxKernels (sgnB argOrdC argProfC mkArgC normalized_clock mkArg argOrd argProf
  baseBoxC polyC)

set_option maxHeartbeats 8000000
set_option maxRecDepth 2048

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : AnnulusData P ε} {ω₀ : Space N.factor.ordinaryCount}

/-- Along an actual residual path, between times `t₁ < t₂` whose action moves
in the orientation `σ`, with admitted residual layer point and residual below
the state radius, the normalized residual solves the residual layer equation
from `ζ(t₁)` to `ζ(t₂)`. Source: 10-terminal.tex:519-530. -/
private lemma residCharge_eq (D : ℕ) (q : ℚ) (hD : 0 < D) (hq : q ≠ 0)
    (hden : ((D : ℚ) * q).den = 1) :
    (chargeOf D q : ℝ) = (D : ℝ) * |(q : ℝ)| := by
  let r : ℚ := (D : ℚ) * |q|
  have hrden : r.den = 1 := by
    by_cases hqpos : 0 ≤ q
    · simpa [r, abs_of_nonneg hqpos] using hden
    · have hqneg : q < 0 := lt_of_not_ge hqpos
      have hr : r = -((D : ℚ) * q) := by
        dsimp [r]
        rw [abs_of_neg hqneg]
        ring
      rw [hr, Rat.den_neg_eq_den, hden]
  have hrpos : 0 < r := by
    dsimp [r]
    exact mul_pos (by exact_mod_cast hD) (abs_pos.mpr hq)
  have hnum : (r.num : ℚ) = r := (Rat.den_eq_one_iff r).mp hrden
  have hnumpos : 0 < r.num := Rat.num_pos.mpr hrpos
  have hceil : ⌈r⌉ = r.num := by
    calc
      ⌈r⌉ = ⌈(r.num : ℚ)⌉ := congrArg (fun x : ℚ => ⌈x⌉) hnum.symm
      _ = r.num := Int.ceil_intCast r.num
  have hcastInt : (r.num.toNat : ℤ) = r.num := Int.toNat_of_nonneg hnumpos.le
  have hnatpos : 0 < r.num.toNat := by
    have hne : r.num.toNat ≠ 0 := by
      intro hzero
      have hzeroInt : (r.num.toNat : ℤ) = 0 := by exact_mod_cast hzero
      rw [hcastInt] at hzeroInt
      exact hnumpos.ne' hzeroInt
    exact Nat.pos_iff_ne_zero.mpr hne
  have hcharge : chargeOf D q = r.num.toNat := by
    unfold chargeOf
    rw [show ((D : ℚ) * |q|) = r by rfl, hceil]
    exact max_eq_right (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hnatpos))
  have hcast : (r.num.toNat : ℚ) = r := by
    calc
      (r.num.toNat : ℚ) = ((r.num.toNat : ℤ) : ℚ) := by norm_cast
      _ = (r.num : ℚ) := by rw [hcastInt]
      _ = r := hnum
  have hrreal : (r : ℝ) = (D : ℝ) * |(q : ℝ)| := by
    simp [r, Rat.cast_abs]
  rw [hcharge, ← hrreal]
  exact_mod_cast hcast

private lemma realExp_mul_three (x y z : ℝ) :
    Real.exp x * Real.exp y * Real.exp z = Real.exp (x + y + z) := by
  calc
    Real.exp x * Real.exp y * Real.exp z = Real.exp x * (Real.exp y * Real.exp z) := by ring
    _ = Real.exp x * Real.exp (y + z) :=
      congrArg (fun t : ℝ => Real.exp x * t) (Real.exp_add y z).symm
    _ = Real.exp (x + (y + z)) := (Real.exp_add x (y + z)).symm
    _ = Real.exp (x + y + z) := by congr 1 <;> ring

private theorem sgnB_mul_abs {κ : Bool} {B : ℝ} (h : 0 < sgnB κ * B) : sgnB κ * B = |B| := by
  cases κ
  · simp only [sgnB, Bool.false_eq_true, ite_false, neg_mul, one_mul] at h ⊢
    rw [abs_of_neg (by linarith)]
  · simp only [sgnB, ite_true, one_mul] at h ⊢
    rw [abs_of_pos h]

private theorem side_mul_neg {κ σ : Bool} {b : ℝ} (h : (sgnB κ * sgnB σ) * b < 0) :
    (sgnB κ * sgnB σ) * b = -|b| := by
  have hs : sgnB κ * sgnB σ = 1 ∨ sgnB κ * sgnB σ = -1 := by
    cases κ <;> cases σ <;> simp [sgnB]
  rcases hs with hs | hs
  · rw [hs, one_mul] at h ⊢
    rw [abs_of_neg h]
    ring
  · rw [hs, neg_one_mul] at h ⊢
    have hb : 0 < b := by linarith
    rw [abs_of_pos hb]

private theorem side_mul_pos {κ σ : Bool} {b : ℝ} (h : 0 < (sgnB κ * sgnB σ) * b) :
    (sgnB κ * sgnB σ) * b = |b| := by
  have hs : sgnB κ * sgnB σ = 1 ∨ sgnB κ * sgnB σ = -1 := by
    cases κ <;> cases σ <;> simp [sgnB]
  rcases hs with hs | hs
  · rw [hs, one_mul] at h ⊢
    rw [abs_of_pos h]
  · rw [hs, neg_one_mul] at h ⊢
    have hb : b < 0 := by linarith
    rw [abs_of_neg hb]

private theorem complexify_re_eq {n : ℕ} (z : ComplexSpace n) (hz : ∀ i, (z i).im = 0) :
    complexify (fun i => (z i).re) = z := by
  funext i
  exact Complex.ext (by simp [complexify]) (by simpa [complexify] using (hz i).symm)

private theorem ratioA_eq_gamma {ρ₁ ρ₃ Mr Cr : ℝ} (Rd : AnnResidual N ω₀ ρ₁ ρ₃ Mr Cr)
    {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (h : ResidualPath Rd V curve start finish) {t : ℝ} (ht : t ∈ Icc start finish) :
    ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve t) =
      ((Rd.gammaAt V curve t / Rd.wAt V curve t : ℝ) : ℂ) := by
  set p : Space a := A.parameter V with hp
  set y : Plane := chartAlong P V curve t with hy
  set x : Space (N.factor.ordinaryCount + N.profiles.count + 1) :=
    mkArg (N.factor.ordinary p) (N.profiles.value p y.1 y.2) 0 with hx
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
    have hreal := Rd.pot_real (fun i => (zeroProfA (argAt N V curve t) i).re) hmem
    rwa [hcr] at hreal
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

private theorem wAt_pos_path {ρ₁ ρ₃ Mr Cr : ℝ} (Rd : AnnResidual N ω₀ ρ₁ ρ₃ Mr Cr)
    {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (h : ResidualPath Rd V curve start finish) {t : ℝ} (ht : t ∈ Icc start finish) :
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
            = |(diagInput N.factor.field.value N.profiles.statePower
                (zeroProfA (argAt N V curve t))).re - 1| := by
                rw [heq]
          _ ≤ ‖diagInput N.factor.field.value N.profiles.statePower
                (zeroProfA (argAt N V curve t)) - 1‖ := by
                simpa using Complex.abs_re_le_norm (diagInput N.factor.field.value
                  N.profiles.statePower (zeroProfA (argAt N V curve t)) - 1)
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
  have hratio := ratioA_eq_gamma Rd h ht
  have hnorm : |Rd.gammaAt V curve t / Rd.wAt V curve t| =
      ‖ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve t)‖ := by
    rw [hratio, Complex.norm_real, Real.norm_eq_abs]
  have hsize := Rd.ratio_size (argAt N V curve t) hbox
  have hsmall := h.small t ht
  rw [hnorm]
  by_cases hC : Cr ≤ 0
  · have hzero : ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve t) = 0 := by
      have hle : Cr * ‖argProfC (argAt N V curve t)‖ ≤ 0 := by
        have hnn := norm_nonneg (argProfC (argAt N V curve t))
        nlinarith only [hC, hnn]
      have hb := le_trans hsize hle
      exact norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))
    rw [hzero, norm_zero]
    norm_num
  · have hCpos : 0 < Cr := lt_of_not_ge hC
    have hminpos : 0 < min ρ₃ (1 / 2) := by
      have hp : 0 < min ρ₃ (1 / 2) / Cr := lt_of_le_of_lt (norm_nonneg _) hsmall
      have hm := mul_pos hp hCpos
      rwa [div_mul_cancel₀ _ hCpos.ne'] at hm
    calc ‖ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve t)‖
        ≤ Cr * ‖argProfC (argAt N V curve t)‖ := hsize
      _ < Cr * (min ρ₃ (1 / 2) / Cr) := mul_lt_mul_of_pos_left hsmall hCpos
      _ = min ρ₃ (1 / 2) := by field_simp
      _ ≤ 1 / 2 := min_le_right _ _

private theorem actInc_sub_path {ρ₁ ρ₃ Mr Cr : ℝ} (Rd : AnnResidual N ω₀ ρ₁ ρ₃ Mr Cr)
    {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (h : ResidualPath Rd V curve start finish) {u v : ℝ} (hu : u ∈ Icc start finish)
    (hv : v ∈ Icc start finish) (hsv : start ∈ Icc start finish) :
    Rd.actInc V curve start u - Rd.actInc V curve start v =
      Rd.wAt V curve u - Rd.wAt V curve v +
        Rd.gammaAt V curve start * Real.log (Rd.wAt V curve u / Rd.wAt V curve v) := by
  have hpu : 0 < Rd.wAt V curve u := (wAt_pos_path Rd h hu).1
  have hpv : 0 < Rd.wAt V curve v := (wAt_pos_path Rd h hv).1
  have hps : 0 < Rd.wAt V curve start := (wAt_pos_path Rd h hsv).1
  simp only [AnnularResidual.actInc]
  rw [Real.log_div (ne_of_gt hpu) (ne_of_gt hpv),
    Real.log_div (ne_of_gt hpu) (ne_of_gt hps),
    Real.log_div (ne_of_gt hpv) (ne_of_gt hps)]
  ring

private theorem actInc_deriv_path {ρ₁ ρ₃ Mr Cr : ℝ} (Rd : AnnResidual N ω₀ ρ₁ ρ₃ Mr Cr)
    {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (h : ResidualPath Rd V curve start finish) {tr s : ℝ}
    (htr : tr ∈ Icc start finish) (hs : s ∈ Icc start finish) {w' : ℝ}
    (hw' : HasDerivAt (Rd.wAt V curve) w' s) :
    HasDerivAt (Rd.actInc V curve tr)
      (w' * (1 + Rd.gammaAt V curve tr / Rd.wAt V curve s)) s := by
  have hws : 0 < Rd.wAt V curve s := (wAt_pos_path Rd h hs).1
  have hwtr : 0 < Rd.wAt V curve tr := (wAt_pos_path Rd h htr).1
  have hdiv : HasDerivAt (fun u => Rd.wAt V curve u / Rd.wAt V curve tr)
      (w' / Rd.wAt V curve tr) s := hw'.div_const _
  have hlog : HasDerivAt (fun u => Real.log (Rd.wAt V curve u / Rd.wAt V curve tr))
      ((w' / Rd.wAt V curve tr) / (Rd.wAt V curve s / Rd.wAt V curve tr)) s :=
    hdiv.log (div_ne_zero hws.ne' hwtr.ne')
  have hlogd : HasDerivAt (fun u => Real.log (Rd.wAt V curve u / Rd.wAt V curve tr))
      (w' / Rd.wAt V curve s) s :=
    hlog.congr_deriv (by field_simp [hws.ne', hwtr.ne'])
  have hfun : HasDerivAt (fun u => Rd.wAt V curve u - Rd.wAt V curve tr +
      Rd.gammaAt V curve tr * Real.log (Rd.wAt V curve u / Rd.wAt V curve tr))
      (w' + Rd.gammaAt V curve tr * (w' / Rd.wAt V curve s)) s :=
    (hw'.sub_const _).add (hlogd.const_mul _)
  unfold AnnularResidual.actInc
  exact hfun.congr_deriv (by field_simp [hws.ne'])

private theorem slot_formula {ρ₁ ρ₃ Mr Cr : ℝ} (Rd : AnnResidual N ω₀ ρ₁ ρ₃ Mr Cr)
    {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (h : ResidualPath Rd V curve start finish) {s : ℝ} (hs : s ∈ Icc start finish)
    (j : Fin N.profiles.count) :
    Rd.slotAt V curve s j =
      N.profiles.coefficient j (A.parameter V) *
        Real.exp ((N.profiles.clockPower j : ℝ) * Real.log (chartAlong P V curve s).1 +
          (N.profiles.statePower j : ℝ) * Real.log (chartAlong P V curve s).2 +
          (N.profiles.clockPower j : ℝ) *
            Real.log (Rd.shift (argAt N V curve s)).re) := by
  let T : ℝ := (chartAlong P V curve s).1
  let U : ℝ := (chartAlong P V curve s).2
  let argR := mkArg (N.factor.ordinary (A.parameter V))
    (N.profiles.value (A.parameter V) T U) 0
  have harg : argAt N V curve s = complexify argR := rfl
  have hbox := h.box s hs
  have hprof : argProfC (argAt N V curve s) j =
      (N.profiles.value (A.parameter V) T U j : ℂ) := by
    change (((Fin.append (Fin.append (N.factor.ordinary (A.parameter V))
      (N.profiles.value (A.parameter V) T U)) (fun _ : Fin 1 => (0 : ℝ)))
        (Fin.castAdd 1 (Fin.natAdd N.factor.ordinaryCount j)) : ℝ) : ℂ) =
      ((N.profiles.value (A.parameter V) T U j : ℝ) : ℂ)
    simp only [Fin.append_left, Fin.append_right]
  have him := Rd.shift_real argR (by simpa [harg] using hbox)
  have hshiftEq : Rd.shift (argAt N V curve s) =
      ((Rd.shift (argAt N V curve s)).re : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa [harg] using him
  have hTpos : 0 < T := by
    change 0 < (P.coordinate (Fin.append (A.parameter V) (planeCoordinates (curve s)))).1
    exact P.positive_clock _ (h.region s hs)
  have hUpos : 0 < U := by
    change 0 < (P.coordinate (Fin.append (A.parameter V) (planeCoordinates (curve s)))).2
    exact N.positive_state _ (h.region s hs)
  have hshiftPos : 0 < (Rd.shift (argAt N V curve s)).re := by
    have hn := Rd.shift_near (argAt N V curve s) hbox
    have hre : |(Rd.shift (argAt N V curve s)).re - 1| ≤ 1 / 2 := by
      refine le_trans ?_ hn
      simpa using Complex.abs_re_le_norm (Rd.shift (argAt N V curve s) - 1)
    have := (abs_le.mp hre).1
    linarith
  have hpow :
      ((Real.rpow (Rd.shift (argAt N V curve s)).re (N.profiles.clockPower j : ℝ) : ℝ) : ℂ) =
        (Rd.shift (argAt N V curve s)) ^ ((N.profiles.clockPower j : ℚ) : ℂ) := by
    rw [hshiftEq]
    simpa using Complex.ofReal_cpow hshiftPos.le (N.profiles.clockPower j : ℝ)
  have hmain : Rd.slotAt V curve s j =
      N.profiles.value (A.parameter V) T U j *
        Real.rpow (Rd.shift (argAt N V curve s)).re (N.profiles.clockPower j : ℝ) := by
    unfold AnnularResidual.slotAt
    rw [hprof, ← hpow]
    simp only [Complex.re_ofReal_mul, Complex.ofReal_re]
  rw [hmain]
  dsimp [ScalarProfiles.value]
  rw [Real.rpow_def_of_pos hTpos, Real.rpow_def_of_pos hUpos, Real.rpow_def_of_pos hshiftPos]
  have hjoin := realExp_mul_three
    (Real.log T * (N.profiles.clockPower j : ℝ))
    (Real.log U * (N.profiles.statePower j : ℝ))
    (Real.log (Rd.shift (argAt N V curve s)).re * (N.profiles.clockPower j : ℝ))
  calc
    _ = N.profiles.coefficient j (A.parameter V) *
        (Real.exp (Real.log T * (N.profiles.clockPower j : ℝ)) *
          Real.exp (Real.log U * (N.profiles.statePower j : ℝ)) *
            Real.exp (Real.log (Rd.shift (argAt N V curve s)).re *
              (N.profiles.clockPower j : ℝ))) := by ring
    _ = N.profiles.coefficient j (A.parameter V) *
        Real.exp (Real.log T * (N.profiles.clockPower j : ℝ) +
          Real.log U * (N.profiles.statePower j : ℝ) +
          Real.log (Rd.shift (argAt N V curve s)).re *
            (N.profiles.clockPower j : ℝ)) := by rw [hjoin]
    _ = _ := by congr 2 <;> ring

private theorem weight_ratio {ρ₁ ρ₃ Mr Cr : ℝ} (Rd : AnnResidual N ω₀ ρ₁ ρ₃ Mr Cr)
    {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (h : ResidualPath Rd V curve start finish) {s t : ℝ}
    (hs : s ∈ Icc start finish) (ht : t ∈ Icc start finish) :
    Rd.wAt V curve s / Rd.wAt V curve t =
      ((chartAlong P V curve s).1 * (Rd.shift (argAt N V curve s)).re) /
        ((chartAlong P V curve t).1 * (Rd.shift (argAt N V curve t)).re) := by
  have hzero : zeroProfA (argAt N V curve s) = zeroProfA (argAt N V curve t) := by
    have hord : argOrdC (argAt N V curve s) = argOrdC (argAt N V curve t) := by
      funext j
      change (((Fin.append (Fin.append (N.factor.ordinary (A.parameter V))
        (N.profiles.value (A.parameter V) (chartAlong P V curve s).1
          (chartAlong P V curve s).2)) (fun _ : Fin 1 => (0 : ℝ)))
            (Fin.castAdd 1 (Fin.castAdd N.profiles.count j)) : ℝ) : ℂ) =
        (((Fin.append (Fin.append (N.factor.ordinary (A.parameter V))
          (N.profiles.value (A.parameter V) (chartAlong P V curve t).1
            (chartAlong P V curve t).2)) (fun _ : Fin 1 => (0 : ℝ)))
              (Fin.castAdd 1 (Fin.castAdd N.profiles.count j)) : ℝ) : ℂ)
      simp only [Fin.append_left]
    have hsLast : (argAt N V curve s) (Fin.last _) = 0 := by
      change (((Fin.append (Fin.append (N.factor.ordinary (A.parameter V))
        (N.profiles.value (A.parameter V) (chartAlong P V curve s).1
          (chartAlong P V curve s).2)) (fun _ : Fin 1 => (0 : ℝ)))
            (Fin.natAdd (N.factor.ordinaryCount + N.profiles.count) (0 : Fin 1)) : ℝ) : ℂ) = 0
      simp only [Fin.append_right]
      simp
    have htLast : (argAt N V curve t) (Fin.last _) = 0 := by
      change (((Fin.append (Fin.append (N.factor.ordinary (A.parameter V))
        (N.profiles.value (A.parameter V) (chartAlong P V curve t).1
          (chartAlong P V curve t).2)) (fun _ : Fin 1 => (0 : ℝ)))
            (Fin.natAdd (N.factor.ordinaryCount + N.profiles.count) (0 : Fin 1)) : ℝ) : ℂ) = 0
      simp only [Fin.append_right]
      simp
    unfold zeroProfA
    rw [hord, hsLast, htLast]
  have hpot : (Rd.pot (zeroProfA (argAt N V curve s))).re =
      (Rd.pot (zeroProfA (argAt N V curve t))).re := by
    rw [hzero]
  have hpotPos : 0 < (Rd.pot (zeroProfA (argAt N V curve t))).re := by
    have hw := h.box t ht
    have hρ₁ : 0 < ρ₁ := lt_of_le_of_lt (norm_nonneg _) hw.2
    have hw0 := zeroProfA_mem hρ₁ hw
    have heq := Rd.base_eq (argAt N V curve t) hw
    have hd := Rd.diag_near (zeroProfA (argAt N V curve t)) hw0
    have hre : |(diagInput N.factor.field.value N.profiles.statePower
        (zeroProfA (argAt N V curve t))).re - 1| ≤ 1 / 2 := by
      calc
        _ ≤ ‖diagInput N.factor.field.value N.profiles.statePower
            (zeroProfA (argAt N V curve t)) - 1‖ := Complex.abs_re_le_norm _
        _ ≤ 1 / 2 := hd
    rw [← heq] at hre
    have : (1 / 2 : ℝ) ≤ (Rd.pot (zeroProfA (argAt N V curve t))).re := by
      have := (abs_le.mp hre).1
      linarith
    linarith
  have hshiftPos : 0 < (Rd.shift (argAt N V curve t)).re := by
    have hn := Rd.shift_near (argAt N V curve t) (h.box t ht)
    have hre : |(Rd.shift (argAt N V curve t)).re - 1| ≤ 1 / 2 := by
      calc
        _ ≤ ‖Rd.shift (argAt N V curve t) - 1‖ := Complex.abs_re_le_norm _
        _ ≤ 1 / 2 := hn
    have := (abs_le.mp hre).1
    linarith
  have hA : N.amplitude (A.parameter V) ≠ 0 := by
    simpa [append_castAdd_param] using
      N.amplitude_nonzero (Fin.append (A.parameter V) (planeCoordinates (curve t)))
        (h.region t ht)
  have hfac : |N.amplitude (A.parameter V)| ≠ 0 := abs_ne_zero.mpr hA
  have hTt : (chartAlong P V curve t).1 ≠ 0 := (P.positive_clock _ (h.region t ht)).ne'
  have hTs : (chartAlong P V curve s).1 ≠ 0 := (P.positive_clock _ (h.region s hs)).ne'
  simp only [AnnularResidual.wAt]
  rw [hpot]
  field_simp [hfac, hpotPos.ne', hshiftPos.ne', hTt, hTs]

private theorem slot_ratio_path {ρ₁ ρ₃ Mr Cr : ℝ} (Rd : AnnResidual N ω₀ ρ₁ ρ₃ Mr Cr)
    {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (h : ResidualPath Rd V curve start finish) {s t : ℝ}
    (hs : s ∈ Icc start finish) (ht : t ∈ Icc start finish) (j : Fin N.profiles.count) :
    Rd.slotAt V curve s j = Rd.slotAt V curve t j *
      Real.rpow (Rd.wAt V curve s / Rd.wAt V curve t) (N.profiles.clockPower j : ℝ) *
      Real.exp ((N.profiles.statePower j : ℝ) *
        (Real.log (chartAlong P V curve s).2 - Real.log (chartAlong P V curve t).2)) := by
  have hws : 0 < Rd.wAt V curve s := (wAt_pos_path Rd h hs).1
  have hwt : 0 < Rd.wAt V curve t := (wAt_pos_path Rd h ht).1
  have hUs : 0 < (chartAlong P V curve s).2 := N.positive_state _ (h.region s hs)
  have hUt : 0 < (chartAlong P V curve t).2 := N.positive_state _ (h.region t ht)
  have hpowRatio : Real.rpow (Rd.wAt V curve s / Rd.wAt V curve t)
      (N.profiles.clockPower j : ℝ) =
      Real.exp (Real.log (Rd.wAt V curve s / Rd.wAt V curve t) *
        (N.profiles.clockPower j : ℝ)) :=
    Real.rpow_def_of_pos (div_pos hws hwt) _
  have hlogW : Real.log (Rd.wAt V curve s / Rd.wAt V curve t) =
      Real.log (chartAlong P V curve s).1 + Real.log (Rd.shift (argAt N V curve s)).re -
        Real.log (chartAlong P V curve t).1 - Real.log (Rd.shift (argAt N V curve t)).re := by
    have hr := weight_ratio Rd h hs ht
    have hTs : 0 < (chartAlong P V curve s).1 := P.positive_clock _ (h.region s hs)
    have hTt : 0 < (chartAlong P V curve t).1 := P.positive_clock _ (h.region t ht)
    have hss : 0 < (Rd.shift (argAt N V curve s)).re := by
      have hn := Rd.shift_near (argAt N V curve s) (h.box s hs)
      have hre : |(Rd.shift (argAt N V curve s)).re - 1| ≤ 1 / 2 :=
        le_trans (Complex.abs_re_le_norm (Rd.shift (argAt N V curve s) - 1)) hn
      linarith [(abs_le.mp hre).1]
    have hst : 0 < (Rd.shift (argAt N V curve t)).re := by
      have hn := Rd.shift_near (argAt N V curve t) (h.box t ht)
      have hre : |(Rd.shift (argAt N V curve t)).re - 1| ≤ 1 / 2 :=
        le_trans (Complex.abs_re_le_norm (Rd.shift (argAt N V curve t) - 1)) hn
      linarith [(abs_le.mp hre).1]
    rw [hr, Real.log_div (mul_pos hTs hss).ne' (mul_pos hTt hst).ne',
      Real.log_mul hTs.ne' hss.ne', Real.log_mul hTt.ne' hst.ne']
    ring
  rw [slot_formula Rd h hs j, slot_formula Rd h ht j, hpowRatio]
  have hExpArg :
      (N.profiles.clockPower j : ℝ) * Real.log (chartAlong P V curve s).1 +
        (N.profiles.statePower j : ℝ) * Real.log (chartAlong P V curve s).2 +
        (N.profiles.clockPower j : ℝ) * Real.log (Rd.shift (argAt N V curve s)).re =
      ((N.profiles.clockPower j : ℝ) * Real.log (chartAlong P V curve t).1 +
        (N.profiles.statePower j : ℝ) * Real.log (chartAlong P V curve t).2 +
        (N.profiles.clockPower j : ℝ) * Real.log (Rd.shift (argAt N V curve t)).re) +
        Real.log (Rd.wAt V curve s / Rd.wAt V curve t) * (N.profiles.clockPower j : ℝ) +
        (N.profiles.statePower j : ℝ) *
          (Real.log (chartAlong P V curve s).2 - Real.log (chartAlong P V curve t).2) := by
    rw [hlogW]
    ring
  have hjoin := realExp_mul_three
    ((N.profiles.clockPower j : ℝ) * Real.log (chartAlong P V curve t).1 +
      (N.profiles.statePower j : ℝ) * Real.log (chartAlong P V curve t).2 +
      (N.profiles.clockPower j : ℝ) * Real.log (Rd.shift (argAt N V curve t)).re)
    (Real.log (Rd.wAt V curve s / Rd.wAt V curve t) * (N.profiles.clockPower j : ℝ))
    ((N.profiles.statePower j : ℝ) *
      (Real.log (chartAlong P V curve s).2 - Real.log (chartAlong P V curve t).2))
  calc
    _ = N.profiles.coefficient j (A.parameter V) *
        Real.exp (((N.profiles.clockPower j : ℝ) * Real.log (chartAlong P V curve t).1 +
          (N.profiles.statePower j : ℝ) * Real.log (chartAlong P V curve t).2 +
          (N.profiles.clockPower j : ℝ) * Real.log (Rd.shift (argAt N V curve t)).re) +
          Real.log (Rd.wAt V curve s / Rd.wAt V curve t) * (N.profiles.clockPower j : ℝ) +
          (N.profiles.statePower j : ℝ) *
            (Real.log (chartAlong P V curve s).2 - Real.log (chartAlong P V curve t).2)) := by
          rw [hExpArg]
    _ = N.profiles.coefficient j (A.parameter V) *
        (Real.exp ((N.profiles.clockPower j : ℝ) * Real.log (chartAlong P V curve t).1 +
            (N.profiles.statePower j : ℝ) * Real.log (chartAlong P V curve t).2 +
            (N.profiles.clockPower j : ℝ) * Real.log (Rd.shift (argAt N V curve t)).re) *
          Real.exp (Real.log (Rd.wAt V curve s / Rd.wAt V curve t) *
            (N.profiles.clockPower j : ℝ)) *
          Real.exp ((N.profiles.statePower j : ℝ) *
            (Real.log (chartAlong P V curve s).2 - Real.log (chartAlong P V curve t).2))) := by
          rw [hjoin]
    _ = _ := by ring

private theorem residSlots_cast {ρ₁ ρ₃ Mr Cr : ℝ} (Rd : AnnResidual N ω₀ ρ₁ ρ₃ Mr Cr)
    {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (h : ResidualPath Rd V curve start finish) {s : ℝ} (hs : s ∈ Icc start finish)
    (z : ℝ) (j : Fin N.profiles.count) :
    residSlots N.profiles.clockPower N.profiles.statePower Rd.shift
      (argAt N V curve s) (z : ℂ) j =
      ((Rd.slotAt V curve s j * Real.exp (-(N.profiles.statePower j : ℝ) * z) : ℝ) : ℂ) := by
  let T : ℝ := (chartAlong P V curve s).1
  let U : ℝ := (chartAlong P V curve s).2
  let argR := mkArg (N.factor.ordinary (A.parameter V))
    (N.profiles.value (A.parameter V) T U) 0
  have harg : argAt N V curve s = complexify argR := rfl
  have hbox := h.box s hs
  have him := Rd.shift_real argR (by simpa [harg] using hbox)
  have hshiftEq : Rd.shift (argAt N V curve s) =
      ((Rd.shift (argAt N V curve s)).re : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa [harg] using him
  have hshiftPos : 0 < (Rd.shift (argAt N V curve s)).re := by
    have hn := Rd.shift_near (argAt N V curve s) hbox
    have hre : |(Rd.shift (argAt N V curve s)).re - 1| ≤ 1 / 2 :=
      le_trans (Complex.abs_re_le_norm (Rd.shift (argAt N V curve s) - 1)) hn
    linarith [(abs_le.mp hre).1]
  have hprof : argProfC (argAt N V curve s) j =
      (N.profiles.value (A.parameter V) T U j : ℂ) := by
    change (((Fin.append (Fin.append (N.factor.ordinary (A.parameter V))
      (N.profiles.value (A.parameter V) T U)) (fun _ : Fin 1 => (0 : ℝ)))
        (Fin.castAdd 1 (Fin.natAdd N.factor.ordinaryCount j)) : ℝ) : ℂ) =
      ((N.profiles.value (A.parameter V) T U j : ℝ) : ℂ)
    simp only [Fin.append_left, Fin.append_right]
  have hpow : ((Real.rpow (Rd.shift (argAt N V curve s)).re
      (N.profiles.clockPower j : ℝ) : ℝ) : ℂ) =
      (Rd.shift (argAt N V curve s)) ^ ((N.profiles.clockPower j : ℚ) : ℂ) := by
    rw [hshiftEq]
    simpa using Complex.ofReal_cpow hshiftPos.le (N.profiles.clockPower j : ℝ)
  have hexp : Complex.exp (-((N.profiles.statePower j : ℚ) : ℂ) * (z : ℂ)) =
      (Real.exp (-(N.profiles.statePower j : ℝ) * z) : ℂ) := by
    have he : -((N.profiles.statePower j : ℚ) : ℂ) * (z : ℂ) =
        ((-(N.profiles.statePower j : ℝ) * z : ℝ) : ℂ) := by push_cast; ring
    rw [he, ← Complex.ofReal_exp]
  have hslotPower : Rd.slotAt V curve s j =
      N.profiles.value (A.parameter V) T U j *
        Real.rpow (Rd.shift (argAt N V curve s)).re (N.profiles.clockPower j : ℝ) := by
    rw [slot_formula Rd h hs j]
    have hTpos : 0 < T := by
      change 0 < (P.coordinate (Fin.append (A.parameter V) (planeCoordinates (curve s)))).1
      exact P.positive_clock _ (h.region s hs)
    have hUpos : 0 < U := by
      change 0 < (P.coordinate (Fin.append (A.parameter V) (planeCoordinates (curve s)))).2
      exact N.positive_state _ (h.region s hs)
    dsimp [ScalarProfiles.value]
    rw [Real.rpow_def_of_pos hTpos, Real.rpow_def_of_pos hUpos, Real.rpow_def_of_pos hshiftPos]
    have hjoin := realExp_mul_three
      (Real.log T * (N.profiles.clockPower j : ℝ))
      (Real.log U * (N.profiles.statePower j : ℝ))
      (Real.log (Rd.shift (argAt N V curve s)).re * (N.profiles.clockPower j : ℝ))
    calc
      _ = N.profiles.coefficient j (A.parameter V) *
          Real.exp (Real.log T * (N.profiles.clockPower j : ℝ) +
            Real.log U * (N.profiles.statePower j : ℝ) +
            Real.log (Rd.shift (argAt N V curve s)).re *
              (N.profiles.clockPower j : ℝ)) := by congr 2 <;> ring
      _ = N.profiles.coefficient j (A.parameter V) *
          (Real.exp (Real.log T * (N.profiles.clockPower j : ℝ)) *
            Real.exp (Real.log U * (N.profiles.statePower j : ℝ)) *
              Real.exp (Real.log (Rd.shift (argAt N V curve s)).re *
                (N.profiles.clockPower j : ℝ))) := by rw [hjoin]
      _ = N.profiles.coefficient j (A.parameter V) *
          Real.exp (Real.log T * (N.profiles.clockPower j : ℝ)) *
          Real.exp (Real.log U * (N.profiles.statePower j : ℝ)) *
          Real.exp (Real.log (Rd.shift (argAt N V curve s)).re *
            (N.profiles.clockPower j : ℝ)) := by ring
  unfold residSlots
  rw [hprof, ← hpow, hexp, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← hslotPower]

private theorem z_diff {ρ₁ ρ₃ Mr Cr : ℝ} (Rd : AnnResidual N ω₀ ρ₁ ρ₃ Mr Cr)
    {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (h : ResidualPath Rd V curve start finish) {s t : ℝ}
    (hs : s ∈ Icc start finish) (ht : t ∈ Icc start finish)
    (hstart : start ∈ Icc start finish) :
    Rd.zAt V curve start s - Rd.zAt V curve start t =
      Real.log (chartAlong P V curve s).2 - Real.log (chartAlong P V curve t).2 -
        ampSign N V * (Rd.actInc V curve start s - Rd.actInc V curve start t) := by
  have hws : 0 < Rd.wAt V curve s := (wAt_pos_path Rd h hs).1
  have hwt : 0 < Rd.wAt V curve t := (wAt_pos_path Rd h ht).1
  have hw0 : 0 < Rd.wAt V curve start := (wAt_pos_path Rd h hstart).1
  have hsub := actInc_sub_path Rd h hs ht hstart
  simp only [AnnularResidual.zAt]
  rw [Real.log_div hws.ne' hw0.ne', Real.log_div hwt.ne' hw0.ne']
  rw [hsub, Real.log_div hws.ne' hwt.ne']
  ring

private theorem rslot_transport {ρ₁ ρ₃ Mr Cr : ℝ} (Rd : AnnResidual N ω₀ ρ₁ ρ₃ Mr Cr)
    {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (h : ResidualPath Rd V curve start finish) {s t : ℝ}
    (hs : s ∈ Icc start finish) (ht : t ∈ Icc start finish)
    (hstart : start ∈ Icc start finish) (j : Fin N.profiles.count) :
    Rd.rslotAt V curve start s j =
      Rd.rslotAt V curve start t j *
        Real.rpow (Rd.wAt V curve s / Rd.wAt V curve t) (N.profiles.clockPower j : ℝ) *
        Real.exp (ampSign N V * (N.profiles.statePower j : ℝ) *
          (Rd.actInc V curve start s - Rd.actInc V curve start t)) := by
  have hslot := slot_ratio_path Rd h hs ht j
  have hz := z_diff Rd h hs ht hstart
  simp only [AnnularResidual.rslotAt]
  rw [hslot]
  have hexp : Real.exp ((N.profiles.statePower j : ℝ) *
        (Real.log (chartAlong P V curve s).2 - Real.log (chartAlong P V curve t).2)) *
      Real.exp (-(N.profiles.statePower j : ℝ) * Rd.zAt V curve start s) =
      Real.exp (-(N.profiles.statePower j : ℝ) * Rd.zAt V curve start t) *
        Real.exp (ampSign N V * (N.profiles.statePower j : ℝ) *
          (Rd.actInc V curve start s - Rd.actInc V curve start t)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have hzs : Rd.zAt V curve start s =
        Rd.zAt V curve start t +
          (Real.log (chartAlong P V curve s).2 - Real.log (chartAlong P V curve t).2) -
          ampSign N V * (Rd.actInc V curve start s - Rd.actInc V curve start t) := by
      linarith [hz]
    rw [hzs]
    ring
  calc
    _ = Rd.slotAt V curve t j *
        Real.rpow (Rd.wAt V curve s / Rd.wAt V curve t) (N.profiles.clockPower j : ℝ) *
        (Real.exp ((N.profiles.statePower j : ℝ) *
          (Real.log (chartAlong P V curve s).2 - Real.log (chartAlong P V curve t).2)) *
          Real.exp (-(N.profiles.statePower j : ℝ) * Rd.zAt V curve start s)) := by ring
    _ = Rd.slotAt V curve t j *
        Real.exp (-(N.profiles.statePower j : ℝ) * Rd.zAt V curve start t) *
        Real.rpow (Rd.wAt V curve s / Rd.wAt V curve t) (N.profiles.clockPower j : ℝ) *
        Real.exp (ampSign N V * (N.profiles.statePower j : ℝ) *
          (Rd.actInc V curve start s - Rd.actInc V curve start t)) := by rw [hexp]; ring
    _ = _ := by ring

private theorem passage_Y {ρ₁ ρ₃ Mr Cr : ℝ} (Rd : AnnResidual N ω₀ ρ₁ ρ₃ Mr Cr)
    (hc : N.clockPower = 1) (hm : N.statePower = 1)
    {V : PolynomialVectorField} {γ : ℝ → Plane} {α β : ℝ}
    (h : ResidualPath Rd V γ α β) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc α β) (ht₂ : t₂ ∈ Icc α β)
    (h₁₂ : t₁ < t₂) (σ : Bool)
    (hsign : 0 < sgnB σ * (Rd.actInc V γ α t₂ - Rd.actInc V γ α t₁))
    (hδ : |Rd.gammaAt V γ α / Rd.wAt V γ (AnnularResidual.lyIn σ t₁ t₂)| < 1 / 4)
    {s τ : ℝ} (hs : s ∈ Icc t₁ t₂) (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hsτ : Rd.actInc V γ α s =
      Rd.actInc V γ α t₁ + τ * (Rd.actInc V γ α t₂ - Rd.actInc V γ α t₁)) :
    0 < Rd.wAt V γ (AnnularResidual.lyIn σ t₁ t₂) ∧
      1 ≤ Rd.wAt V γ s / Rd.wAt V γ (AnnularResidual.lyIn σ t₁ t₂) ∧
      Rd.wAt V γ s / Rd.wAt V γ (AnnularResidual.lyIn σ t₁ t₂) +
        (Rd.gammaAt V γ α / Rd.wAt V γ (AnnularResidual.lyIn σ t₁ t₂)) *
          Real.log (Rd.wAt V γ s / Rd.wAt V γ (AnnularResidual.lyIn σ t₁ t₂)) =
        1 + (Rd.lyLen V γ α t₁ t₂ / Rd.wAt V γ (AnnularResidual.lyIn σ t₁ t₂)) *
          (if σ then τ else 1 - τ) := by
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
  have hanch := wAt_pos_path Rd h hsβ
  have hwinpos : 0 < win := (wAt_pos_path Rd h hin).1
  have hδin : |dd| < 1 / 4 := by rw [hdd, hgam, hwin]; exact hδ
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
    have hsub := actInc_sub_path Rd h hsβ hin hα
    simpa only [← hwin, ← hgam] using hsub
  have h1' : (Aa s - Aa (AnnularResidual.lyIn σ t₁ t₂)) / win = Y - 1 + dd * Real.log Y := by
    rw [hAa, hdiff]
    simp only [hY, hdd]
    field_simp
  have h1'' : (Aa s - Aa (AnnularResidual.lyIn σ t₁ t₂)) / win = tau' * MM := by
    rw [hact]
    simp only [hMM]
    field_simp
  have hkey : Y + dd * Real.log Y = 1 + MM * tau' := by
    have hEq : Y - 1 + dd * Real.log Y = tau' * MM := by rw [← h1', h1'']
    linarith only [hEq, mul_comm tau' MM]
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
          have h2 : |dd| * (1 / Y - 1) = |dd| / Y - |dd| := by field_simp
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
    have hu : (3 / 4 : ℝ) < 1 + MM * tau' := by
      have := mul_nonneg hMMnonneg htau'nonneg
      linarith only [this]
    have hspec := boundedLogActionRoot_spec dd (1 + MM * tau') hδin hu
    have hroot : Real.log Y = boundedLogActionRoot dd (1 + MM * tau') :=
      (strictMonoOn_boundedLogAction dd hδin).injOn hlogY hspec.1
        (hbounded.trans hspec.2.symm)
    simp only [boundedActionTime, boundedActionArgument, boundedActionCoordinate,
      boundedActionLogCoordinate]
    rw [← hroot, Real.exp_log hYpos]
  have hYge : 1 ≤ Y := by
    rw [hYeq]
    exact boundedActionTime_ge_one dd MM tau' hδin hMMnonneg htau'nonneg
  refine ⟨hwinpos, ?_, ?_⟩
  · simpa [Y, win, hY] using hYge
  · simpa [Y, dd, MM, tau', win, gam, L, hY, hdd, hMM, htau', hgam, hL, hwin] using hkey

private theorem argOrd_mkArg {k r : ℕ} (ω : Space k) (X : Space r) (z : ℝ) :
    argOrd (mkArg ω X z) = ω := by
  funext i
  simp [argOrd, mkArg]

private theorem argProf_mkArg {k r : ℕ} (ω : Space k) (X : Space r) (z : ℝ) (j : Fin r) :
    argProf (mkArg ω X z) j = X j := by
  simp [argProf, mkArg]

private theorem last_mkArg {k r : ℕ} (ω : Space k) (X : Space r) (z : ℝ) :
    mkArg ω X z (Fin.last _) = z := by
  have : (Fin.last (k + r) : Fin (k + r + 1)) = Fin.natAdd (k + r) (0 : Fin 1) := rfl
  rw [this]
  simp [mkArg]

private theorem actionRatio_le_64 {Y δ M τ : ℝ} (hY : 1 ≤ Y) (hδ : |δ| < 1 / 16)
    (hM0 : 0 ≤ M) (hM : M < 10) (hτ : τ ∈ Icc (0 : ℝ) 1)
    (heq : Y + δ * Real.log Y = 1 + M * τ) : Y ≤ 64 := by
  by_contra hgt
  have hYgt : 64 < Y := lt_of_not_ge hgt
  have hYpos : 0 < Y := lt_trans (by norm_num) hYgt
  have hlogpos : 0 < Real.log Y := (Real.log_pos_iff hYpos.le).2 (by linarith)
  have hlow : Y - (1 / 16) * Real.log Y < Y + δ * Real.log Y := by
    have hδlo : -(1 / 16) < δ := (abs_lt.mp hδ).1
    have hmul : (-(1 / 16)) * Real.log Y < δ * Real.log Y :=
      mul_lt_mul_of_pos_right hδlo hlogpos
    linarith
  have hdivpos : 0 < Y / 64 := div_pos hYpos (by norm_num)
  have hdivne : Y / 64 ≠ 1 := by
    intro h
    field_simp at h
    linarith
  have hloglt : Real.log (Y / 64) < Y / 64 - 1 :=
    Real.log_lt_sub_one_of_pos hdivpos hdivne
  have hlogdiv : Real.log (Y / 64) = Real.log Y - Real.log 64 :=
    Real.log_div hYpos.ne' (by norm_num)
  have hstep : (1 / 16) * Real.log (Y / 64) < (Y - 64) / 1024 := by
    have hmul := mul_lt_mul_of_pos_left hloglt (by norm_num : (0 : ℝ) < 1 / 16)
    have hrewrite : (1 / 16) * (Y / 64 - 1) = (Y - 64) / 1024 := by
      field_simp
      ring
    linarith
  have hdiff : 0 < (Y - 64) - (1 / 16) * Real.log (Y / 64) := by
    have hpos : 0 < Y - 64 := by linarith
    have hfrac : (Y - 64) / 1024 < Y - 64 := by
      have hlt := div_lt_div_of_pos_left hpos (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 1024)
      simpa using hlt
    linarith
  have hgy : 64 - (1 / 16) * Real.log 64 < Y - (1 / 16) * Real.log Y := by
    have hgap : 0 < (Y - (1 / 16) * Real.log Y) - (64 - (1 / 16) * Real.log 64) := by
      have hrewrite :
          (Y - (1 / 16) * Real.log Y) - (64 - (1 / 16) * Real.log 64) =
            (Y - 64) - (1 / 16) * Real.log (Y / 64) := by
        rw [hlogdiv]
        ring
      rw [hrewrite]
      exact hdiff
    linarith
  have hlog64 : Real.log 64 = 6 * Real.log 2 := by
    have h64 : (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
    rw [h64]
    exact Real.log_pow (2 : ℝ) 6
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num)
    linarith
  have hle38 : (1 / 16) * Real.log 64 ≤ 3 / 8 := by
    rw [hlog64]
    have : (1 / 16) * (6 * Real.log 2) = (3 / 8) * Real.log 2 := by ring
    rw [this]
    have : (3 / 8) * Real.log 2 ≤ (3 / 8) * 1 :=
      mul_le_mul_of_nonneg_left hlog2 (by norm_num)
    linarith
  have hg64 : (63 : ℝ) < 64 - (1 / 16) * Real.log 64 := by
    have hbase : (63 : ℝ) < 64 - 3 / 8 := by norm_num
    linarith
  have hRHS : 1 + M * τ < 11 := by
    have hmul : M * τ ≤ M := by
      have : M * τ ≤ M * 1 := mul_le_mul_of_nonneg_left hτ.2 hM0
      simpa using this
    linarith
  have h11 : (11 : ℝ) < 63 := by norm_num
  linarith [hlow, heq, hgy, hg64, hRHS, h11]

private theorem startProfile_rpow (c Y : ℝ) (w : (ℂ × ℂ) × ℂ) (hY : 0 < Y)
    (hw : complexActionTime w = (Y : ℂ)) :
    complexActionStartProfile c w = ((Real.rpow Y c : ℝ) : ℂ) := by
  rw [complexActionStartProfile, hw, ← Complex.ofReal_log hY.le, ← Complex.ofReal_mul,
    ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hY]
  rfl

private theorem endProfile_rpow (c Y M : ℝ) (w : (ℂ × ℂ) × ℂ) (hY : 0 < Y)
    (hM : 0 < 1 + M) (hw : complexActionTime w = (Y : ℂ)) (hMw : w.1.2 = (M : ℂ)) :
    complexActionEndProfile c w = ((Real.rpow (Y / (1 + M)) c : ℝ) : ℂ) := by
  have hdiv : (Y : ℂ) / (1 + (M : ℂ)) = ((Y / (1 + M) : ℝ) : ℂ) := by
    simp [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one]
  have hpos : 0 < Y / (1 + M) := div_pos hY hM
  rw [complexActionEndProfile, complexActionEndRatio, hw, hMw, hdiv, ← Complex.ofReal_log hpos.le,
    ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hpos]
  rfl

private theorem mul_re_real (c r : ℝ) (z : ℂ) :
    ((c : ℂ) * (r : ℂ) * z).re = c * r * z.re := by
  rw [Complex.mul_re, Complex.mul_re]
  simp [Complex.ofReal_re, Complex.ofReal_im]

private theorem rpow_bridge (q w1 ws a : ℝ) (hq : 0 < q) (hw1 : 0 < w1) (hws : 0 < ws) :
    Real.rpow (q / w1) a * Real.rpow (ws / q) a = Real.rpow (ws / w1) a := by
  have h1 : 0 < q / w1 := div_pos hq hw1
  have h2 : 0 < ws / q := div_pos hws hq
  have h3 : 0 < ws / w1 := div_pos hws hw1
  have hdef {x : ℝ} (hx : 0 < x) : Real.rpow x a = Real.exp (Real.log x * a) := by
    simpa using Real.rpow_def_of_pos hx a
  rw [hdef h1, hdef h2, hdef h3, ← Real.exp_add]
  have hlog : Real.log (q / w1) + Real.log (ws / q) = Real.log (ws / w1) := by
    rw [Real.log_div hq.ne' hw1.ne', Real.log_div hws.ne' hq.ne', Real.log_div hws.ne' hw1.ne']
    ring
  congr 1
  calc Real.log (q / w1) * a + Real.log (ws / q) * a
      = (Real.log (q / w1) + Real.log (ws / q)) * a := by ring
    _ = Real.log (ws / w1) * a := by rw [hlog]

private theorem charge_rate_mul (D : ℕ) (q : ℚ) (L τ : ℝ) (hD0 : 0 < D) (hq : q ≠ 0)
    (hden : ((D : ℚ) * q).den = 1) :
    (chargeOf D q : ℝ) * (L / (D : ℝ)) * τ = |(q : ℝ)| * L * τ := by
  have hD : (D : ℝ) ≠ 0 := by exact_mod_cast hD0.ne'
  rw [residCharge_eq D q hD0 hq hden]
  field_simp [hD]

private theorem anchor_pow_le {r : ℕ} (a : Fin r → ℚ) (j : Fin r) {Y : ℝ}
    (hY1 : 1 ≤ Y) (hY64 : Y ≤ 64) :
    Real.rpow Y (a j : ℝ) ≤ Real.rpow 64 |(a j : ℝ)| := by
  by_cases ha : 0 ≤ (a j : ℝ)
  · rw [abs_of_nonneg ha]
    exact Real.rpow_le_rpow (by linarith) hY64 ha
  · push_neg at ha
    have hYpos : 0 < Y := lt_of_lt_of_le (by norm_num) hY1
    have hlog : (a j : ℝ) * Real.log Y ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg ha.le (Real.log_nonneg hY1)
    have hle1 : Real.rpow Y (a j : ℝ) ≤ 1 := by
      have hdef : Real.rpow Y (a j : ℝ) = Real.exp (Real.log Y * (a j : ℝ)) := by
        simpa using Real.rpow_def_of_pos hYpos (a j : ℝ)
      rw [hdef, ← Real.exp_zero]
      exact (Real.exp_le_exp).2 (by simpa [mul_comm] using hlog)
    have hone : (1 : ℝ) ≤ Real.rpow 64 |(a j : ℝ)| := by
      rw [← Real.rpow_zero 64]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (abs_nonneg _)
    exact hle1.trans hone

private theorem abs_lt_add_abs {a b ε : ℝ} (h : |a - b| < ε) : |a| < ε + |b| := by
  have htri : |a| ≤ |a - b| + |b| := by
    simpa [sub_add_cancel] using abs_add_le (a - b) b
  linarith

private theorem one_pow_le_ka {r : ℕ} (a : Fin r → ℚ) (j : Fin r) :
    Real.rpow 64 |(a j : ℝ)| ≤ lyKa a := by
  have hsum : |(a j : ℝ)| ≤ ∑ i : Fin r, |((a i : ℚ) : ℝ)| := by
    have hmem : j ∈ Finset.univ := Finset.mem_univ j
    simpa using
      (Finset.single_le_sum (fun i _ => abs_nonneg ((a i : ℚ) : ℝ)) hmem :
        |((a j : ℚ) : ℝ)| ≤ ∑ i ∈ Finset.univ, |((a i : ℚ) : ℝ)|)
  simpa [lyKa] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 64) hsum

private theorem layerField_passage {K : LyConst}
    (W : LyRoom N.factor.field.value N.profiles.clockPower N.profiles.statePower ω₀ K)
    (hc : N.clockPower = 1) (hm : N.statePower = 1) {D : ℕ} (hD0 : 0 < D)
    (hD : ∀ j, ((D : ℚ) * N.profiles.statePower j).den = 1)
    {V : PolynomialVectorField} {γ : ℝ → Plane} {α β : ℝ} (h : ResidualPath W.Rd V γ α β)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc α β) (ht₂ : t₂ ∈ Icc α β) (h₁₂ : t₁ < t₂)
    (κ σ : Bool) (hκ : ampSign N V = sgnB κ)
    (hsign : 0 < sgnB σ * (W.Rd.actInc V γ α t₂ - W.Rd.actInc V γ α t₁))
    (c : ℝ × Space (lyDim N.factor.ordinaryCount N.profiles.count)) (hcW : c ∈ W.centerSet)
    (R : LayerRoom (W.spec (sgnB κ * sgnB σ) σ D c hcW))
    (hx : W.physPoint (sgnB κ * sgnB σ) σ D c hcW V γ α t₁ t₂ ∈ R.domain)
    {s τ : ℝ} (hs : s ∈ Icc t₁ t₂) (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hsτ : W.Rd.actInc V γ α s =
      W.Rd.actInc V γ α t₁ + τ * (W.Rd.actInc V γ α t₂ - W.Rd.actInc V γ α t₁))
    (hz : |W.Rd.zAt V γ α s| < residStateR K.ρ₁ K.ρ₃) :
    layerField (W.spec (sgnB κ * sgnB σ) σ D c hcW)
        (W.physPoint (sgnB κ * sgnB σ) σ D c hcW V γ α t₁ t₂) τ (W.Rd.zAt V γ α s) =
      (W.Rd.actInc V γ α t₂ - W.Rd.actInc V γ α t₁) *
        (sgnB κ * (W.Rd.wAt V γ s / (W.Rd.wAt V γ s + W.Rd.gammaAt V γ α)) *
          (W.Rd.resid.value (residArg N.profiles.clockPower N.profiles.statePower W.Rd.pot
            W.Rd.rest W.Rd.shift (argAt N V γ s) (W.Rd.zAt V γ α s : ℂ))).re) := by
  let side : ℝ := sgnB κ * sgnB σ
  let Rd := W.Rd
  let S : LayerSpec := W.spec side σ D c hcW
  let x : LayerPoint S := W.physPoint side σ D c hcW V γ α t₁ t₂
  let win : ℝ := Rd.wAt V γ (AnnularResidual.lyIn σ t₁ t₂)
  let L : ℝ := Rd.lyLen V γ α t₁ t₂
  let δ : ℝ := Rd.gammaAt V γ α / win
  let M : ℝ := L / win
  let Y : ℝ := Rd.wAt V γ s / win
  let ζs : ℝ := Rd.zAt V γ α s
  let ηp : Space (lyDim N.factor.ordinaryCount N.profiles.count) := Rd.lyParam σ V γ α t₁ t₂
  let Δ : ℝ := Rd.actInc V γ α t₂ - Rd.actInc V γ α t₁
  have hαβ : α ≤ β := le_trans ht₁.1 ht₁.2
  have hα : α ∈ Icc α β := ⟨le_rfl, hαβ⟩
  have hsβ : s ∈ Icc α β := ⟨le_trans ht₁.1 hs.1, le_trans hs.2 ht₂.2⟩
  have hin : AnnularResidual.lyIn σ t₁ t₂ ∈ Icc α β := by
    cases σ
    · simpa [AnnularResidual.lyIn] using ht₂
    · simpa [AnnularResidual.lyIn] using ht₁
  have hwin : 0 < win := (wAt_pos_path Rd h hin).1
  have hws : 0 < Rd.wAt V γ s := (wAt_pos_path Rd h hsβ).1
  have hw1 : 0 < Rd.wAt V γ t₁ := (wAt_pos_path Rd h ht₁).1
  have hw2 : 0 < Rd.wAt V γ t₂ := (wAt_pos_path Rd h ht₂).1
  have hLnn : 0 ≤ L := abs_nonneg _
  have hQdef : Rd.lyQ σ V γ α t₁ t₂ = win + L := by simp [AnnularResidual.lyQ, win, L]
  have hQpos : 0 < Rd.lyQ σ V γ α t₁ t₂ := by rw [hQdef]; linarith
  obtain ⟨_, _, _, _, hηmem⟩ := hx
  have hrate : layerRate _ _ _ x = Rd.lyRate D V γ α t₁ t₂ := by
    dsimp [x, LyRoom.physPoint]
    exact lyPoint_rate (W.spec side σ D c hcW) (Rd.lyRate D V γ α t₁ t₂)
      (Rd.lyLeftAmp side σ V γ α t₁ t₂) (Rd.lyRightAmp side σ V γ α t₁ t₂)
      (Rd.zAt V γ α t₁) (Rd.lyParam σ V γ α t₁ t₂)
  have hleft : layerLeft _ _ _ x = Rd.lyLeftAmp side σ V γ α t₁ t₂ := by
    dsimp [x, LyRoom.physPoint]
    exact lyPoint_left (W.spec side σ D c hcW) (Rd.lyRate D V γ α t₁ t₂)
      (Rd.lyLeftAmp side σ V γ α t₁ t₂) (Rd.lyRightAmp side σ V γ α t₁ t₂)
      (Rd.zAt V γ α t₁) (Rd.lyParam σ V γ α t₁ t₂)
  have hright : layerRight _ _ _ x = Rd.lyRightAmp side σ V γ α t₁ t₂ := by
    dsimp [x, LyRoom.physPoint]
    exact lyPoint_right (W.spec side σ D c hcW) (Rd.lyRate D V γ α t₁ t₂)
      (Rd.lyLeftAmp side σ V γ α t₁ t₂) (Rd.lyRightAmp side σ V γ α t₁ t₂)
      (Rd.zAt V γ α t₁) (Rd.lyParam σ V γ α t₁ t₂)
  have hparam : layerParam _ _ _ x = ηp := by
    dsimp [x, LyRoom.physPoint, ηp]
    exact lyPoint_param (W.spec side σ D c hcW) (Rd.lyRate D V γ α t₁ t₂)
      (Rd.lyLeftAmp side σ V γ α t₁ t₂) (Rd.lyRightAmp side σ V γ α t₁ t₂)
      (Rd.zAt V γ α t₁) (Rd.lyParam σ V γ α t₁ t₂)
  have hηnorm : ‖ηp - c.2‖ < R.pSlack := by
    have hmem : ‖layerParam _ _ _ x - S.base.parameterCenter‖ < R.pSlack := by
      simpa [Set.mem_ofPred_eq] using hηmem
    have hcenter : S.base.parameterCenter = c.2 := by
      simp [S, LyRoom.spec, zeroBase]
    erw [hparam, hcenter] at hmem
    exact hmem
  have hpslack : R.pSlack < K.ρp := by
    simpa [S, LyRoom.spec, zeroBase, side] using R.pSlack_small
  have hcoord (idx : Fin (lyDim N.factor.ordinaryCount N.profiles.count)) :
      |ηp idx - c.2 idx| < R.pSlack := by
    calc |ηp idx - c.2 idx| = ‖(ηp - c.2) idx‖ := by simp [Real.norm_eq_abs, Pi.sub_apply]
      _ ≤ ‖ηp - c.2‖ := norm_le_pi_norm _ _
      _ < R.pSlack := hηnorm
  have hδc : argProf ηp (Fin.last N.profiles.count) = δ := by
    simp only [ηp, AnnularResidual.lyParam, δ, win, argProf_mkArg, Fin.snoc_last]
  have hMc : ηp (Fin.last _) = M := by
    simp only [ηp, AnnularResidual.lyParam, M, L, win, last_mkArg]
  have hord : argOrd ηp = N.factor.ordinary (A.parameter V) := by
    simp only [ηp, AnnularResidual.lyParam, argOrd_mkArg]
  have hpure (j : Fin N.profiles.count) (hb : N.profiles.statePower j = 0) :
      argProf ηp (Fin.castSucc j) = Rd.slotAt V γ (AnnularResidual.lyIn σ t₁ t₂) j := by
    simp only [ηp, AnnularResidual.lyParam, argProf_mkArg, Fin.snoc_castSucc, hb, if_true]
  have hδdiff : |δ - argProf c.2 (Fin.last N.profiles.count)| < R.pSlack := by
    rw [← hδc]
    exact hcoord (Fin.castAdd 1 (Fin.natAdd N.factor.ordinaryCount (Fin.last N.profiles.count)))
  have hcδ : |argProf c.2 (Fin.last N.profiles.count)| ≤ K.Yc :=
    (norm_le_pi_norm _ _).trans hcW.2.2.1
  have hδY : |δ| < K.Yc + K.ρp := by
    have h1 := abs_lt_add_abs hδdiff
    have h2 : |δ| < R.pSlack + K.Yc := lt_of_lt_of_le h1 (by linarith)
    exact lt_trans h2 (by linarith [hpslack])
  have hδ16 : |δ| < 1 / 16 := lt_trans hδY (by simpa [add_comm] using K.hδ)
  have hMdiff : |M - c.2 (Fin.last _)| < R.pSlack := by
    rw [← hMc]
    exact hcoord (Fin.last _)
  have hM10 : M < 10 := by
    have hlt : M - c.2 (Fin.last _) < R.pSlack := (abs_lt.mp hMdiff).2
    have hc9 : c.2 (Fin.last _) ≤ 9 := hcW.2.2.2.2
    have h9 : M < 9 + R.pSlack := by linarith
    linarith [hpslack, K.hp, h9]
  have hM0 : 0 ≤ M := div_nonneg hLnn hwin.le
  have hordDiff : ‖argOrd ηp - argOrd c.2‖ < R.pSlack := by
    refine (pi_norm_lt_iff R.pSlack_pos).2 fun i => ?_
    simpa [argOrd, Real.norm_eq_abs, Pi.sub_apply] using
      hcoord (Fin.castAdd 1 (Fin.castAdd (N.profiles.count + 1) i))
  have hordρ : ‖argOrd ηp - ω₀‖ < K.ρ₁ := by
    calc ‖argOrd ηp - ω₀‖
        ≤ ‖argOrd ηp - argOrd c.2‖ + ‖argOrd c.2 - ω₀‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < R.pSlack + K.ρO := add_lt_add_of_lt_of_le hordDiff hcW.2.1
      _ < K.ρp + K.ρO := by linarith [hpslack]
      _ < K.ρ₁ := by linarith [K.hO]
  have hslotB (j : Fin N.profiles.count) : |argProf ηp (Fin.castSucc j)| < K.Yc + K.ρp := by
    have hdiff : |argProf ηp (Fin.castSucc j) - argProf c.2 (Fin.castSucc j)| < R.pSlack := by
      simpa [argProf] using
        hcoord (Fin.castAdd 1 (Fin.natAdd N.factor.ordinaryCount (Fin.castSucc j)))
    have h1 := abs_lt_add_abs hdiff
    have hcslot : |argProf c.2 (Fin.castSucc j)| ≤ K.Yc :=
      (norm_le_pi_norm _ _).trans hcW.2.2.1
    have h2 : |argProf ηp (Fin.castSucc j)| < R.pSlack + K.Yc :=
      lt_of_lt_of_le h1 (by linarith)
    exact lt_trans h2 (by linarith [hpslack])
  have hδ4 : |Rd.gammaAt V γ α / Rd.wAt V γ (AnnularResidual.lyIn σ t₁ t₂)| < 1 / 4 := by
    simpa [δ, win] using (lt_trans hδ16 (by norm_num : (1 : ℝ) / 16 < 1 / 4))
  have hpass := passage_Y Rd hc hm h ht₁ ht₂ h₁₂ σ hsign hδ4 hs hτ hsτ
  have hY1 : 1 ≤ Y := by simpa [Y, win] using hpass.2.1
  have hYpos : 0 < Y := lt_of_lt_of_le (by norm_num) hY1
  let tau' : ℝ := if σ then τ else 1 - τ
  have htau' : tau' ∈ Icc (0 : ℝ) 1 := by
    dsimp [tau']
    split <;> constructor <;> linarith [hτ.1, hτ.2]
  have heqY : Y + δ * Real.log Y = 1 + M * tau' := by
    simpa [Y, δ, M, win, L, tau'] using hpass.2.2
  have hY64 : Y ≤ 64 := actionRatio_le_64 hY1 hδ16 hM0 hM10 htau' heqY
  have h1M : 0 < 1 + M := by linarith
  have hYQ : Y / (1 + M) = Rd.wAt V γ s / Rd.lyQ σ V γ α t₁ t₂ := by
    have hMeq : M = L / win := rfl
    have hYeq : Y = Rd.wAt V γ s / win := rfl
    have hratio : 1 + M = Rd.lyQ σ V γ α t₁ t₂ / win := by
      rw [hMeq, hQdef]
      field_simp [hwin.ne']
    rw [hratio, hYeq]
    field_simp [hwin.ne', hQpos.ne']
  have hΔpos : 0 < sgnB σ * Δ := by simpa [Δ] using hsign
  have hLabs : L = |Δ| := by simp [L, Δ, AnnularResidual.lyLen]
  have hΔeq : Δ = sgnB σ * L := by
    have hmul := sgnB_mul_abs hΔpos
    have hsq := Hilbert16.BoxKernels.sgnB_sq σ
    calc Δ = (sgnB σ * sgnB σ) * Δ := by rw [hsq, one_mul]
      _ = sgnB σ * (sgnB σ * Δ) := by ring
      _ = sgnB σ * L := by rw [hmul, hLabs]
  have hLΔ : L = sgnB σ * Δ := by
    have hsq := Hilbert16.BoxKernels.sgnB_sq σ
    calc L = (sgnB σ * sgnB σ) * L := by rw [hsq, one_mul]
      _ = sgnB σ * (sgnB σ * L) := by ring
      _ = sgnB σ * Δ := by rw [← hΔeq]
  have hcat := Rd.ly_action_time hc hm h ht₁ ht₂ h₁₂ σ hsign hδ4 hs hτ hsτ
  let ℓ : LyArg N.factor.ordinaryCount N.profiles.count := complexify (layerArgs S x τ ζs)
  have hℓ : ℓ = Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => (τ : ℂ))
        (complexify (layerProfiles S.left (Rd.lyRate D V γ α t₁ t₂) τ
          (Rd.lyLeftAmp side σ V γ α t₁ t₂))))
        (complexify (layerProfiles S.right (Rd.lyRate D V γ α t₁ t₂) (1 - τ)
          (Rd.lyRightAmp side σ V γ α t₁ t₂))))
      (fun _ : Fin 1 => (ζs : ℂ))) (complexify ηp) := by
    unfold ℓ
    simp only [layerArgs, hrate, hleft, hright, hparam, ζs]
    erw [Hilbert16.TerminalAnnuli.complexify_append, Hilbert16.TerminalAnnuli.complexify_append,
      Hilbert16.TerminalAnnuli.complexify_append, Hilbert16.TerminalAnnuli.complexify_append]
    rfl
  have hTℓ : lyT ℓ = (τ : ℂ) := by
    erw [hℓ]
    unfold lyT
    erw [Fin.append_left, Fin.append_left, Fin.append_left, Fin.append_left]
  have hEℓ : lyE ℓ = complexify (layerProfiles S.left (Rd.lyRate D V γ α t₁ t₂) τ
      (Rd.lyLeftAmp side σ V γ α t₁ t₂)) := by
    ext j
    erw [hℓ]
    unfold lyE
    erw [Fin.append_left, Fin.append_left, Fin.append_left, Fin.append_right]
  have hHℓ : lyH ℓ = complexify (layerProfiles S.right (Rd.lyRate D V γ α t₁ t₂) (1 - τ)
      (Rd.lyRightAmp side σ V γ α t₁ t₂)) := by
    ext j
    erw [hℓ]
    unfold lyH
    erw [Fin.append_left, Fin.append_left, Fin.append_right]
  have hZℓ : lyZ ℓ = (ζs : ℂ) := by
    erw [hℓ]
    unfold lyZ
    erw [Fin.append_left, Fin.append_right]
  have hEta : lyEta ℓ = complexify ηp := by
    ext j
    erw [hℓ]
    unfold lyEta
    erw [Fin.append_right]
  have hδℓ : lyδ ℓ = (δ : ℂ) := by
    simp only [lyδ, hEta]
    have : argProfC (complexify ηp) (Fin.last N.profiles.count) =
        (argProf ηp (Fin.last N.profiles.count) : ℂ) := rfl
    rw [this, hδc]
  have hMℓ : lyM ℓ = (M : ℂ) := by
    simp only [lyM, hEta]
    have : complexify ηp (Fin.last _) = (ηp (Fin.last _) : ℂ) := rfl
    rw [this, hMc]
  have hAct : lyAct σ ℓ = ((((δ : ℝ) : ℂ), ((M : ℝ) : ℂ)), innerTime σ (τ : ℂ)) := by
    simp only [lyAct, hδℓ, hMℓ, hTℓ]
  have htime : complexActionTime (lyAct σ ℓ) = (Y : ℂ) := by
    rw [hAct]
    simpa [δ, M, Y, win, L] using hcat
  have hratioC : lyRatio σ ℓ = (Y : ℂ) := by simpa [lyRatio] using htime
  have hstart (c0 : ℝ) : complexActionStartProfile c0 (lyAct σ ℓ) =
      ((Real.rpow Y c0 : ℝ) : ℂ) := startProfile_rpow c0 Y (lyAct σ ℓ) hYpos htime
  have hMcomp : (lyAct σ ℓ).1.2 = (M : ℂ) := by rw [hAct]
  have hend (c0 : ℝ) : complexActionEndProfile c0 (lyAct σ ℓ) =
      ((Real.rpow (Y / (1 + M)) c0 : ℝ) : ℂ) :=
    endProfile_rpow c0 Y M (lyAct σ ℓ) hYpos h1M htime hMcomp
  classical
  have hslotCast (j : Fin N.profiles.count) :
      residSlots N.profiles.clockPower N.profiles.statePower Rd.shift (argAt N V γ s) (ζs : ℂ) j =
        ((Rd.rslotAt V γ α s j : ℝ) : ℂ) := by
    simpa [ζs, AnnularResidual.rslotAt] using residSlots_cast Rd h hsβ ζs j
  have hγs : Rd.gammaAt V γ s = Rd.gammaAt V γ α := Rd.gamma_const hc hm h s hsβ α hα
  have hfracReal : δ / Y = Rd.gammaAt V γ α / Rd.wAt V γ s := by
    dsimp [δ, Y]
    field_simp [hwin.ne', hws.ne']
  have hslots : lySlots N.profiles.clockPower N.profiles.statePower σ ℓ =
      Fin.snoc (residSlots N.profiles.clockPower N.profiles.statePower Rd.shift
        (argAt N V γ s) (ζs : ℂ))
        (ratioA Rd.pot Rd.rest Rd.shift (argAt N V γ s)) := by
    funext i
    induction i using Fin.lastCases with
    | last =>
        simp only [lySlots, Fin.snoc_last]
        rw [hδℓ, hratioC, ← Complex.ofReal_div, hfracReal, ← hγs]
        exact (ratioA_eq_gamma Rd h hsβ).symm
    | cast j =>
        simp only [lySlots, Fin.snoc_castSucc]
        by_cases hb : N.profiles.statePower j = 0
        · rw [if_pos hb, hslotCast j]
          set aj : ℝ := (N.profiles.clockPower j : ℝ)
          have hbj : (N.profiles.statePower j : ℝ) = 0 := by exact_mod_cast hb
          have hYj : lyY ℓ j = (Rd.slotAt V γ (AnnularResidual.lyIn σ t₁ t₂) j : ℂ) := by
            simp only [lyY, hEta]
            have hcst : argProfC (complexify ηp) (Fin.castSucc j) =
                (argProf ηp (Fin.castSucc j) : ℂ) := rfl
            rw [hcst, hpure j hb]
          have hrIn : Rd.rslotAt V γ α (AnnularResidual.lyIn σ t₁ t₂) j =
              Rd.slotAt V γ (AnnularResidual.lyIn σ t₁ t₂) j := by
            simp only [AnnularResidual.rslotAt, hbj, neg_zero, zero_mul, Real.exp_zero, mul_one]
          have hexp1 : Real.exp (ampSign N V * (N.profiles.statePower j : ℝ) *
              (Rd.actInc V γ α s - Rd.actInc V γ α (AnnularResidual.lyIn σ t₁ t₂))) = 1 := by
            simp [hbj, Real.exp_zero]
          have hrp : Real.rpow (Rd.wAt V γ s / Rd.wAt V γ (AnnularResidual.lyIn σ t₁ t₂)) aj =
              Real.rpow Y aj := by simp [Y, win, aj]
          have htrans := rslot_transport Rd h hsβ hin hα j
          have hstep : Rd.rslotAt V γ α (AnnularResidual.lyIn σ t₁ t₂) j * Real.rpow Y aj =
              Rd.rslotAt V γ α (AnnularResidual.lyIn σ t₁ t₂) j *
                Real.rpow (Rd.wAt V γ s / Rd.wAt V γ (AnnularResidual.lyIn σ t₁ t₂)) aj *
                Real.exp (ampSign N V * (N.profiles.statePower j : ℝ) *
                  (Rd.actInc V γ α s - Rd.actInc V γ α (AnnularResidual.lyIn σ t₁ t₂))) := by
            rw [hrp, hexp1, mul_one]
          have hreal : Rd.slotAt V γ (AnnularResidual.lyIn σ t₁ t₂) j * Real.rpow Y aj =
              Rd.rslotAt V γ α s j := by
            rw [← hrIn]
            exact hstep.trans htrans.symm
          rw [hYj, hstart (N.profiles.clockPower j), ← Complex.ofReal_mul]
          exact congrArg (fun t : ℝ => (t : ℂ)) (by simpa [aj] using hreal)
        · rw [if_neg hb, hslotCast j]
          set aj : ℝ := (N.profiles.clockPower j : ℝ)
          set bj : ℝ := (N.profiles.statePower j : ℝ)
          by_cases hleft : leftSide side N.profiles.statePower j
          · have hweight : S.left.weight j = chargeOf D (N.profiles.statePower j) := by
              dsimp only [S, LyRoom.spec, residCharges]
              exact if_pos hleft
            have hnright : ¬ rightSide side N.profiles.statePower j := by
              intro hr
              exact lt_asymm hr hleft
            have hright0 : Rd.lyRightAmp side σ V γ α t₁ t₂ j = 0 := by
              simp only [AnnularResidual.lyRightAmp]
              rw [if_neg hnright]
            have hHj : lyH ℓ j = 0 := by
              have hpr : layerProfiles S.right (Rd.lyRate D V γ α t₁ t₂) (1 - τ)
                  (Rd.lyRightAmp side σ V γ α t₁ t₂) j = 0 := by
                simp only [layerProfiles, hright0, zero_mul]
              rw [hHℓ]
              simp only [complexify, hpr, Complex.ofReal_zero]
            have hEj : lyE ℓ j = ((Rd.lyLeftAmp side σ V γ α t₁ t₂ j *
                Real.exp (-(S.left.weight j : ℝ) * Rd.lyRate D V γ α t₁ t₂ * τ) : ℝ) : ℂ) := by
              rw [hEℓ]
              simp only [complexify, layerProfiles]
            have hLC : lyLeftPow σ (N.profiles.clockPower j) ℓ =
                ((if σ then Real.rpow Y aj else Real.rpow (Y / (1 + M)) aj : ℝ) : ℂ) := by
              cases σ
              · simp only [lyLeftPow]
                simpa [aj] using hend (N.profiles.clockPower j)
              · simp only [lyLeftPow]
                simpa [aj] using hstart (N.profiles.clockPower j)
            have hamp : Rd.lyLeftAmp side σ V γ α t₁ t₂ j =
                Rd.rslotAt V γ α t₁ j * (if σ then (1 : ℝ) else
                  Real.rpow (Rd.lyQ σ V γ α t₁ t₂ / Rd.wAt V γ t₁) aj) := by
              simp only [AnnularResidual.lyLeftAmp]
              rw [if_pos hleft]
            have hdiff : Rd.actInc V γ α s - Rd.actInc V γ α t₁ = τ * Δ := by
              have hsτ' : Rd.actInc V γ α s = Rd.actInc V γ α t₁ + τ * Δ := by
                simpa [Δ] using hsτ
              linarith
            have hexpArg : ampSign N V * bj * (Rd.actInc V γ α s - Rd.actInc V γ α t₁) =
                -(|bj| * L * τ) := by
              rw [hdiff, hκ, hΔeq]
              have hbabs : side * bj = -|bj| :=
                side_mul_neg (by simpa [leftSide, side, bj] using hleft)
              calc sgnB κ * bj * (τ * (sgnB σ * L))
                  = (sgnB κ * sgnB σ * bj) * (L * τ) := by ring
                _ = (side * bj) * (L * τ) := by rw [show sgnB κ * sgnB σ = side from rfl]
                _ = (-|bj|) * (L * τ) := by rw [hbabs]
                _ = -(|bj| * L * τ) := by ring
            have hexpW : Real.exp (-(S.left.weight j : ℝ) * Rd.lyRate D V γ α t₁ t₂ * τ) =
                Real.exp (ampSign N V * bj * (Rd.actInc V γ α s - Rd.actInc V γ α t₁)) := by
              apply congrArg Real.exp
              have hrate : Rd.lyRate D V γ α t₁ t₂ = L / (D : ℝ) := by
                simp [AnnularResidual.lyRate, L]
              rw [hrate, hweight]
              have hchg := charge_rate_mul D (N.profiles.statePower j) L τ hD0 hb (hD j)
              calc -(chargeOf D (N.profiles.statePower j) : ℝ) * (L / (D : ℝ)) * τ
                  = -((chargeOf D (N.profiles.statePower j) : ℝ) * (L / (D : ℝ)) * τ) := by ring
                _ = -(|bj| * L * τ) := by simpa [bj] using congrArg Neg.neg hchg
                _ = ampSign N V * bj * (Rd.actInc V γ α s - Rd.actInc V γ α t₁) := hexpArg.symm
            have hpowA : (if σ then (1 : ℝ) else
                  Real.rpow (Rd.lyQ σ V γ α t₁ t₂ / Rd.wAt V γ t₁) aj) *
                (if σ then Real.rpow Y aj else Real.rpow (Y / (1 + M)) aj) =
                Real.rpow (Rd.wAt V γ s / Rd.wAt V γ t₁) aj := by
              cases hσ : σ
              · change Real.rpow (Rd.lyQ false V γ α t₁ t₂ / Rd.wAt V γ t₁) aj *
                    Real.rpow (Y / (1 + M)) aj =
                  Real.rpow (Rd.wAt V γ s / Rd.wAt V γ t₁) aj
                rw [← hσ, hYQ]
                exact rpow_bridge (Rd.lyQ σ V γ α t₁ t₂) (Rd.wAt V γ t₁) (Rd.wAt V γ s) aj
                  hQpos hw1 hws
              · change (1 : ℝ) * Real.rpow Y aj =
                  Real.rpow (Rd.wAt V γ s / Rd.wAt V γ t₁) aj
                rw [one_mul]
                have hwin1 : win = Rd.wAt V γ t₁ := by simp [win, AnnularResidual.lyIn, hσ]
                have hYeq : Y = Rd.wAt V γ s / win := rfl
                rw [hYeq, hwin1]
            have hreal : Rd.lyLeftAmp side σ V γ α t₁ t₂ j *
                Real.exp (-(S.left.weight j : ℝ) * Rd.lyRate D V γ α t₁ t₂ * τ) *
                (if σ then Real.rpow Y aj else Real.rpow (Y / (1 + M)) aj) =
                Rd.rslotAt V γ α s j := by
              rw [hamp, hexpW]
              have htrans := rslot_transport Rd h hsβ ht₁ hα j
              calc Rd.rslotAt V γ α t₁ j *
                    (if σ then (1 : ℝ) else
                      Real.rpow (Rd.lyQ σ V γ α t₁ t₂ / Rd.wAt V γ t₁) aj) *
                    Real.exp (ampSign N V * bj *
                      (Rd.actInc V γ α s - Rd.actInc V γ α t₁)) *
                    (if σ then Real.rpow Y aj else Real.rpow (Y / (1 + M)) aj)
                  = Rd.rslotAt V γ α t₁ j *
                      ((if σ then (1 : ℝ) else
                          Real.rpow (Rd.lyQ σ V γ α t₁ t₂ / Rd.wAt V γ t₁) aj) *
                        (if σ then Real.rpow Y aj else Real.rpow (Y / (1 + M)) aj)) *
                      Real.exp (ampSign N V * bj *
                        (Rd.actInc V γ α s - Rd.actInc V γ α t₁)) := by ring
                _ = Rd.rslotAt V γ α t₁ j *
                      Real.rpow (Rd.wAt V γ s / Rd.wAt V γ t₁) aj *
                      Real.exp (ampSign N V * (N.profiles.statePower j : ℝ) *
                        (Rd.actInc V γ α s - Rd.actInc V γ α t₁)) := by
                      rw [hpowA]
                _ = Rd.rslotAt V γ α s j := htrans.symm
            rw [hHj, zero_mul, add_zero, hEj, hLC, ← Complex.ofReal_mul]
            exact congrArg (fun t => (t : ℂ)) (by simpa [mul_assoc] using hreal)
          · have hside0 : side ≠ 0 := by
              cases κ <;> cases σ <;> simp [side, sgnB]
            have hbR : bj ≠ 0 := by
              dsimp [bj]
              exact_mod_cast hb
            have hle : 0 ≤ side * bj := by
              have hn : ¬ side * (N.profiles.statePower j : ℝ) < 0 := by
                simpa [leftSide] using hleft
              simpa [bj] using le_of_not_gt hn
            have hright : rightSide side N.profiles.statePower j := by
              have hgt : 0 < side * bj := lt_of_le_of_ne hle (mul_ne_zero hside0 hbR).symm
              simpa [rightSide, bj] using hgt
            have hweight : S.right.weight j = chargeOf D (N.profiles.statePower j) := by
              dsimp only [S, LyRoom.spec, residCharges]
              exact if_pos hright
            have hleft0 : Rd.lyLeftAmp side σ V γ α t₁ t₂ j = 0 := by
              simp only [AnnularResidual.lyLeftAmp]
              rw [if_neg hleft]
            have hEj : lyE ℓ j = 0 := by
              have hpr : layerProfiles S.left (Rd.lyRate D V γ α t₁ t₂) τ
                  (Rd.lyLeftAmp side σ V γ α t₁ t₂) j = 0 := by
                simp only [layerProfiles, hleft0, zero_mul]
              rw [hEℓ]
              simp only [complexify, hpr, Complex.ofReal_zero]
            have hHj : lyH ℓ j = ((Rd.lyRightAmp side σ V γ α t₁ t₂ j *
                Real.exp (-(S.right.weight j : ℝ) * Rd.lyRate D V γ α t₁ t₂ * (1 - τ)) : ℝ) : ℂ) := by
              rw [hHℓ]
              simp only [complexify, layerProfiles]
            have hRC : lyRightPow σ (N.profiles.clockPower j) ℓ =
                ((if σ then Real.rpow (Y / (1 + M)) aj else Real.rpow Y aj : ℝ) : ℂ) := by
              cases σ
              · simp only [lyRightPow]
                simpa [aj] using hstart (N.profiles.clockPower j)
              · simp only [lyRightPow]
                simpa [aj] using hend (N.profiles.clockPower j)
            have hamp : Rd.lyRightAmp side σ V γ α t₁ t₂ j =
                Rd.rslotAt V γ α t₂ j * (if σ then
                  Real.rpow (Rd.lyQ σ V γ α t₁ t₂ / Rd.wAt V γ t₂) aj else (1 : ℝ)) := by
              simp only [AnnularResidual.lyRightAmp]
              rw [if_pos hright]
            have hdiff : Rd.actInc V γ α s - Rd.actInc V γ α t₂ = (τ - 1) * Δ := by
              have hsτ' : Rd.actInc V γ α s = Rd.actInc V γ α t₁ + τ * Δ := by
                simpa [Δ] using hsτ
              have ht2 : Rd.actInc V γ α t₂ = Rd.actInc V γ α t₁ + Δ := by simp [Δ]
              linarith
            have hexpArg : ampSign N V * bj * (Rd.actInc V γ α s - Rd.actInc V γ α t₂) =
                -(|bj| * L * (1 - τ)) := by
              rw [hdiff, hκ, hΔeq]
              have hbabs : side * bj = |bj| :=
                side_mul_pos (by simpa [rightSide, side, bj] using hright)
              calc sgnB κ * bj * ((τ - 1) * (sgnB σ * L))
                  = (sgnB κ * sgnB σ * bj) * (L * (τ - 1)) := by ring
                _ = (side * bj) * (L * (τ - 1)) := by rw [show sgnB κ * sgnB σ = side from rfl]
                _ = |bj| * (L * (τ - 1)) := by rw [hbabs]
                _ = -(|bj| * L * (1 - τ)) := by ring
            have hexpW : Real.exp (-(S.right.weight j : ℝ) * Rd.lyRate D V γ α t₁ t₂ * (1 - τ)) =
                Real.exp (ampSign N V * bj * (Rd.actInc V γ α s - Rd.actInc V γ α t₂)) := by
              apply congrArg Real.exp
              have hrate : Rd.lyRate D V γ α t₁ t₂ = L / (D : ℝ) := by
                simp [AnnularResidual.lyRate, L]
              rw [hrate, hweight]
              have hchg := charge_rate_mul D (N.profiles.statePower j) L (1 - τ) hD0 hb (hD j)
              calc -(chargeOf D (N.profiles.statePower j) : ℝ) * (L / (D : ℝ)) * (1 - τ)
                  = -((chargeOf D (N.profiles.statePower j) : ℝ) * (L / (D : ℝ)) * (1 - τ)) := by
                      ring
                _ = -(|bj| * L * (1 - τ)) := by simpa [bj] using congrArg Neg.neg hchg
                _ = ampSign N V * bj * (Rd.actInc V γ α s - Rd.actInc V γ α t₂) := hexpArg.symm
            have hpowA : (if σ then Real.rpow (Rd.lyQ σ V γ α t₁ t₂ / Rd.wAt V γ t₂) aj else (1 : ℝ)) *
                (if σ then Real.rpow (Y / (1 + M)) aj else Real.rpow Y aj) =
                Real.rpow (Rd.wAt V γ s / Rd.wAt V γ t₂) aj := by
              cases hσ : σ
              · change (1 : ℝ) * Real.rpow Y aj =
                  Real.rpow (Rd.wAt V γ s / Rd.wAt V γ t₂) aj
                rw [one_mul]
                have hwin2 : win = Rd.wAt V γ t₂ := by simp [win, AnnularResidual.lyIn, hσ]
                have hYeq : Y = Rd.wAt V γ s / win := rfl
                rw [hYeq, hwin2]
              · change Real.rpow (Rd.lyQ true V γ α t₁ t₂ / Rd.wAt V γ t₂) aj *
                    Real.rpow (Y / (1 + M)) aj =
                  Real.rpow (Rd.wAt V γ s / Rd.wAt V γ t₂) aj
                rw [← hσ, hYQ]
                exact rpow_bridge (Rd.lyQ σ V γ α t₁ t₂) (Rd.wAt V γ t₂) (Rd.wAt V γ s) aj
                  hQpos hw2 hws
            have hreal : Rd.lyRightAmp side σ V γ α t₁ t₂ j *
                Real.exp (-(S.right.weight j : ℝ) * Rd.lyRate D V γ α t₁ t₂ * (1 - τ)) *
                (if σ then Real.rpow (Y / (1 + M)) aj else Real.rpow Y aj) =
                Rd.rslotAt V γ α s j := by
              rw [hamp, hexpW]
              have htrans := rslot_transport Rd h hsβ ht₂ hα j
              calc Rd.rslotAt V γ α t₂ j *
                    (if σ then Real.rpow (Rd.lyQ σ V γ α t₁ t₂ / Rd.wAt V γ t₂) aj else (1 : ℝ)) *
                    Real.exp (ampSign N V * bj *
                      (Rd.actInc V γ α s - Rd.actInc V γ α t₂)) *
                    (if σ then Real.rpow (Y / (1 + M)) aj else Real.rpow Y aj)
                  = Rd.rslotAt V γ α t₂ j *
                      ((if σ then Real.rpow (Rd.lyQ σ V γ α t₁ t₂ / Rd.wAt V γ t₂) aj else (1 : ℝ)) *
                        (if σ then Real.rpow (Y / (1 + M)) aj else Real.rpow Y aj)) *
                      Real.exp (ampSign N V * bj *
                        (Rd.actInc V γ α s - Rd.actInc V γ α t₂)) := by ring
                _ = Rd.rslotAt V γ α t₂ j *
                      Real.rpow (Rd.wAt V γ s / Rd.wAt V γ t₂) aj *
                      Real.exp (ampSign N V * (N.profiles.statePower j : ℝ) *
                        (Rd.actInc V γ α s - Rd.actInc V γ α t₂)) := by
                      rw [hpowA]
                _ = Rd.rslotAt V γ α s j := htrans.symm
            rw [hEj, zero_mul, zero_add, hHj, hRC, ← Complex.ofReal_mul]
            exact congrArg (fun t => (t : ℂ)) (by simpa [mul_assoc] using hreal)
  have hOℓ : lyO ℓ = argOrdC (argAt N V γ s) := by
    funext i
    have hL : lyO ℓ i = (argOrd ηp i : ℂ) := by
      simp only [lyO, hEta]
      rfl
    rw [hL, hord]
    have hR : argOrdC (argAt N V γ s) i =
        ((argOrd (mkArg (N.factor.ordinary (A.parameter V))
          (N.profiles.value (A.parameter V) (chartAlong P V γ s).1
            (chartAlong P V γ s).2) 0) i : ℝ) : ℂ) := rfl
    rw [hR, argOrd_mkArg]
  have hmap : lyMap N.profiles.clockPower N.profiles.statePower σ ℓ =
      residArg N.profiles.clockPower N.profiles.statePower Rd.pot Rd.rest Rd.shift
        (argAt N V γ s) (ζs : ℂ) := by
    simp only [lyMap, residArg]
    rw [hOℓ, hslots, hZℓ]
  let eps : ℝ := min K.ρ₁ K.ρ₃ / 4
  have heps : 0 < eps := div_pos (lt_min K.ρ₁_pos K.ρ₃_pos) (by norm_num)
  have heps₁ : eps < K.ρ₁ := by
    dsimp [eps]
    have hmin : min K.ρ₁ K.ρ₃ ≤ K.ρ₁ := min_le_left _ _
    have hle : min K.ρ₁ K.ρ₃ / 4 ≤ K.ρ₁ / 4 :=
      div_le_div_of_nonneg_right hmin (by norm_num)
    have hlt : K.ρ₁ / 4 < K.ρ₁ := by linarith [K.ρ₁_pos]
    exact lt_of_le_of_lt hle hlt
  have heps₃ : eps < K.ρ₃ := by
    dsimp [eps]
    have hmin : min K.ρ₁ K.ρ₃ ≤ K.ρ₃ := min_le_right _ _
    have hle : min K.ρ₁ K.ρ₃ / 4 ≤ K.ρ₃ / 4 :=
      div_le_div_of_nonneg_right hmin (by norm_num)
    have hlt : K.ρ₃ / 4 < K.ρ₃ := by linarith [K.ρ₃_pos]
    exact lt_of_le_of_lt hle hlt
  have hhalf₁ : residStateR K.ρ₁ K.ρ₃ < K.ρ₁ := by
    simp only [residStateR]
    have hmin : min K.ρ₁ K.ρ₃ ≤ K.ρ₁ := min_le_left _ _
    have hle : min K.ρ₁ K.ρ₃ / 2 ≤ K.ρ₁ / 2 :=
      div_le_div_of_nonneg_right hmin (by norm_num)
    have hlt : K.ρ₁ / 2 < K.ρ₁ := by linarith [K.ρ₁_pos]
    exact lt_of_le_of_lt hle hlt
  have hhalf₃ : residStateR K.ρ₁ K.ρ₃ < K.ρ₃ := by
    simp only [residStateR]
    have hmin : min K.ρ₁ K.ρ₃ ≤ K.ρ₃ := min_le_right _ _
    have hle : min K.ρ₁ K.ρ₃ / 2 ≤ K.ρ₃ / 2 :=
      div_le_div_of_nonneg_right hmin (by norm_num)
    have hlt : K.ρ₃ / 2 < K.ρ₃ := by linarith [K.ρ₃_pos]
    exact lt_of_le_of_lt hle hlt
  have hprof0 : argProfC (lyMap0 N.profiles.clockPower N.profiles.statePower σ ℓ) =
      lySlots0 N.profiles.clockPower N.profiles.statePower σ ℓ := by
    simp only [lyMap0]
    exact profA_mkArgC (lyO ℓ) (lySlots0 N.profiles.clockPower N.profiles.statePower σ ℓ) (lyZ ℓ)
  have hnnY : 0 ≤ K.Yc + K.ρp := add_nonneg K.Yc_nonneg K.ρp_pos.le
  have hKaMul : K.Yc + K.ρp ≤ (K.Yc + K.ρp) * K.Ka := by
    have h1 : (K.Yc + K.ρp) * 1 ≤ (K.Yc + K.ρp) * K.Ka :=
      mul_le_mul_of_nonneg_left K.Ka_ge hnnY
    simpa using h1
  have hprofEps : ‖argProfC (lyMap0 N.profiles.clockPower N.profiles.statePower σ ℓ)‖ < eps := by
    rw [hprof0]
    refine (pi_norm_lt_iff heps).2 ?_
    intro i
    induction i using Fin.lastCases with
    | last =>
        simp only [lySlots0, Fin.snoc_last]
        rw [hδℓ, hratioC, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs]
        have hle : |δ / Y| ≤ |δ| := by
          rw [abs_div, abs_of_pos hYpos]
          exact div_le_self (abs_nonneg δ) hY1
        exact lt_of_le_of_lt hle (lt_trans hδY (lt_of_le_of_lt hKaMul (by simpa [eps] using K.hY)))
    | cast j =>
        by_cases hb : N.profiles.statePower j = 0
        · simp only [lySlots0, Fin.snoc_castSucc, if_pos hb]
          have hyj : lyY ℓ j = (argProf ηp (Fin.castSucc j) : ℂ) := by
            simp only [lyY, hEta]
            rfl
          have hrpow : 0 < Real.rpow Y (N.profiles.clockPower j : ℝ) := by
            simpa using Real.rpow_pos_of_pos hYpos (N.profiles.clockPower j : ℝ)
          rw [hyj, hstart (N.profiles.clockPower j), Complex.norm_mul, Complex.norm_real,
            Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hrpow]
          have hlt : |argProf ηp (Fin.castSucc j)| *
              Real.rpow Y (N.profiles.clockPower j : ℝ) <
              (K.Yc + K.ρp) * Real.rpow Y (N.profiles.clockPower j : ℝ) :=
            mul_lt_mul_of_pos_right (hslotB j) (Real.rpow_pos_of_pos hYpos _)
          have h1 : (K.Yc + K.ρp) * Real.rpow Y (N.profiles.clockPower j : ℝ) ≤
              (K.Yc + K.ρp) * Real.rpow 64 |(N.profiles.clockPower j : ℝ)| :=
            mul_le_mul_of_nonneg_left (anchor_pow_le N.profiles.clockPower j hY1 hY64) hnnY
          have h2 : (K.Yc + K.ρp) * Real.rpow 64 |(N.profiles.clockPower j : ℝ)| ≤
              (K.Yc + K.ρp) * lyKa N.profiles.clockPower :=
            mul_le_mul_of_nonneg_left (one_pow_le_ka N.profiles.clockPower j) hnnY
          have h3 : (K.Yc + K.ρp) * lyKa N.profiles.clockPower ≤ (K.Yc + K.ρp) * K.Ka :=
            mul_le_mul_of_nonneg_left W.Ka_le hnnY
          exact lt_trans (lt_of_lt_of_le hlt (h1.trans (h2.trans h3))) (by simpa [eps] using K.hY)
        · simp only [lySlots0, Fin.snoc_castSucc, if_neg hb, norm_zero]
          exact heps
  have hordC : argOrdC (lyMap0 N.profiles.clockPower N.profiles.statePower σ ℓ) =
      complexify (argOrd ηp) := by
    simp only [lyMap0, ordA_mkArgC]
    funext i
    simp only [lyO, hEta]
    rfl
  have hsub : complexify (argOrd ηp) - complexify ω₀ = complexify (argOrd ηp - ω₀) := by
    funext i
    simp only [complexify, Pi.sub_apply, Complex.ofReal_sub]
  have hordLt : ‖argOrdC (lyMap0 N.profiles.clockPower N.profiles.statePower σ ℓ) -
      complexify ω₀‖ < K.ρ₁ := by
    rw [hordC, hsub, Hilbert16.TerminalAnnuli.norm_complexify]
    exact hordρ
  have hlastv : (lyMap0 N.profiles.clockPower N.profiles.statePower σ ℓ) (Fin.last _) = (ζs : ℂ) := by
    simp only [lyMap0, lastA_mkArgC, hZℓ]
  have hstate : |ζs| < residStateR K.ρ₁ K.ρ₃ := by simpa [ζs] using hz
  have hlast₁ : ‖(lyMap0 N.profiles.clockPower N.profiles.statePower σ ℓ) (Fin.last _) - 0‖ < K.ρ₁ := by
    rw [hlastv, sub_zero, Complex.norm_real, Real.norm_eq_abs]
    exact lt_trans hstate hhalf₁
  have hlast₃ : ‖(lyMap0 N.profiles.clockPower N.profiles.statePower σ ℓ) (Fin.last _)‖ < K.ρ₃ := by
    rw [hlastv, Complex.norm_real, Real.norm_eq_abs]
    exact lt_trans hstate hhalf₃
  have hpoly : lyMap0 N.profiles.clockPower N.profiles.statePower σ ℓ ∈
      polyC (r := N.profiles.count + 1) (complexify ω₀) 0 K.ρ₁ :=
    ⟨hordLt, lt_trans hprofEps heps₁, hlast₁⟩
  have hdom : lyMap0 N.profiles.clockPower N.profiles.statePower σ ℓ ∈ Rd.resid.domain :=
    Rd.resid_room ⟨hpoly, ⟨lt_trans hprofEps heps₃, hlast₃⟩⟩
  have hzero : Rd.resid.value (lyMap0 N.profiles.clockPower N.profiles.statePower σ ℓ) = 0 := by
    apply Rd.resid_zero _ hdom
    intro j hj
    rw [hprof0]
    simp only [lySlots0, Fin.snoc_castSucc]
    rw [if_neg hj]
  have hratex : layerRate _ _ _ x = L / (D : ℝ) := by
    rw [hrate]
    simp [AnnularResidual.lyRate, L]
  have hRV : S.field.realValue (layerArgs S x τ ζs) = (S.field.value ℓ).re := by
    dsimp [BoundedAnalyticField.realValue, ℓ, complexify]
    rfl
  have hbase := layerField_eq_of_base S (LyRoom.spec_base_zero W side σ D c hcW) x τ ζs
  have hval : S.field.value ℓ =
      ((side * (D : ℝ) : ℝ) : ℂ) * lyFactor σ ℓ *
        (Rd.resid.value (lyMap N.profiles.clockPower N.profiles.statePower σ ℓ) -
          Rd.resid.value (lyMap0 N.profiles.clockPower N.profiles.statePower σ ℓ)) := by
    simp only [S, LyRoom.spec, lyField, lyValue, Rd]
    rfl
  have hfacC : lyFactor σ ℓ = ((Y / (Y + δ) : ℝ) : ℂ) := by
    rw [lyFactor, hratioC, hδℓ, ← Complex.ofReal_add, ← Complex.ofReal_div]
  have hYδ : 0 < Y + δ := by
    have hlow : -(1 / 16) < δ := (abs_lt.mp hδ16).1
    linarith [hY1, hlow]
  have hsumId : Y + δ = (Rd.wAt V γ s + Rd.gammaAt V γ α) / win := by
    dsimp [Y, δ]
    field_simp [hwin.ne']
  have hden : 0 < Rd.wAt V γ s + Rd.gammaAt V γ α := by
    have hmul : 0 < (Y + δ) * win := mul_pos hYδ hwin
    rw [hsumId, div_mul_cancel₀ _ hwin.ne'] at hmul
    exact hmul
  have hfracW : Y / (Y + δ) = Rd.wAt V γ s / (Rd.wAt V γ s + Rd.gammaAt V γ α) := by
    have hYeq : Y = Rd.wAt V γ s / win := rfl
    rw [hsumId, hYeq]
    field_simp [hwin.ne', hYδ.ne', hden.ne']
  have hsqσ := Hilbert16.BoxKernels.sgnB_sq σ
  have hLside : L * side = Δ * sgnB κ := by
    calc L * side = (sgnB σ * Δ) * side := by rw [hLΔ]
      _ = (sgnB σ * Δ) * (sgnB κ * sgnB σ) := rfl
      _ = Δ * sgnB κ * (sgnB σ * sgnB σ) := by ring
      _ = Δ * sgnB κ * 1 := by rw [hsqσ]
      _ = Δ * sgnB κ := by ring
  have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hD0
  have hre : (S.field.value ℓ).re =
      (side * (D : ℝ)) * (Y / (Y + δ)) *
        (Rd.resid.value (residArg N.profiles.clockPower N.profiles.statePower Rd.pot Rd.rest
          Rd.shift (argAt N V γ s) (ζs : ℂ))).re := by
    rw [hval, hmap, hzero, sub_zero, hfacC]
    exact mul_re_real (side * (D : ℝ)) (Y / (Y + δ)) _
  rw [hbase, hratex, hRV, hre]
  have hcancel : (L / (D : ℝ)) * ((side * (D : ℝ)) * (Y / (Y + δ)) *
      (Rd.resid.value (residArg N.profiles.clockPower N.profiles.statePower Rd.pot Rd.rest
        Rd.shift (argAt N V γ s) (ζs : ℂ))).re) =
      (L * side) * (Rd.wAt V γ s / (Rd.wAt V γ s + Rd.gammaAt V γ α)) *
        (Rd.resid.value (residArg N.profiles.clockPower N.profiles.statePower Rd.pot Rd.rest
          Rd.shift (argAt N V γ s) (ζs : ℂ))).re := by
    rw [hfracW]
    field_simp [hDne]
  rw [hcancel, hLside]
  ring

theorem LyRoom.ly_path_solution {K : LyConst}
    (W : LyRoom N.factor.field.value N.profiles.clockPower N.profiles.statePower ω₀ K)
    (hc : N.clockPower = 1) (hm : N.statePower = 1) {D : ℕ} (hD0 : 0 < D)
    (hD : ∀ j, ((D : ℚ) * N.profiles.statePower j).den = 1)
    {V : PolynomialVectorField} {γ : ℝ → Plane} {α β : ℝ} (h : ResidualPath W.Rd V γ α β)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc α β) (ht₂ : t₂ ∈ Icc α β) (h₁₂ : t₁ < t₂)
    (κ σ : Bool) (hκ : ampSign N V = sgnB κ)
    (hsign : 0 < sgnB σ * (W.Rd.actInc V γ α t₂ - W.Rd.actInc V γ α t₁))
    (c : ℝ × Space (lyDim N.factor.ordinaryCount N.profiles.count)) (hcW : c ∈ W.centerSet)
    (R : LayerRoom (W.spec (sgnB κ * sgnB σ) σ D c hcW))
    (hx : W.physPoint (sgnB κ * sgnB σ) σ D c hcW V γ α t₁ t₂ ∈ R.domain)
    (hz : ∀ s ∈ Icc t₁ t₂, |W.Rd.zAt V γ α s| < residStateR K.ρ₁ K.ρ₃) :
    ∃ y : ℝ → ℝ, y 0 = W.Rd.zAt V γ α t₁ ∧ y 1 = W.Rd.zAt V γ α t₂ ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt y
        (layerField (W.spec (sgnB κ * sgnB σ) σ D c hcW)
          (W.physPoint (sgnB κ * sgnB σ) σ D c hcW V γ α t₁ t₂) τ (y τ)) τ := by
  classical
  let Rd := W.Rd
  let θ : ℝ → ℝ := fun t => Rd.actInc V γ α t
  let ζ : ℝ → ℝ := Rd.zAt V γ α
  let w : ℝ → ℝ := fun t => Rd.wAt V γ t
  let γ₀ : ℝ := Rd.gammaAt V γ α
  have hαβ : α ≤ β := le_trans ht₁.1 ht₁.2
  have hα : α ∈ Icc α β := ⟨le_rfl, hαβ⟩
  have hPath : ∀ s, s ∈ uIcc t₁ t₂ → s ∈ Icc α β := fun s hs => by
    rw [uIcc_of_le h₁₂.le] at hs
    exact ⟨le_trans ht₁.1 hs.1, le_trans hs.2 ht₂.2⟩
  let θ' : ℝ → ℝ := fun s =>
    if hs : s ∈ uIcc t₁ t₂ then
      Classical.choose (Rd.action_deriv hc hm h s (hPath s hs)) * (1 + γ₀ / w s)
    else 0
  let Gf : ℝ → ℝ := fun s =>
    sgnB κ * (w s / (w s + γ₀)) *
      (Rd.resid.value (residArg N.profiles.clockPower N.profiles.statePower Rd.pot Rd.rest
        Rd.shift (argAt N V γ s) (ζ s : ℂ))).re
  have hθderiv : ∀ s ∈ uIcc t₁ t₂, HasDerivAt θ (θ' s) s := by
    intro s hs
    let e := Rd.action_deriv hc hm h s (hPath s hs)
    let w' := Classical.choose e
    have hw' : HasDerivAt (Rd.wAt V γ) w' s := (Classical.choose_spec e).1
    have hder := actInc_deriv_path Rd h hα (hPath s hs) hw'
    simpa [θ, θ', w, γ₀, hs, e, w'] using hder
  have hθne : ∀ s ∈ uIcc t₁ t₂, θ' s ≠ 0 := by
    intro s hs
    let e := Rd.action_deriv hc hm h s (hPath s hs)
    let w' := Classical.choose e
    have hwne : w' ≠ 0 := (Classical.choose_spec e).2.1
    have hθ' : θ' s = w' * (1 + γ₀ / w s) := by simp [θ', hs, e, w']
    have hws : 0 < w s := (wAt_pos_path Rd h (hPath s hs)).1
    have hγeq : Rd.gammaAt V γ s = γ₀ := Rd.gamma_const hc hm h s (hPath s hs) α hα
    have habs : |γ₀ / w s| < 1 / 2 := by
      simpa [w, γ₀, hγeq] using (wAt_pos_path Rd h (hPath s hs)).2
    have hsum : 1 + γ₀ / w s ≠ 0 := by
      have := (abs_lt.mp habs).1
      linarith
    rw [hθ']
    exact mul_ne_zero hwne hsum
  have hζderiv : ∀ s ∈ uIcc t₁ t₂, HasDerivAt ζ (Gf s * θ' s) s := by
    intro s hs
    let e := Rd.action_deriv hc hm h s (hPath s hs)
    let w' := Classical.choose e
    have hw' : HasDerivAt (Rd.wAt V γ) w' s := (Classical.choose_spec e).1
    have hsI : s ∈ Icc t₁ t₂ := by rwa [uIcc_of_le h₁₂.le] at hs
    have hflow := Rd.resid_flow hc hm h hα (hPath s hs) (hz s hsI) hw'
    have hθ' : θ' s = w' * (1 + γ₀ / w s) := by simp [θ', hs, e, w']
    have hws : 0 < w s := (wAt_pos_path Rd h (hPath s hs)).1
    have hγeq : Rd.gammaAt V γ s = γ₀ := Rd.gamma_const hc hm h s (hPath s hs) α hα
    have habs : |γ₀ / w s| < 1 / 2 := by
      simpa [w, γ₀, hγeq] using (wAt_pos_path Rd h (hPath s hs)).2
    have hden : w s + γ₀ ≠ 0 := by
      have hratio : 1 / 2 < 1 + γ₀ / w s := by
        have := (abs_lt.mp habs).1
        linarith
      have hpos : 0 < w s * (1 + γ₀ / w s) := mul_pos hws (by linarith)
      have hrewrite : w s * (1 + γ₀ / w s) = w s + γ₀ := by
        field_simp [hws.ne']
      have hpos' : 0 < w s + γ₀ := by rwa [hrewrite] at hpos
      exact hpos'.ne'
    have hfac : (w s / (w s + γ₀)) * (1 + γ₀ / w s) = 1 := by
      field_simp [hws.ne', hden]
    have heq : (ampSign N V * (Rd.resid.value (residArg N.profiles.clockPower
        N.profiles.statePower Rd.pot Rd.rest Rd.shift (argAt N V γ s) (ζ s : ℂ))).re) * w' =
        Gf s * θ' s := by
      rw [hθ', hκ]
      calc (sgnB κ * (Rd.resid.value (residArg N.profiles.clockPower N.profiles.statePower
              Rd.pot Rd.rest Rd.shift (argAt N V γ s) (ζ s : ℂ))).re) * w'
          = sgnB κ * (Rd.resid.value (residArg N.profiles.clockPower N.profiles.statePower
              Rd.pot Rd.rest Rd.shift (argAt N V γ s) (ζ s : ℂ))).re * w' *
              ((w s / (w s + γ₀)) * (1 + γ₀ / w s)) := by rw [hfac, mul_one]
        _ = (sgnB κ * (w s / (w s + γ₀)) * (Rd.resid.value (residArg N.profiles.clockPower
              N.profiles.statePower Rd.pot Rd.rest Rd.shift (argAt N V γ s) (ζ s : ℂ))).re) *
              (w' * (1 + γ₀ / w s)) := by ring
    simpa [ζ] using hflow.congr_deriv heq
  have htheta_ne : t₁ ≠ t₂ := ne_of_lt h₁₂
  obtain ⟨hθends, y, hy0, hy1, hyd⟩ := normalized_clock htheta_ne hθderiv hθne hζderiv
  refine ⟨y, ?_, ?_, ?_⟩
  · simpa [ζ, Rd] using hy0
  · simpa [ζ, Rd] using hy1
  · intro τ hτ
    obtain ⟨s, hs, hfrac, hyus, hder⟩ := hyd τ hτ
    have hθden : θ t₂ - θ t₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hθends)
    have hsAct : θ s = θ t₁ + τ * (θ t₂ - θ t₁) := by
      have hmul := (div_eq_iff hθden).mp hfrac
      linarith
    have hsI : s ∈ Icc t₁ t₂ := by rwa [uIcc_of_le h₁₂.le] at hs
    have hsτ : Rd.actInc V γ α s =
        Rd.actInc V γ α t₁ + τ * (Rd.actInc V γ α t₂ - Rd.actInc V γ α t₁) := by
      simpa [θ] using hsAct
    have hpass := layerField_passage W hc hm hD0 hD h ht₁ ht₂ h₁₂ κ σ hκ hsign c hcW R hx
      hsI hτ hsτ (hz s hsI)
    have heq : (θ t₂ - θ t₁) * Gf s =
        layerField (W.spec (sgnB κ * sgnB σ) σ D c hcW)
          (W.physPoint (sgnB κ * sgnB σ) σ D c hcW V γ α t₁ t₂) τ (y τ) := by
      rw [hyus]
      simpa [θ, Gf, w, γ₀, ζ, Rd] using hpass.symm
    exact hder.congr_deriv heq

end Hilbert16.PowerAnnuli
