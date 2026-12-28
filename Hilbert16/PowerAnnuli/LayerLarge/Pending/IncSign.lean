import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.Family
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.Additive.Pending.ActionDeriv
import Hilbert16.PowerAnnuli.Additive.Pending.GammaConst
import Hilbert16.PowerAnnuli.Additive.ResidualBase
import Hilbert16.PowerAnnuli.Additive.ResidualLemmas
import Hilbert16.PowerAnnuli.Additive.ResidualPath
import Hilbert16.PowerAnnuli.AnnularDiagonal
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.PowerAnnuli.LayerLarge.Point
import Hilbert16.PowerAnnuli.Pending.UnitClockDynamics
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.ReparamIcc
/-!
# The action increases with the clock: `ly_inc_sign`
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (sgnB argOrdC argProfC baseBoxC mkArg mkArgC)

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : AnnulusData P ε} {ω₀ : Space N.factor.ordinaryCount} {ρ₁ ρ₃ M C : ℝ}

private theorem complexify_re_eq {n : ℕ} (z : ComplexSpace n) (hz : ∀ i, (z i).im = 0) :
    complexify (fun i => (z i).re) = z := by
  funext i
  exact Complex.ext (by simp [complexify]) (by simpa [complexify] using (hz i).symm)

/- The pure potential and the shift stay at least `1/2` on a residual path, so the
action clock `w = |A| T Re(H₀) Re(h)` is positive. -/
private theorem clockFactor_bounds (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C)
    {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (h : ResidualPath Rd V curve start finish) {t : ℝ} (ht : t ∈ Icc start finish) :
    (1 / 2 : ℝ) ≤ (Rd.pot (zeroProfA (argAt N V curve t))).re ∧
      (1 / 2 : ℝ) ≤ (Rd.shift (argAt N V curve t)).re ∧
      0 < Rd.wAt V curve t := by
  have hbox : argAt N V curve t ∈ baseBoxC (complexify ω₀) ρ₁ := h.box t ht
  have hρ₁ : 0 < ρ₁ := lt_of_le_of_lt (norm_nonneg _) hbox.2
  have hw0 : zeroProfA (argAt N V curve t) ∈ baseBoxC (complexify ω₀) ρ₁ :=
    zeroProfA_mem hρ₁ hbox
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
              (zeroProfA (argAt N V curve t))).re - 1| := by rw [heq]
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
  refine ⟨hpot, hshift, ?_⟩
  simp only [AnnularResidual.wAt]
  exact mul_pos (mul_pos (mul_pos (abs_pos.mpr hamp) hT)
    (lt_of_lt_of_le (by norm_num) hpot)) (lt_of_lt_of_le (by norm_num) hshift)

/- On a realized argument the ratio `R / (H₀ h)` is the real quotient `γ / w`. -/
private theorem ratioA_eq_gammaDiv (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C)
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
    have him := Rd.pot_real (fun i => (zeroProfA (argAt N V curve t) i).re) hmem
    rwa [hcr] at him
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
  have hbounds := clockFactor_bounds Rd h ht
  have hden0 : (Rd.pot (zeroProfA (argAt N V curve t))).re *
      (Rd.shift (argAt N V curve t)).re ≠ 0 := by
    exact (mul_pos (lt_of_lt_of_le (by norm_num) hbounds.1)
      (lt_of_lt_of_le (by norm_num) hbounds.2.1)).ne'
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
    field_simp [hamp, hT, hden0]
  have hratioC : ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve t) =
      (((Rd.rest (argAt N V curve t)).re /
        ((Rd.pot (zeroProfA (argAt N V curve t))).re *
          (Rd.shift (argAt N V curve t)).re) : ℝ) : ℂ) := by
    unfold ratioA
    conv_lhs => rw [hrestR, hpotR, hshiftR, ← Complex.ofReal_mul, ← Complex.ofReal_div]
  rw [hratioC, hgw]

/- Along a residual path `w > 0` and `|γ / w| < 1/2`. -/
private theorem wAt_pos_ratio (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C)
    {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (h : ResidualPath Rd V curve start finish) {t : ℝ} (ht : t ∈ Icc start finish) :
    0 < Rd.wAt V curve t ∧ |Rd.gammaAt V curve t / Rd.wAt V curve t| < 1 / 2 := by
  have hpos : 0 < Rd.wAt V curve t := (clockFactor_bounds Rd h ht).2.2
  refine ⟨hpos, ?_⟩
  have hbox : argAt N V curve t ∈ baseBoxC (complexify ω₀) ρ₁ := h.box t ht
  have hratio := ratioA_eq_gammaDiv Rd h ht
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
    calc ‖ratioA Rd.pot Rd.rest Rd.shift (argAt N V curve t)‖
        ≤ C * ‖argProfC (argAt N V curve t)‖ := hsize
      _ < C * (min ρ₃ (1 / 2) / C) := mul_lt_mul_of_pos_left hsmall hCpos
      _ = min ρ₃ (1 / 2) := by field_simp [hCpos.ne']
      _ ≤ 1 / 2 := min_le_right _ _

private theorem diagRe_pos_on (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C)
    {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (h : ResidualPath Rd V curve start finish) {s : ℝ} (hs : s ∈ Icc start finish) :
    0 < diagRe N V curve s := by
  have hnear := Rd.diag_near (argAt N V curve s) (h.box s hs)
  have hre : |(diagInput N.factor.field.value N.profiles.statePower
      (argAt N V curve s) - 1).re| ≤
      ‖diagInput N.factor.field.value N.profiles.statePower (argAt N V curve s) - 1‖ :=
    Complex.abs_re_le_norm _
  have h2 : |(diagInput N.factor.field.value N.profiles.statePower
      (argAt N V curve s)).re - 1| ≤ 1 / 2 := by
    simpa using hre.trans hnear
  have hb := abs_le.mp h2
  unfold diagRe
  linarith

private theorem actionMap_hasDerivAt (γ₀ w₀ x : ℝ) (hw₀ : 0 < w₀) (hx : 0 < x) :
    HasDerivAt (fun t => t - w₀ + γ₀ * Real.log (t / w₀)) (1 + γ₀ / x) x := by
  have hdiv : HasDerivAt (fun t => t / w₀) (1 / w₀) x := by
    simpa using (hasDerivAt_id x).div_const w₀
  have hlog : HasDerivAt (fun t => Real.log (t / w₀)) ((1 / w₀) / (x / w₀)) x :=
    hdiv.log (div_pos hx hw₀).ne'
  have hlog' : HasDerivAt (fun t => Real.log (t / w₀)) (1 / x) x := by
    apply hlog.congr_deriv
    field_simp [hw₀.ne', hx.ne']
  have hid : HasDerivAt (fun t => t - w₀) 1 x := by
    simpa using (hasDerivAt_id x).sub_const w₀
  have hsum := hid.add (hlog'.const_mul γ₀)
  apply hsum.congr_deriv
  field_simp [hx.ne']

/- `W ↦ W - w₀ + γ log(W / w₀)` is strictly increasing where `|γ / W| < 1/2`. -/
private theorem actionMap_strictMono {w₀ γ₀ : ℝ} (hw₀ : 0 < w₀) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q)
    (hbound : ∀ x ∈ Icc (min p q) (max p q), |γ₀ / x| < 1 / 2) :
    StrictMonoOn (fun t => t - w₀ + γ₀ * Real.log (t / w₀))
      (Icc (min p q) (max p q)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun x => 1 + γ₀ / x)
    (convex_Icc _ _) ?_ ?_ ?_
  · intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le (lt_min hp hq) hx.1
    exact (actionMap_hasDerivAt γ₀ w₀ x hw₀ hxpos).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : min p q < x ∧ x < max p q := by simpa [interior_Icc] using hx
    have hxpos : 0 < x := lt_of_lt_of_le (lt_min hp hq) hx'.1.le
    exact (actionMap_hasDerivAt γ₀ w₀ x hw₀ hxpos).hasDerivWithinAt
  · intro x hx
    have hx' : min p q < x ∧ x < max p q := by simpa [interior_Icc] using hx
    have hb := abs_lt.mp (hbound x ⟨hx'.1.le, hx'.2.le⟩)
    linarith

private theorem Icc_endpoints_subset_image {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    Icc (min (f a) (f b)) (max (f a) (f b)) ⊆ f '' Icc a b := by
  intro y hy
  rcases le_total (f a) (f b) with hle | hle
  · exact intermediate_value_Icc hab hf (by simpa [min_eq_left hle, max_eq_right hle] using hy)
  · exact intermediate_value_Icc' hab hf (by simpa [min_eq_right hle, max_eq_left hle] using hy)

private theorem strictMonoOn_diff_mul_pos {f : ℝ → ℝ} {x y : ℝ}
    (hf : StrictMonoOn f (Icc (min x y) (max x y))) (hxy : x ≠ y) :
    0 < (f y - f x) * (y - x) := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have hx : x ∈ Icc (min x y) (max x y) := by
      rw [min_eq_left hlt.le, max_eq_right hlt.le]
      exact left_mem_Icc.mpr hlt.le
    have hy : y ∈ Icc (min x y) (max x y) := by
      rw [min_eq_left hlt.le, max_eq_right hlt.le]
      exact right_mem_Icc.mpr hlt.le
    have := hf hx hy hlt
    nlinarith
  · have hx : x ∈ Icc (min x y) (max x y) := by
      rw [min_eq_right hgt.le, max_eq_left hgt.le]
      exact right_mem_Icc.mpr hgt.le
    have hy : y ∈ Icc (min x y) (max x y) := by
      rw [min_eq_right hgt.le, max_eq_left hgt.le]
      exact left_mem_Icc.mpr hgt.le
    have := hf hy hx hgt
    nlinarith

private theorem log_diff_mul_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    0 < (Real.log y - Real.log x) * (y - x) := by
  have hsub : Icc (min x y) (max x y) ⊆ Ioi 0 := by
    intro z hz
    exact lt_of_lt_of_le (lt_min hx hy) hz.1
  exact strictMonoOn_diff_mul_pos (Real.strictMonoOn_log.mono hsub) hxy

private theorem mul_pos_of_three {p q r s : ℝ}
    (hpq : 0 < p * q) (hqr : 0 < q * r) (hrs : 0 < r * s) : 0 < p * s := by
  have hprod : 0 < (p * q) * (r * s) := mul_pos hpq hrs
  have hrew : (p * q) * (r * s) = (p * s) * (q * r) := by ring
  exact (mul_pos_iff_of_pos_right hqr).1 (by rw [← hrew]; exact hprod)

/- Proof sketch. On the residual path `1 + Re ratioA > 1/2` (`ratio_size`, `small`: `‖ratioA‖ ≤
C ‖argProfC‖ < 1/2`), `diagRe > 0` (`diag_near`) and `wAt > 0` (`|A| > 0` on the piece, `T > 0`,
`Re (H₀ h) > 0` by `base_eq`, `diag_near`, `shift_near`). `action_deriv` gives `w' ≠ 0` with the
sign of the clock velocity, and `unit_clock_dynamics` gives `(log T)' ≠ 0` with the same sign
(`T > 0`); both are strictly monotone in the same direction on `Icc α β` (`clock_reparam_Icc`,
TerminalAnnuli/ReparamIcc.lean, or a derivative-sign argument), so `σ (w(t₂) - w(t₁)) > 0`.
The map `W ↦ W - w(α) + γ log (W / w(α))` is strictly increasing on `W > |γ|`, and
`γ = gammaAt α = gammaAt s` (`gamma_const`) with `|γ / w(s)| = |Re ratioA| < 1/2`; hence
`σ (actInc α t₂ - actInc α t₁) > 0`. -/
/-- Along a residual path the action increment from the left end moves with
the clock. -/
theorem AnnularResidual.ly_inc_sign (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C) (hc : N.clockPower = 1)
    (hm : N.statePower = 1) {V : PolynomialVectorField} {γ : ℝ → Plane} {α β : ℝ}
    (h : ResidualPath Rd V γ α β) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc α β) (ht₂ : t₂ ∈ Icc α β)
    (σ : Bool) (hT : 0 < sgnB σ * (clockAt P V (γ t₂) - clockAt P V (γ t₁))) :
    0 < sgnB σ * (Rd.actInc V γ α t₂ - Rd.actInc V γ α t₁) := by
  have hT₁pos : 0 < clockAt P V (γ t₁) := P.positive_clock _ (h.region t₁ ht₁)
  have hT₂pos : 0 < clockAt P V (γ t₂) := P.positive_clock _ (h.region t₂ ht₂)
  have hTne : clockAt P V (γ t₂) ≠ clockAt P V (γ t₁) := by
    intro heq
    have : sgnB σ * (clockAt P V (γ t₂) - clockAt P V (γ t₁)) = 0 := by simp [heq]
    linarith
  have htne : t₁ ≠ t₂ := by
    intro heq
    apply hTne
    simp [heq]
  have hαβ : α < β := by
    by_contra hnb
    have hβα : β ≤ α := le_of_not_gt hnb
    have ht₁eq : t₁ = α := le_antisymm (le_trans ht₁.2 hβα) ht₁.1
    have ht₂eq : t₂ = α := le_antisymm (le_trans ht₂.2 hβα) ht₂.1
    exact htne (ht₁eq.trans ht₂eq.symm)
  have hαmem : α ∈ Icc α β := left_mem_Icc.mpr hαβ.le
  let a : ℝ := min t₁ t₂
  let b : ℝ := max t₁ t₂
  have hab : a < b := by
    rcases lt_or_gt_of_ne htne with hlt | hgt
    · simpa [a, b, min_eq_left hlt.le, max_eq_right hlt.le] using hlt
    · simpa [a, b, min_eq_right hgt.le, max_eq_left hgt.le] using hgt
  have ht₁ab : t₁ ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht₂ab : t₂ ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  have hI : Icc a b ⊆ Icc α β := by
    intro s hs
    exact ⟨le_trans (le_min ht₁.1 ht₂.1) hs.1, le_trans hs.2 (max_le ht₁.2 ht₂.2)⟩
  let θ : ℝ → ℝ := fun s => Real.log (clockAt P V (γ s))
  let θ' : ℝ → ℝ := fun s =>
    P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (γ s))) / clockAt P V (γ s)
  have hθd : ∀ s ∈ Icc a b, HasDerivAt θ (θ' s) s := by
    intro s hs
    have hs' := hI hs
    obtain ⟨hlog, -, -⟩ :=
      unit_clock_dynamics N hc V h.degree γ s (h.solution s hs') (h.region s hs')
    simpa [θ, θ'] using hlog
  have hθ0 : ∀ s ∈ Icc a b, θ' s ≠ 0 := by
    intro s hs
    have hs' := hI hs
    obtain ⟨-, hne, -⟩ :=
      unit_clock_dynamics N hc V h.degree γ s (h.solution s hs') (h.region s hs')
    simpa [θ'] using hne
  let wderiv : ℝ → ℝ := fun s =>
    if hsm : s ∈ Icc α β then Classical.choose (Rd.action_deriv hc hm h s hsm) else 0
  have hwspec : ∀ s ∈ Icc α β,
      HasDerivAt (Rd.wAt V γ) (wderiv s) s ∧ wderiv s ≠ 0 ∧
        wderiv s * (1 + (ratioA Rd.pot Rd.rest Rd.shift (argAt N V γ s)).re) =
          |N.amplitude (A.parameter V)| *
            P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (γ s))) *
            diagRe N V γ s := by
    intro s hs
    have hch := Classical.choose_spec (Rd.action_deriv hc hm h s hs)
    have hwderiv_eq : wderiv s =
        Classical.choose (Rd.action_deriv hc hm h s hs) := dite_eq_left hs
    rw [hwderiv_eq]
    exact hch
  let G : ℝ → ℝ := fun s => wderiv s / θ' s
  have hGpos : ∀ s ∈ Icc a b, 0 < G s := by
    intro s hs
    have hs' := hI hs
    have hspec := hwspec s hs'
    set vel := P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (γ s)))
    set Tk := clockAt P V (γ s)
    set den := 1 + (ratioA Rd.pot Rd.rest Rd.shift (argAt N V γ s)).re
    have hre : (ratioA Rd.pot Rd.rest Rd.shift (argAt N V γ s)).re =
        Rd.gammaAt V γ s / Rd.wAt V γ s := by
      rw [ratioA_eq_gammaDiv Rd h hs']
      simp
    have hden : 0 < den := by
      have habs : |(ratioA Rd.pot Rd.rest Rd.shift (argAt N V γ s)).re| < 1 / 2 := by
        rw [hre]
        exact (wAt_pos_ratio Rd h hs').2
      have hb := abs_lt.mp habs
      unfold den
      linarith
    have hTpos : 0 < Tk := P.positive_clock _ (h.region s hs')
    have hθeq : θ' s = vel / Tk := rfl
    have hvel0 : vel ≠ 0 := by
      intro hvel
      have : θ' s = 0 := by simp [hθeq, hvel]
      exact hθ0 s hs this
    have hdiag : 0 < diagRe N V γ s := diagRe_pos_on Rd h hs'
    have hamp : 0 < |N.amplitude (A.parameter V)| := by
      refine abs_pos.mpr ?_
      simpa only [append_castAdd_param] using
        N.amplitude_nonzero (Fin.append (A.parameter V) (planeCoordinates (γ s)))
          (h.region s hs')
    have heq : wderiv s * den =
        |N.amplitude (A.parameter V)| * vel * diagRe N V γ s := by
      simpa [den, vel] using hspec.2.2
    have hw' : wderiv s =
        |N.amplitude (A.parameter V)| * vel * diagRe N V γ s / den :=
      (eq_div_iff hden.ne').2 heq
    have hGeq : G s = wderiv s * Tk / vel := by
      simp only [G, hθeq]
      field_simp [hvel0, hTpos.ne']
    rw [hGeq, hw']
    have hgoal : |N.amplitude (A.parameter V)| * vel * diagRe N V γ s / den * Tk / vel =
        |N.amplitude (A.parameter V)| * Tk * diagRe N V γ s / den := by
      field_simp [hvel0, hden.ne']
    rw [hgoal]
    exact div_pos (mul_pos (mul_pos hamp hTpos) hdiag) hden
  have hGv : ∀ s ∈ Icc a b, HasDerivAt (Rd.wAt V γ) (G s * θ' s) s := by
    intro s hs
    have hw := (hwspec s (hI hs)).1
    refine hw.congr_deriv ?_
    simp only [G]
    field_simp [hθ0 s hs]
  obtain ⟨W, -, hWeq, hWd⟩ :=
    clock_reparam_Icc (θ := θ) (v := Rd.wAt V γ) (θ' := θ') (G := G) hab hθd hθ0 hGv
  have hθne : θ t₂ ≠ θ t₁ := by
    intro heq
    apply hTne
    apply le_antisymm
    · refine le_of_not_gt ?_
      intro hlt
      exact (ne_of_lt ((Real.log_lt_log_iff hT₁pos hT₂pos).2 hlt)) heq.symm
    · refine le_of_not_gt ?_
      intro hlt
      exact (ne_of_lt ((Real.log_lt_log_iff hT₂pos hT₁pos).2 hlt)) heq
  have hθcont : ContinuousOn θ (Icc a b) := fun s hs =>
    (hθd s hs).continuousAt.continuousWithinAt
  have hθmm : min (θ t₁) (θ t₂) = min (θ a) (θ b) ∧
      max (θ t₁) (θ t₂) = max (θ a) (θ b) := by
    rcases le_total t₁ t₂ with hle | hle
    · simp [a, b, min_eq_left hle, max_eq_right hle]
    · simp [a, b, min_eq_right hle, max_eq_left hle, min_comm, max_comm]
  have hθsurj : Icc (min (θ t₁) (θ t₂)) (max (θ t₁) (θ t₂)) ⊆ θ '' Icc a b := by
    simpa [hθmm.1, hθmm.2] using Icc_endpoints_subset_image hab.le hθcont
  have hWmono : StrictMonoOn W (Icc (min (θ t₁) (θ t₂)) (max (θ t₁) (θ t₂))) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
    · intro u hu
      obtain ⟨s, hs, hsθ⟩ := hθsurj hu
      have hd := hWd s hs
      rw [hsθ] at hd
      exact hd.continuousAt.continuousWithinAt
    · intro u hu
      obtain ⟨s, hs, hsθ⟩ := hθsurj (interior_subset hu)
      have hd := hWd s hs
      rw [hsθ] at hd
      rw [hd.deriv]
      exact hGpos s hs
  have hwθ : 0 < (Rd.wAt V γ t₂ - Rd.wAt V γ t₁) * (θ t₂ - θ t₁) := by
    have hmul := strictMonoOn_diff_mul_pos hWmono hθne.symm
    rw [hWeq t₁ ht₁ab, hWeq t₂ ht₂ab] at hmul
    exact hmul
  have hθT : 0 < (θ t₂ - θ t₁) * (clockAt P V (γ t₂) - clockAt P V (γ t₁)) := by
    simpa [θ] using log_diff_mul_pos hT₁pos hT₂pos hTne.symm
  have hw₁ : 0 < Rd.wAt V γ t₁ := (wAt_pos_ratio Rd h ht₁).1
  have hw₂ : 0 < Rd.wAt V γ t₂ := (wAt_pos_ratio Rd h ht₂).1
  have hwα : 0 < Rd.wAt V γ α := (wAt_pos_ratio Rd h hαmem).1
  have hwcont : ContinuousOn (Rd.wAt V γ) (Icc a b) := fun s hs =>
    (hwspec s (hI hs)).1.continuousAt.continuousWithinAt
  have hwmm : min (Rd.wAt V γ t₁) (Rd.wAt V γ t₂) = min (Rd.wAt V γ a) (Rd.wAt V γ b) ∧
      max (Rd.wAt V γ t₁) (Rd.wAt V γ t₂) = max (Rd.wAt V γ a) (Rd.wAt V γ b) := by
    rcases le_total t₁ t₂ with hle | hle
    · simp [a, b, min_eq_left hle, max_eq_right hle]
    · simp [a, b, min_eq_right hle, max_eq_left hle, min_comm, max_comm]
  have hbound : ∀ x ∈ Icc (min (Rd.wAt V γ t₁) (Rd.wAt V γ t₂))
      (max (Rd.wAt V γ t₁) (Rd.wAt V γ t₂)),
      |Rd.gammaAt V γ α / x| < 1 / 2 := by
    intro x hx
    rw [hwmm.1, hwmm.2] at hx
    obtain ⟨s, hs, hsx⟩ := Icc_endpoints_subset_image hab.le hwcont hx
    have hγs := Rd.gamma_const hc hm h α hαmem s (hI hs)
    have hr := (wAt_pos_ratio Rd h (hI hs)).2
    rw [← hsx, hγs]
    exact hr
  have hφmono := actionMap_strictMono (w₀ := Rd.wAt V γ α) (γ₀ := Rd.gammaAt V γ α)
    hwα hw₁ hw₂ hbound
  have hwne : Rd.wAt V γ t₁ ≠ Rd.wAt V γ t₂ := by
    intro heq
    have : (Rd.wAt V γ t₂ - Rd.wAt V γ t₁) * (θ t₂ - θ t₁) = 0 := by simp [heq]
    linarith
  have hAw : 0 <
      ((Rd.wAt V γ t₂ - Rd.wAt V γ α +
          Rd.gammaAt V γ α * Real.log (Rd.wAt V γ t₂ / Rd.wAt V γ α)) -
        (Rd.wAt V γ t₁ - Rd.wAt V γ α +
          Rd.gammaAt V γ α * Real.log (Rd.wAt V γ t₁ / Rd.wAt V γ α))) *
      (Rd.wAt V γ t₂ - Rd.wAt V γ t₁) :=
    strictMonoOn_diff_mul_pos hφmono hwne
  have hact (t : ℝ) : Rd.actInc V γ α t =
      Rd.wAt V γ t - Rd.wAt V γ α +
        Rd.gammaAt V γ α * Real.log (Rd.wAt V γ t / Rd.wAt V γ α) := by
    simp [AnnularResidual.actInc]
  have hAw' : 0 < (Rd.actInc V γ α t₂ - Rd.actInc V γ α t₁) *
      (Rd.wAt V γ t₂ - Rd.wAt V γ t₁) := by
    simpa [hact t₁, hact t₂] using hAw
  have hAT : 0 < (Rd.actInc V γ α t₂ - Rd.actInc V γ α t₁) *
      (clockAt P V (γ t₂) - clockAt P V (γ t₁)) :=
    mul_pos_of_three hAw' hwθ hθT
  set δA := Rd.actInc V γ α t₂ - Rd.actInc V γ α t₁
  set δT := clockAt P V (γ t₂) - clockAt P V (γ t₁)
  have hδTne : δT ≠ 0 := sub_ne_zero.mpr hTne
  have hsq : 0 < δT * δT := mul_self_pos.mpr hδTne
  have hdiv : 0 < δA / δT := by
    have hrew : δA / δT = (δA * δT) / (δT * δT) := by field_simp [hδTne]
    rw [hrew]
    exact div_pos hAT hsq
  have hscaled : sgnB σ * δA = (δA / δT) * (sgnB σ * δT) := by
    have hcancel : δA = (δA / δT) * δT := (div_mul_cancel₀ δA hδTne).symm
    conv_lhs => rw [hcancel]
    exact mul_left_comm (sgnB σ) (δA / δT) δT
  rw [hscaled]
  exact mul_pos hdiv hT

end Hilbert16.PowerAnnuli
