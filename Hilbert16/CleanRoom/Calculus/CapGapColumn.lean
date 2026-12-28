import Hilbert16.CleanRoom.Calculus.EntireCapColumn
import Hilbert16.PackageProofs.PathEstimates.Construction.CapVerticalBounds
import Hilbert16.PackageProofs.PathEstimates.Construction.CxCapAux
import Hilbert16.PackageProofs.PathEstimates.Construction.CxFree
import Hilbert16.PackageProofs.PathEstimates.Construction.CxGood
import Hilbert16.PackageProofs.PathEstimates.Construction.EntireCap
import Hilbert16.PackageProofs.PathEstimates.Construction.EntireCapDefs
import Hilbert16.PackageProofs.PathEstimates.Construction.RealCalc
import Hilbert16.PackageProofs.PathEstimates.Construction.RealCap
import Hilbert16.PackageProofs.PathEstimates.Construction.RealClasses
import Hilbert16.PackageProofs.PathEstimates.Construction.VertCalc
/-! # The vertical jets of a capped gap from its real jets

At one column the two real jets of a capped gap bound the cost of the cap in either regime:
if the gap is small against the cap value, the second jet pays the square of the child's rate,
and otherwise the first jet bounds that rate by the gap. So the vertical jets of the gap obey
the bounds of its real jets, with constants which do not see the tuning.
Source: `02-flags.tex:305–322,426–447,519–552`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.PackageProofs.PathEstimates

/-- The quotient of the gap by the cap value below which the correction is linear. -/
def capCut : ℝ := Real.exp (-10) / 2

/-- The relative remainder of a cap at the cut. -/
def capLoss : ℝ := 1 - (1 + capCut) * Real.exp (-capCut)

theorem capCut_pos : 0 < capCut := by unfold capCut; positivity

theorem capCut_small : capCut ≤ 1 / 8 := by
  have h : Real.exp (-10) ≤ 1 / 8 := by
    rw [Real.exp_neg]
    have : (8 : ℝ) ≤ Real.exp 10 := by linarith only [Real.add_one_le_exp (10 : ℝ)]
    simpa only [one_div] using inv_anti₀ (by norm_num) this
  unfold capCut
  linarith only [h, Real.exp_pos (-10)]

private theorem remainder_strictMono : StrictMonoOn (fun r : ℝ => 1 - (1 + r) * Real.exp (-r)) (Ici 0) := by
  have d (t : ℝ) : HasDerivAt (fun r : ℝ => 1 - (1 + r) * Real.exp (-r)) (t * Real.exp (-t)) t := by
    have h : HasDerivAt (fun r : ℝ => 1 - (1 + r) * Real.exp (-r))
        (-(1 * Real.exp (-t) + (1 + t) * (Real.exp (-t) * -1))) t :=
      (((hasDerivAt_id' t).const_add 1).mul (hasDerivAt_id' t).neg.exp).const_sub 1
    convert h using 1
    ring
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun t _ => (d t).continuousAt.continuousWithinAt) ?_
  intro t ht
  rw [interior_Ici] at ht
  rw [(d t).deriv]
  exact mul_pos ht (Real.exp_pos _)

theorem capLoss_pos : 0 < capLoss := by
  have h := remainder_strictMono (show (0 : ℝ) ∈ Ici 0 from le_refl (0 : ℝ)) (show capCut ∈ Ici 0 from capCut_pos.le)
    capCut_pos
  simpa [capLoss] using h

variable {x₀ a τ : ℝ} {f : ℝ → ℝ}

/-- In the small regime the second real jet of the gap pays the square of the child's rate.
Source: `02-flags.tex:426–447`. -/
theorem smallCap_rate_cost (hx : 0 < x₀) (hτ : 0 < τ) (hf : Smooth f) {u J : ℝ}
    (small : expGap x₀ a u / (τ * Real.exp (f u)) ≤ 1 / 8) (rate : 8 ≤ deriv f u)
    (curve : |deriv (deriv f) u| ≤ deriv f u ^ 2 / 16)
    (second : |deriv (deriv (capFun x₀ a τ f)) u| ≤ J * capFun x₀ a τ f u) (hJ : 0 ≤ J) :
    expGap x₀ a u / (τ * Real.exp (f u)) * deriv f u ^ 2 ≤ 10 * (J + 1) := by
  obtain ⟨_, jet⟩ := capFun_two_jets (a := a) hx hτ hf u
  obtain ⟨rem, remNonneg, remSmall⟩ := capFun_remainder (a := a) (f := f) hx hτ u
  set x := expGap x₀ a u
  set y := τ * Real.exp (f u)
  set r := x / y
  set g := capFun x₀ a τ f u
  set l := deriv f u
  have xpos : 0 < x := expGap_pos hx a u
  have ypos : 0 < y := capValue_pos hτ u
  have rpos : 0 < r := div_pos xpos ypos
  have yr : y * r = x := mul_div_cancel₀ _ ypos.ne'
  have gx : g ≤ x := capFun_le_left hx hτ u
  set A := x * Real.exp (-r)
  have Alow : 7 / 8 * x ≤ A := by
    have e : 7 / 8 ≤ Real.exp (-r) := by linarith only [Real.add_one_le_exp (-r), small]
    linarith only [mul_le_mul_of_nonneg_left e xpos.le]
  have Aup : A ≤ x := mul_le_of_le_one_right xpos.le (Real.exp_le_one_iff.mpr (by linarith only [rpos]))
  have Apos : 0 < A := mul_pos xpos (Real.exp_pos _)
  have gA : g - A ≤ x * r / 2 := by
    rw [rem]
    calc
      _ ≤ y * (r ^ 2 / 2) := mul_le_mul_of_nonneg_left remSmall ypos.le
      _ = x * r / 2 := by rw [← yr]; ring
  have gA0 : 0 ≤ g - A := by rw [rem]; exact mul_nonneg ypos.le remNonneg
  set c := r * l ^ 2
  have cpos : 0 ≤ c := by positivity
  have xc : 0 ≤ x * c := mul_nonneg xpos.le cpos
  have lsq : 0 ≤ l ^ 2 := sq_nonneg l
  have first : |(deriv (deriv f) u + l ^ 2) * (g - A)| ≤ 17 / 32 * (x * c) := by
    rw [abs_mul, abs_of_nonneg gA0]
    have s : |deriv (deriv f) u + l ^ 2| ≤ 17 / 16 * l ^ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg lsq]
      linarith only [curve]
    calc
      _ ≤ 17 / 16 * l ^ 2 * (x * r / 2) := mul_le_mul s gA gA0 (by positivity)
      _ = 17 / 32 * (x * c) := by ring
  have lead : 49 / 64 * (x * c) ≤ l * (l - 1) * (r * A) := by
    have s : 7 / 8 * l ^ 2 ≤ l * (l - 1) := by nlinarith only [rate]
    have t : 7 / 8 * (r * x) ≤ r * A := by
      calc
        _ = r * (7 / 8 * x) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left Alow rpos.le
    calc
      _ = 7 / 8 * l ^ 2 * (7 / 8 * (r * x)) := by ring
      _ ≤ _ := mul_le_mul s t (by positivity) (by nlinarith only [rate])
  have last : A * (1 - r + r * l) ≤ x + x * c / 8 := by
    have rl : r * l ≤ c / 8 := by
      have : 8 * l ≤ l ^ 2 := by nlinarith only [rate]
      have := mul_le_mul_of_nonneg_left this rpos.le
      linarith only [this]
    have nonneg : 0 ≤ 1 - r + r * l := by nlinarith only [small, mul_nonneg rpos.le (by linarith only [rate] : 0 ≤ l)]
    calc
      _ ≤ x * (1 - r + r * l) := mul_le_mul_of_nonneg_right Aup nonneg
      _ ≤ x * (1 + c / 8) := mul_le_mul_of_nonneg_left (by linarith only [rl, rpos]) xpos.le
      _ = _ := by ring
  have jetBound : -(J * x) ≤ deriv (deriv (capFun x₀ a τ f)) u :=
    (neg_le_neg (mul_le_mul_of_nonneg_left gx hJ)).trans (abs_le.mp second).1
  rw [jet] at jetBound
  have up := (abs_le.mp first).2
  have total : x * c ≤ x * (10 * (J + 1)) := by nlinarith only [jetBound, up, lead, last, xc, mul_nonneg hJ xpos.le]
  exact le_of_mul_le_mul_left total xpos

/-- In the large regime the first real jet of the gap bounds the child's rate.
Source: `02-flags.tex:426–447`. -/
theorem largeCap_rate (hx : 0 < x₀) (hτ : 0 < τ) (hf : Smooth f) {u J : ℝ}
    (large : capCut ≤ expGap x₀ a u / (τ * Real.exp (f u))) (rate : 0 ≤ deriv f u)
    (first : |deriv (capFun x₀ a τ f) u| ≤ J * capFun x₀ a τ f u) :
    deriv f u ≤ J / capLoss := by
  obtain ⟨jet, _⟩ := capFun_two_jets (a := a) hx hτ hf u
  obtain ⟨rem, _, _⟩ := capFun_remainder (a := a) (f := f) hx hτ u
  set x := expGap x₀ a u
  set y := τ * Real.exp (f u)
  set r := x / y
  set g := capFun x₀ a τ f u
  have ypos : 0 < y := capValue_pos hτ u
  have xpos : 0 < x := expGap_pos hx a u
  have gpos : 0 < g := capFun_pos hx hτ u
  have gy : g ≤ y := capFun_le_right hx hτ u
  have mono : capLoss ≤ 1 - (1 + r) * Real.exp (-r) :=
    remainder_strictMono.monotoneOn (show capCut ∈ Ici 0 from capCut_pos.le)
      (show r ∈ Ici 0 from capCut_pos.le.trans large) large
  have low : g * capLoss ≤ g - x * Real.exp (-r) := by
    rw [rem]
    exact mul_le_mul gy mono capLoss_pos.le ypos.le
  have bound := (le_abs_self _).trans first
  rw [jet] at bound
  have A0 : 0 ≤ x * Real.exp (-r) := by positivity
  rw [le_div_iff₀ capLoss_pos]
  have product := mul_le_mul_of_nonneg_left low rate
  refine le_of_mul_le_mul_left ?_ gpos
  linarith only [product, bound, A0]

/-- The vertical jets of a capped gap obey the bound of its two real jets, with an enlarged
constant and power. The child enters through its rate at the column, and nothing is asked
of the tuning. Source: `02-flags.tex:305–322,426–447,519–552`. -/
theorem capGap_vertical {Q : ℝ} (hQ : 1 ≤ Q) (p : ℕ) :
    ∃ (K : ℝ) (p' : ℕ) (floor : ℝ), 0 ≤ K ∧ 1 ≤ floor ∧
      ∀ {x₀ a τ : ℝ} {f : ℝ → ℝ} {u : ℝ}, 0 < x₀ → 0 < τ → Smooth f →
        floor ≤ capFun x₀ a τ f u → 8 ≤ deriv f u → |deriv (deriv f) u| ≤ deriv f u ^ 2 / 16 →
        |deriv (capFun x₀ a τ f) u| ≤ Q * capFun x₀ a τ f u * plog p (capFun x₀ a τ f u) →
        |deriv (deriv (capFun x₀ a τ f)) u| ≤ Q * capFun x₀ a τ f u * plog p (capFun x₀ a τ f u) →
        ∀ {ρ : ℝ} {G : ℝ → ℂ}, ρ * capFun x₀ a τ f u ≤ 8 → VSm G (Ioo (-ρ) ρ) →
          (∀ w ∈ Ioo (-ρ) ρ, ‖G w‖ ≤ 10) → (∀ w ∈ Ioo (-ρ) ρ, ‖G w‖ ≤ 2 * deriv f u * |w|) →
          (∀ w ∈ Ioo (-ρ) ρ, ‖iteratedDeriv 1 G w‖ ≤ 2 * deriv f u) →
          (∀ w ∈ Ioo (-ρ) ρ, ‖iteratedDeriv 2 G w‖ ≤ deriv f u ^ 2) →
          VJ 2 (K * capFun x₀ a τ f u * plog p' (capFun x₀ a τ f u))
            (fun w => ((τ * Real.exp (f u) : ℝ) : ℂ) * Complex.exp (G w) *
              (1 - Complex.exp (-(((expGap x₀ a u : ℝ) : ℂ) * Complex.exp (Complex.I * w)) /
                (((τ * Real.exp (f u) : ℝ) : ℂ) * Complex.exp (G w))))) (Ioo (-ρ) ρ) := by
  let B := Q / capLoss
  have Bpos : 0 < B := div_pos (by linarith only [hQ]) capLoss_pos
  obtain ⟨cut, slow⟩ := eventually_plog_div_le B p (show (0 : ℝ) < 1 / 64 by norm_num)
  let floor := max 16 cut
  let small := smallCapConst * 2 * (21 * Q)
  let e := capCoreConst 2 * 4 * (1 + 32 * (1 + 3 * B ^ 2) ^ 2) ^ 2
  have smallNonneg : 0 ≤ small := by
    have : 0 ≤ smallCapConst := by unfold smallCapConst; positivity
    positivity
  have largeNonneg : 0 ≤ e := by have := capCoreConst_nonneg 2; positivity
  refine ⟨small + e, p + p * 8, floor, add_nonneg smallNonneg largeNonneg,
    (by norm_num : (1 : ℝ) ≤ 16).trans (le_max_left _ _), ?_⟩
  intro x₀ a τ f u hx hτ hf big rate curve jet1 jet2 ρ G short smooth near lip first second
  set g := capFun x₀ a τ f u
  set l := deriv f u
  set x := expGap x₀ a u
  set y := τ * Real.exp (f u)
  have xpos : 0 < x := expGap_pos hx a u
  have ypos : 0 < y := capValue_pos hτ u
  have g16 : 16 ≤ g := (le_max_left _ _).trans big
  have g1 : 1 ≤ g := by linarith only [g16]
  have gpos : 0 < g := by linarith only [g1]
  have pl : 1 ≤ plog p g := one_le_plog g1 p
  have pp : 1 ≤ plog (p + p * 8) g := one_le_plog g1 _
  have half : min x y / 2 ≤ g := capFun_lower hx hτ u
  have U : IsOpen (Ioo (-ρ) ρ) := isOpen_Ioo
  have JQ : 0 ≤ Q * plog p g := by positivity
  have reorder : Q * g * plog p g = Q * plog p g * g := by ring
  have shape : (fun w : ℝ => ((y : ℝ) : ℂ) * Complex.exp (G w) *
      (1 - Complex.exp (-((x : ℂ) * Complex.exp (Complex.I * w)) / ((y : ℂ) * Complex.exp (G w))))) =
      fun w : ℝ => (y : ℂ) * Complex.exp (G w) *
        (1 - Complex.exp (-(((x : ℂ) * Complex.exp (Complex.I * w)) / ((y : ℂ) * Complex.exp (G w))))) := by
    funext w
    rw [neg_div]
  rw [shape]
  rcases le_total (x / y) capCut with low | high
  · have cost := smallCap_rate_cost (a := a) hx hτ hf (low.trans capCut_small) rate curve
      (jet2.trans_eq reorder) JQ
    have inside : x / y * Real.exp 10 ≤ 1 / 2 := by
      calc
        _ ≤ capCut * Real.exp 10 := mul_le_mul_of_nonneg_right low (Real.exp_pos _).le
        _ = 1 / 2 := by
          unfold capCut
          rw [div_mul_eq_mul_div, ← Real.exp_add]
          norm_num
    have base := smallCap_vertical U smooth xpos.le ypos (by linarith only [rate]) inside near first second
    refine base.mono ?_
    have xg : x ≤ 2 * g := by
      have : x ≤ y := by
        have := low.trans (capCut_small.trans (by norm_num : (1 : ℝ) / 8 ≤ 1))
        rwa [div_le_one ypos] at this
      rw [min_eq_left this] at half
      linarith only [half]
    have constNonneg : 0 ≤ smallCapConst := by unfold smallCapConst; positivity
    have factor : 1 + x / y * l ^ 2 ≤ 21 * Q * plog p g := by
      have : 1 ≤ Q * plog p g := by nlinarith only [hQ, pl]
      linarith only [cost, this]
    have wide : plog p g ≤ plog (p + p * 8) g := plog_mono_pow g1 (Nat.le_add_right _ _)
    calc
      _ ≤ smallCapConst * (2 * g) * (21 * Q * plog p g) :=
        mul_le_mul (mul_le_mul_of_nonneg_left xg constNonneg) factor (by positivity) (by positivity)
      _ = small * g * plog p g := by ring
      _ ≤ (small + e) * g * plog (p + p * 8) g :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right largeNonneg) gpos.le) wide
          (by linarith only [pl]) (by positivity)
  · have childRate : l ≤ B * plog p g := by
      have h := largeCap_rate (a := a) hx hτ hf high (by linarith only [rate]) (jet1.trans_eq reorder)
      exact h.trans_eq (by ring)
    have tiny : l ≤ 1 / 64 * g := childRate.trans (slow g ((le_max_right _ _).trans big))
    let M := 3 * l ^ 2
    have Mn : 0 ≤ M := by positivity
    have jets : VJ 2 M G (Ioo (-ρ) ρ) := by
      intro w hw t ht ht2
      interval_cases t
      · refine (first w hw).trans ?_
        change 2 * l ≤ 3 * l ^ 2
        nlinarith only [rate]
      · refine (second w hw).trans ?_
        change l ^ 2 ≤ 3 * l ^ 2
        linarith only [sq_nonneg l]
    have width (w : ℝ) (hw : w ∈ Ioo (-ρ) ρ) : |w| * g ≤ 8 := by
      have : |w| ≤ ρ := (abs_lt.mpr hw).le
      exact (mul_le_mul_of_nonneg_right this gpos.le).trans short
    have quarter (w : ℝ) (hw : w ∈ Ioo (-ρ) ρ) : ‖G w‖ ≤ 1 / 4 := by
      refine (lip w hw).trans ?_
      have := mul_le_mul_of_nonneg_right tiny (abs_nonneg w)
      nlinarith only [this, width w hw]
    have hw1 (w : ℝ) (hw : w ∈ Ioo (-ρ) ρ) : |w| ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left g16 (abs_nonneg w)
      linarith only [this, width w hw]
    intro w hw t ht ht2
    let X : ℝ → ℂ := vexp x 0
    have Xeq (w : ℝ) : X w = (x : ℂ) * Complex.exp (Complex.I * w) := by simp [X, vexp]
    have Xn (w : ℝ) : ‖X w‖ = x := by
      rw [show X = vexp x 0 from rfl, norm_vexp, Real.exp_zero, mul_one, abs_of_pos xpos]
    have Xj (s : ℕ) (w : ℝ) : ‖iteratedDeriv s X w‖ ≤ ‖X w‖ := by
      rw [show X = vexp x 0 from rfl, iteratedDeriv_vexp, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    have yne : (y : ℂ) ≠ 0 := by exact_mod_cast ypos.ne'
    have sector : ‖X w / ((y : ℂ) * Complex.exp (G w))‖ / 2 ≤ (X w / ((y : ℂ) * Complex.exp (G w))).re := by
      have value : X w / ((y : ℂ) * Complex.exp (G w)) = ((x / y : ℝ) : ℂ) * Complex.exp (Complex.I * w - G w) := by
        rw [Xeq, Complex.exp_sub]
        push_cast
        field_simp
      have q0 : 0 < x / y := div_pos xpos ypos
      rw [value, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos q0, Complex.norm_exp,
        Complex.re_ofReal_mul, Complex.exp_re]
      have angle : |(Complex.I * (w : ℂ) - G w).im| ≤ 1 := by
        have im : (Complex.I * (w : ℂ) - G w).im = w - (G w).im := by simp
        rw [im]
        refine (abs_sub _ _).trans ?_
        linarith only [hw1 w hw, (Complex.abs_im_le_norm (G w)).trans (quarter w hw)]
      have cosine := half_le_cos angle
      have := mul_le_mul_of_nonneg_left cosine
        (mul_nonneg q0.le (Real.exp_pos (Complex.I * (w : ℂ) - G w).re).le)
      linarith only [this]
    have core := entireCap_jets U yne (vexp_smooth x 0 _) smooth hw (S := 2) Mn (fun s _ => Xj s w)
      (fun s hs hs2 => jets w hw s hs hs2) (fun _ => sector) t ht ht2
    have rewriteCap : (fun v : ℝ => (y : ℂ) * Complex.exp (G v) * (1 - Complex.exp (-(((x : ℂ) *
        Complex.exp (Complex.I * v)) / ((y : ℂ) * Complex.exp (G v)))))) =
        fun v => (y : ℂ) * Complex.exp (G v) * (1 - Complex.exp (-(vexp x 0 v / ((y : ℂ) * Complex.exp (G v))))) := by
      funext v
      rw [show vexp x 0 v = (x : ℂ) * Complex.exp (Complex.I * v) from Xeq v]
    rw [rewriteCap]
    refine core.trans ?_
    have Yn : ‖(y : ℂ) * Complex.exp (G w)‖ ≤ 2 * y := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ypos, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ ypos.le
      rw [Complex.norm_exp]
      exact (Real.exp_le_exp.mpr (((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans
        ((quarter w hw).trans (by norm_num : (1 : ℝ) / 4 ≤ 1 / 2)))).trans exp_half_le_two
    have size : min ‖vexp x 0 w‖ ‖(y : ℂ) * Complex.exp (G w)‖ ≤ 4 * g := by
      have : min ‖X w‖ ‖(y : ℂ) * Complex.exp (G w)‖ ≤ 2 * min x y := by
        rw [Xn]
        rcases le_total x y with h | h
        · rw [min_eq_left h]; exact (min_le_left _ _).trans (by linarith only [xpos])
        · rw [min_eq_right h]; exact (min_le_right _ _).trans Yn
      exact this.trans (by linarith only [half])
    have P1 : 1 ≤ plog p g ^ 2 := one_le_pow₀ pl
    have lamBound : capLambda 2 M ≤ 32 * (1 + 3 * B ^ 2) ^ 2 * plog p g ^ 4 := by
      have lsq : l ^ 2 ≤ B ^ 2 * plog p g ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith only [rate]) childRate 2
      have one : 1 + M ≤ (1 + 3 * B ^ 2) * plog p g ^ 2 := by
        change 1 + 3 * l ^ 2 ≤ _
        nlinarith only [lsq, P1]
      have sq := pow_le_pow_left₀ (by positivity) one 2
      unfold capLambda
      norm_num [Nat.factorial]
      calc
        _ = 32 * (1 + M) ^ 2 := by ring
        _ ≤ 32 * ((1 + 3 * B ^ 2) * plog p g ^ 2) ^ 2 := mul_le_mul_of_nonneg_left sq (by norm_num)
        _ = _ := by ring
    have P4 : 1 ≤ plog p g ^ 4 := one_le_pow₀ pl
    have lamPos : 0 ≤ capLambda 2 M := zero_le_one.trans (capLambda_one_le 2 Mn)
    have base : 1 + min 1 (‖vexp x 0 w‖ / ‖(y : ℂ) * Complex.exp (G w)‖) * capLambda 2 M ≤
        (1 + 32 * (1 + 3 * B ^ 2) ^ 2) * plog p g ^ 4 := by
      have h := mul_le_mul_of_nonneg_right (min_le_left 1 (‖vexp x 0 w‖ / ‖(y : ℂ) * Complex.exp (G w)‖)) lamPos
      nlinarith only [h, lamBound, P4]
    have one : 1 ≤ 1 + min 1 (‖vexp x 0 w‖ / ‖(y : ℂ) * Complex.exp (G w)‖) * capLambda 2 M :=
      le_add_of_nonneg_right (mul_nonneg (le_min zero_le_one (by positivity)) lamPos)
    have power : (1 + min 1 (‖vexp x 0 w‖ / ‖(y : ℂ) * Complex.exp (G w)‖) * capLambda 2 M) ^ t ≤
        (1 + 32 * (1 + 3 * B ^ 2) ^ 2) ^ 2 * plog (p * 8) g := by
      calc
        _ ≤ (1 + min 1 (‖vexp x 0 w‖ / ‖(y : ℂ) * Complex.exp (G w)‖) * capLambda 2 M) ^ 2 :=
          pow_le_pow_right₀ one ht2
        _ ≤ ((1 + 32 * (1 + 3 * B ^ 2) ^ 2) * plog p g ^ 4) ^ 2 := pow_le_pow_left₀ (by linarith only [one]) base 2
        _ = _ := by rw [plog_mul]; ring
    have coreNonneg := capCoreConst_nonneg 2
    have wide : plog (p * 8) g ≤ plog (p + p * 8) g := plog_mono_pow g1 (Nat.le_add_left _ _)
    calc
      _ ≤ capCoreConst 2 * (4 * g) * ((1 + 32 * (1 + 3 * B ^ 2) ^ 2) ^ 2 * plog (p * 8) g) :=
        mul_le_mul (mul_le_mul_of_nonneg_left size coreNonneg) power (by linarith only [one, pow_nonneg (zero_le_one.trans one) t])
          (by positivity)
      _ = e * g * plog (p * 8) g := by ring
      _ ≤ (small + e) * g * plog (p + p * 8) g :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left smallNonneg) gpos.le) wide
          (plog_nonneg g1 _) (by positivity)

#print axioms smallCap_rate_cost
#print axioms largeCap_rate
#print axioms capGap_vertical

end Hilbert16.CleanRoom
