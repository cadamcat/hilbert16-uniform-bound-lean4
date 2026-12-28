import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.PackageProofs.PathEstimates.Construction.CapPhiBound
import Hilbert16.PackageProofs.PathEstimates.Construction.CapPhiComp
import Hilbert16.PackageProofs.PathEstimates.Construction.CapPhiDifferentiable
import Hilbert16.PackageProofs.PathEstimates.Construction.CapPhiIdentity
import Hilbert16.PackageProofs.PathEstimates.Construction.CxFree
import Hilbert16.PackageProofs.PathEstimates.Construction.EntireCap
import Hilbert16.PackageProofs.PathEstimates.Construction.EntireCapDefs
import Hilbert16.PackageProofs.PathEstimates.Construction.ProductJets
import Hilbert16.PackageProofs.PathEstimates.Construction.RealCalc
import Hilbert16.PackageProofs.PathEstimates.Construction.RealCap
import Hilbert16.PackageProofs.PathEstimates.Construction.RealClasses
import Hilbert16.PackageProofs.PathEstimates.Construction.VertCalc
/-! # The two vertical jets of an entire cap at one column

The cap of an exponential gap has two regimes. When the gap is small against the cap value,
the relative correction is linear in the quotient, so the second jet costs the quotient times
the square of the child's rate. The real second jet of the same gap pays that cost. In the
other regime the first real jet bounds the child's rate by the gap itself. No lower bound of
the tuning of the cap is used.
Source: `02-flags.tex:305–322,426–447,519–552`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.PackageProofs.PathEstimates

private theorem iteratedDeriv_two' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) :
    iteratedDeriv 2 g = deriv (deriv g) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

section Vertical

variable {U : Set ℝ}

private theorem secondDeriv_exp (hU : IsOpen U) {h : ℝ → ℂ} (smooth : VSm h U) {w : ℝ} (hw : w ∈ U) :
    iteratedDeriv 1 (fun v => Complex.exp (h v)) w = Complex.exp (h w) * iteratedDeriv 1 h w ∧
      iteratedDeriv 2 (fun v => Complex.exp (h v)) w =
        Complex.exp (h w) * (iteratedDeriv 1 h w ^ 2 + iteratedDeriv 2 h w) := by
  have diff (v : ℝ) (hv : v ∈ U) : HasDerivAt h (deriv h v) v :=
    ((smooth.contDiffAt hU hv 1).differentiableAt (by norm_num)).hasDerivAt
  have first (v : ℝ) (hv : v ∈ U) : HasDerivAt (fun v => Complex.exp (h v)) (Complex.exp (h v) * deriv h v) v :=
    (diff v hv).cexp
  have twice : HasDerivAt (deriv h) (deriv (deriv h) w) w := by
    have two : ContDiffOn ℝ (1 + 1) h U := by exact_mod_cast smooth 2
    have one := ((contDiffOn_succ_iff_deriv_of_isOpen hU).mp two).2.2
    exact ((one.contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num)).hasDerivAt
  have near : deriv (fun v => Complex.exp (h v)) =ᶠ[nhds w] fun v => Complex.exp (h v) * deriv h v := by
    filter_upwards [hU.mem_nhds hw] with v hv
    exact (first v hv).deriv
  refine ⟨by rw [iteratedDeriv_one, iteratedDeriv_one]; exact (first w hw).deriv, ?_⟩
  rw [iteratedDeriv_two', iteratedDeriv_two', iteratedDeriv_one, near.deriv_eq]
  refine ((first w hw).mul twice).deriv.trans ?_
  ring

/-- The constant of the two vertical jets of a small cap. -/
def smallCapConst : ℝ := 360 * Real.exp 10

/-- When the quotient of the gap by the cap value is small, the two jets of the capped gap cost
at most the quotient times the square of the child's rate.
Source: `02-flags.tex:426–447,519–552`. -/
theorem smallCap_vertical (hU : IsOpen U) {G : ℝ → ℂ} (smooth : VSm G U) {x y L : ℝ}
    (hx : 0 ≤ x) (hy : 0 < y) (hL : 1 ≤ L) (small : x / y * Real.exp 10 ≤ 1 / 2)
    (near : ∀ w ∈ U, ‖G w‖ ≤ 10) (first : ∀ w ∈ U, ‖iteratedDeriv 1 G w‖ ≤ 2 * L)
    (second : ∀ w ∈ U, ‖iteratedDeriv 2 G w‖ ≤ L ^ 2) :
    VJ 2 (smallCapConst * x * (1 + x / y * L ^ 2))
      (fun w => (y : ℂ) * Complex.exp (G w) * (1 - Complex.exp (-(((x : ℂ) * Complex.exp (Complex.I * w)) /
        ((y : ℂ) * Complex.exp (G w)))))) U := by
  let r := x / y
  have hr : 0 ≤ r := div_nonneg hx hy.le
  let ρ := r * Real.exp 10
  have hρ : 0 ≤ ρ := mul_nonneg hr (Real.exp_pos _).le
  have ρhalf : ρ ≤ 1 / 2 := small
  let h : ℝ → ℂ := fun w => Complex.I * w - G w
  have line : VSm (fun w : ℝ => Complex.I * (w : ℂ)) U := fun n =>
    (contDiff_const.mul Complex.ofRealCLM.contDiff).contDiffOn
  have hsm : VSm h U := line.sub smooth
  have lineD (w : ℝ) : HasDerivAt (fun w : ℝ => Complex.I * (w : ℂ)) Complex.I w := by
    simpa using ((hasDerivAt_id w).ofReal_comp).const_mul Complex.I
  have line1 : iteratedDeriv 1 (fun w : ℝ => Complex.I * (w : ℂ)) = fun _ => Complex.I := by
    rw [iteratedDeriv_one]; exact funext fun w => (lineD w).deriv
  have line2 : iteratedDeriv 2 (fun w : ℝ => Complex.I * (w : ℂ)) = fun _ => 0 := by
    rw [iteratedDeriv_succ, line1]; simp
  have h1 (w : ℝ) (hw : w ∈ U) : ‖iteratedDeriv 1 h w‖ ≤ 3 * L := by
    have e : iteratedDeriv 1 h w = Complex.I - iteratedDeriv 1 G w := by
      rw [show h = (fun w : ℝ => Complex.I * (w : ℂ)) - G from rfl,
        iteratedDeriv_sub (line.contDiffAt hU hw 1) (smooth.contDiffAt hU hw 1), line1]
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_I]
    linarith only [first w hw, hL]
  have h2 (w : ℝ) (hw : w ∈ U) : ‖iteratedDeriv 2 h w‖ ≤ L ^ 2 := by
    have e : iteratedDeriv 2 h w = -iteratedDeriv 2 G w := by
      rw [show h = (fun w : ℝ => Complex.I * (w : ℂ)) - G from rfl,
        iteratedDeriv_sub (line.contDiffAt hU hw 2) (smooth.contDiffAt hU hw 2), line2, zero_sub]
    rw [e, norm_neg]
    exact second w hw
  let ζ : ℝ → ℂ := fun w => (r : ℂ) * Complex.exp (h w)
  have ζsm : VSm ζ U := hsm.cexp.const_mul _
  have expBound (w : ℝ) (hw : w ∈ U) : ‖Complex.exp (h w)‖ ≤ Real.exp 10 := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have re : (h w).re = -(G w).re := by simp [h]
    rw [re]
    exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (near w hw))
  have rnorm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  have ζ0 (w : ℝ) (hw : w ∈ U) : ‖ζ w‖ ≤ ρ := by
    change ‖(r : ℂ) * Complex.exp (h w)‖ ≤ r * Real.exp 10
    rw [norm_mul, rnorm]
    exact mul_le_mul_of_nonneg_left (expBound w hw) hr
  have Lsq : 0 ≤ L ^ 2 := sq_nonneg L
  have ζ1 (w : ℝ) (hw : w ∈ U) : ‖iteratedDeriv 1 ζ w‖ ≤ ρ * (3 * L) := by
    have e : iteratedDeriv 1 ζ w = (r : ℂ) * (Complex.exp (h w) * iteratedDeriv 1 h w) := by
      rw [show ζ = fun w => (r : ℂ) * (fun v => Complex.exp (h v)) w from rfl,
        iteratedDeriv_const_mul _ (hsm.cexp.contDiffAt hU hw 1), (secondDeriv_exp hU hsm hw).1]
    rw [e, norm_mul, norm_mul, rnorm, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (expBound w hw) hr) (h1 w hw) (norm_nonneg _) hρ
  have ζ2 (w : ℝ) (hw : w ∈ U) : ‖iteratedDeriv 2 ζ w‖ ≤ ρ * (10 * L ^ 2) := by
    have e : iteratedDeriv 2 ζ w = (r : ℂ) * (Complex.exp (h w) * (iteratedDeriv 1 h w ^ 2 + iteratedDeriv 2 h w)) := by
      rw [show ζ = fun w => (r : ℂ) * (fun v => Complex.exp (h v)) w from rfl,
        iteratedDeriv_const_mul _ (hsm.cexp.contDiffAt hU hw 2), (secondDeriv_exp hU hsm hw).2]
    have sum : ‖iteratedDeriv 1 h w ^ 2 + iteratedDeriv 2 h w‖ ≤ 10 * L ^ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_pow]
      have sq := pow_le_pow_left₀ (norm_nonneg _) (h1 w hw) 2
      nlinarith only [sq, h2 w hw]
    rw [e, norm_mul, norm_mul, rnorm, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (expBound w hw) hr) sum (norm_nonneg _) hρ
  let D := Real.sqrt (10 * ρ) * L
  have Dsq : D ^ 2 = 10 * ρ * L ^ 2 := by
    change (Real.sqrt (10 * ρ) * L) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have Dnn : 0 ≤ D := by positivity
  have low : ρ * (3 * L) ≤ D := by
    have root : 3 * ρ ≤ Real.sqrt (10 * ρ) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith only [hρ, ρhalf]
    calc
      _ = 3 * ρ * L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right root (by linarith only [hL])
  have jets (w : ℝ) (hw : w ∈ U) (i : ℕ) (hi : 1 ≤ i) (hi2 : i ≤ 2) : ‖iteratedDeriv i ζ w‖ ≤ D ^ i := by
    interval_cases i
    · rw [pow_one]; exact (ζ1 w hw).trans low
    · rw [Dsq]; exact (ζ2 w hw).trans (by linarith only)
  let g : ℝ → ℂ := fun w => capPhi (ζ w)
  have half (w : ℝ) (hw : w ∈ U) : ‖ζ w‖ ≤ 1 / 2 := (ζ0 w hw).trans ρhalf
  have g0 (w : ℝ) (hw : w ∈ U) : ‖g w‖ ≤ 2 := norm_capPhi_le ((half w hw).trans (by norm_num))
  have g1 (w : ℝ) (hw : w ∈ U) : ‖iteratedDeriv 1 g w‖ ≤ 4 * D := by
    have b := norm_iteratedDeriv_capPhi_comp_le hU ζsm hw (half w hw) 1 (D := D)
      (fun i hi hi1 => jets w hw i hi (hi1.trans (by norm_num)))
    refine b.trans (le_of_eq ?_)
    norm_num [Nat.factorial]
  have g2 (w : ℝ) (hw : w ∈ U) : ‖iteratedDeriv 2 g w‖ ≤ 32 * D ^ 2 := by
    have b := norm_iteratedDeriv_capPhi_comp_le hU ζsm hw (half w hw) 2 (D := D) (fun i hi hi2 => jets w hw i hi hi2)
    refine b.trans (le_of_eq ?_)
    norm_num [Nat.factorial]
  have gsm : VSm g U := by
    intro n
    have φ : ContDiff ℝ n capPhi :=
      ((capPhi_differentiable.contDiff : ContDiff ℂ n capPhi)).restrict_scalars ℝ
    exact φ.comp_contDiffOn (ζsm n)
  let X : ℝ → ℂ := vexp x 0
  have Xsm : VSm X U := vexp_smooth x 0 U
  have Xj (t : ℕ) (w : ℝ) : ‖iteratedDeriv t X w‖ = x := by
    rw [show X = vexp x 0 from rfl, iteratedDeriv_vexp, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
      norm_vexp, Real.exp_zero, mul_one, abs_of_nonneg hx]
  have read : EqOn (fun w => (y : ℂ) * Complex.exp (G w) * (1 - Complex.exp (-(((x : ℂ) * Complex.exp (Complex.I * w)) /
      ((y : ℂ) * Complex.exp (G w)))))) (fun w => X w * g w) U := by
    intro w _
    have yne : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    have quotient : ((x : ℂ) * Complex.exp (Complex.I * w)) / ((y : ℂ) * Complex.exp (G w)) = ζ w := by
      change _ = ((x / y : ℝ) : ℂ) * Complex.exp (Complex.I * w - G w)
      rw [Complex.exp_sub]
      push_cast
      field_simp
    change (y : ℂ) * Complex.exp (G w) * (1 - Complex.exp (-(((x : ℂ) * Complex.exp (Complex.I * w)) /
      ((y : ℂ) * Complex.exp (G w))))) = X w * capPhi (ζ w)
    rw [quotient, one_sub_exp_neg_eq, ← mul_assoc]
    congr 1
    rw [← quotient, mul_div_cancel₀ _ (mul_ne_zero yne (Complex.exp_ne_zero _))]
    simp [X, vexp]
  have total : 36 * x * (1 + D ^ 2) ≤ smallCapConst * x * (1 + x / y * L ^ 2) := by
    rw [Dsq]
    have e1 : (1 : ℝ) ≤ Real.exp 10 := Real.one_le_exp (by norm_num)
    have fac : 1 + 10 * ρ * L ^ 2 ≤ 10 * Real.exp 10 * (1 + r * L ^ 2) := by
      have : 10 * ρ * L ^ 2 = 10 * Real.exp 10 * (r * L ^ 2) := by change 10 * (r * Real.exp 10) * L ^ 2 = _; ring
      rw [this]
      linarith only [e1]
    calc
      _ ≤ 36 * x * (10 * Real.exp 10 * (1 + r * L ^ 2)) := mul_le_mul_of_nonneg_left fac (by positivity)
      _ = _ := by unfold smallCapConst; ring
  refine VJ.congr hU read (VJ.mono (M := 36 * x * (1 + D ^ 2)) ?_ total)
  intro w hw t ht ht2
  have product := norm_iteratedDeriv_mul_le (𝕜 := ℝ) hU Xsm gsm hw t
  refine product.trans ?_
  have mean : 2 * D ≤ 1 + D ^ 2 := by nlinarith only [sq_nonneg (D - 1)]
  have xD : x * (2 * D) ≤ x * (1 + D ^ 2) := mul_le_mul_of_nonneg_left mean hx
  have xDD : 0 ≤ x * D ^ 2 := by positivity
  interval_cases t
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right, Nat.cast_one,
      one_mul, Nat.choose_self, Nat.sub_zero, Nat.sub_self, Xj, iteratedDeriv_zero]
    nlinarith only [mul_le_mul_of_nonneg_left (g0 w hw) hx, mul_le_mul_of_nonneg_left (g1 w hw) hx, xD, xDD, hx]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right, Nat.cast_one,
      one_mul, Nat.choose_self, Nat.sub_zero, Nat.sub_self, Xj, iteratedDeriv_zero, Nat.choose_one_right,
      show 2 - 1 = 1 from rfl, Nat.cast_ofNat]
    nlinarith only [mul_le_mul_of_nonneg_left (g0 w hw) hx, mul_le_mul_of_nonneg_left (g1 w hw) hx,
      mul_le_mul_of_nonneg_left (g2 w hw) hx, xD, xDD, hx]

end Vertical

section Real

variable {x₀ a τ : ℝ} {f : ℝ → ℝ}

/-- The two real jets of an entire cap in terms of the remainder `y (1 - (1 + r) e ^ (- r))`.
Source: `02-flags.tex:426–447`. -/
theorem capFun_two_jets (hx : 0 < x₀) (hτ : 0 < τ) (hf : Smooth f) (u : ℝ) :
    let x := expGap x₀ a u
    let y := τ * Real.exp (f u)
    let r := x / y
    let A := x * Real.exp (-r)
    let g := capFun x₀ a τ f u
    let l := deriv f u
    deriv (capFun x₀ a τ f) u = l * (g - A) + A ∧
      deriv (deriv (capFun x₀ a τ f)) u =
        (deriv (deriv f) u + l ^ 2) * (g - A) - l * (l - 1) * (r * A) + A * (1 - r + r * l) := by
  intro x y r A g l
  let X := expGap x₀ a
  let Y := fun t => τ * Real.exp (f t)
  let ρ := fun t => X t / Y t
  have Yne (t : ℝ) : Y t ≠ 0 := (capValue_pos hτ t).ne'
  have derivative (t : ℝ) : deriv (capFun x₀ a τ f) t =
      deriv f t * (capFun x₀ a τ f t - X t * Real.exp (-ρ t)) + X t * Real.exp (-ρ t) := by
    rw [deriv_capFun hx hτ hf]
    have cancel : Y t * (X t / Y t) = X t := mul_div_cancel₀ _ (Yne t)
    change _ + Y t * Real.exp (-(X t / Y t)) * (X t / Y t) * (1 - deriv f t) = _
    change _ = deriv f t * (_ - X t * Real.exp (-(X t / Y t))) + X t * Real.exp (-(X t / Y t))
    linear_combination (Real.exp (-(X t / Y t)) * (1 - deriv f t)) * cancel
  refine ⟨derivative u, ?_⟩
  have fd (t : ℝ) : HasDerivAt f (deriv f t) t := (((hf 1).differentiable (by norm_num)) t).hasDerivAt
  have fdd : HasDerivAt (deriv f) (deriv (deriv f) u) u := by
    have d := (hf 2).differentiable_iteratedDeriv 1 (by norm_num) u
    rw [iteratedDeriv_one] at d
    exact d.hasDerivAt
  have Xd : HasDerivAt X (X u) u := by
    have h := (((expGap_smooth x₀ a) 1).differentiable (by norm_num) u).hasDerivAt
    rwa [deriv_expGap] at h
  have Yd : HasDerivAt Y (Y u * deriv f u) u := by
    have h := ((fd u).exp).const_mul τ
    simpa only [Y, mul_assoc] using h
  have ρd : HasDerivAt ρ (ρ u * (1 - deriv f u)) u := by
    convert Xd.div Yd (Yne u) using 1
    change X u / Y u * (1 - deriv f u) = _
    field_simp [Yne u]
  have Ad : HasDerivAt (fun t => X t * Real.exp (-ρ t))
      (X u * Real.exp (-ρ u) + X u * (Real.exp (-ρ u) * -(ρ u * (1 - deriv f u)))) u := Xd.mul (ρd.neg.exp)
  have gd : HasDerivAt (capFun x₀ a τ f)
      (deriv f u * (capFun x₀ a τ f u - X u * Real.exp (-ρ u)) + X u * Real.exp (-ρ u)) u := by
    have h := (hasDerivAt_capFun (a := a) hx hτ hf u)
    rw [← h.deriv.symm.trans (derivative u)]
    exact h
  have whole := (fdd.mul (gd.sub Ad)).add Ad
  rw [show deriv (capFun x₀ a τ f) = fun t =>
    deriv f t * (capFun x₀ a τ f t - X t * Real.exp (-ρ t)) + X t * Real.exp (-ρ t) from funext derivative]
  refine whole.deriv.trans ?_
  change _ = (deriv (deriv f) u + deriv f u ^ 2) * (capFun x₀ a τ f u - X u * Real.exp (-ρ u)) -
    deriv f u * (deriv f u - 1) * (ρ u * (X u * Real.exp (-ρ u))) +
      X u * Real.exp (-ρ u) * (1 - ρ u + ρ u * deriv f u)
  simp only [Pi.sub_apply]
  ring

/-- The remainder of the cap against its own exponential gap. -/
theorem capFun_remainder (hx : 0 < x₀) (hτ : 0 < τ) (u : ℝ) :
    let x := expGap x₀ a u
    let y := τ * Real.exp (f u)
    let r := x / y
    capFun x₀ a τ f u - x * Real.exp (-r) = y * (1 - (1 + r) * Real.exp (-r)) ∧
      0 ≤ 1 - (1 + r) * Real.exp (-r) ∧ 1 - (1 + r) * Real.exp (-r) ≤ r ^ 2 / 2 := by
  intro x y r
  have hy : 0 < y := capValue_pos hτ u
  have hr : 0 ≤ r := (div_pos (expGap_pos hx a u) hy).le
  have cancel : y * r = x := mul_div_cancel₀ _ hy.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [capFun_eq]
    change y * (1 - Real.exp (-r)) - x * Real.exp (-r) = _
    linear_combination Real.exp (-r) * cancel
  · have h := Real.add_one_le_exp r
    have e : Real.exp (-r) * Real.exp r = 1 := by rw [← Real.exp_add]; simp
    nlinarith only [h, e, Real.exp_pos (-r)]
  · let φ := fun t : ℝ => t ^ 2 / 2 - 1 + (1 + t) * Real.exp (-t)
    have d (t : ℝ) : HasDerivAt φ (t - t * Real.exp (-t)) t := by
      have h : HasDerivAt φ (2 * t ^ (2 - 1) * 1 / 2 +
          (1 * Real.exp (-t) + (1 + t) * (Real.exp (-t) * -1))) t :=
        ((((hasDerivAt_id' t).pow 2).div_const 2).sub_const 1).add
          (((hasDerivAt_id' t).const_add 1).mul (hasDerivAt_id' t).neg.exp)
      convert h using 1
      ring
    have mono : MonotoneOn φ (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t _ => (d t).continuousAt.continuousWithinAt)
        (fun t _ => (d t).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      rw [interior_Ici] at ht
      have pos : 0 < t := ht
      have e : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [pos])
      rw [(d t).deriv]
      nlinarith only [e, pos]
    have h := mono (show (0 : ℝ) ∈ Ici 0 from le_refl (0 : ℝ)) (show r ∈ Ici 0 from hr) hr
    have zero : φ 0 = 0 := by simp [φ]
    rw [zero] at h
    change 0 ≤ r ^ 2 / 2 - 1 + (1 + r) * Real.exp (-r) at h
    linarith only [h]

end Real

#print axioms smallCap_vertical
#print axioms capFun_two_jets
#print axioms capFun_remainder

end Hilbert16.CleanRoom
