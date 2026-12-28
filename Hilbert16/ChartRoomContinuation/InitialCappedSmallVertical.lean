import Hilbert16.FlagPaths.CxFree
import Hilbert16.FlagPaths.EntireCapDefs
import Hilbert16.FlagPaths.Pending.CapPhiBound
import Hilbert16.FlagPaths.Pending.CapPhiComp
import Hilbert16.FlagPaths.Pending.CapPhiDifferentiable
import Hilbert16.FlagPaths.Pending.CapPhiIdentity
import Hilbert16.FlagPaths.VertCalc
/-! # Vertical cap jets in the small-ratio regime -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.FlagPaths

/-- Two jets of the small complex cap are controlled by the input size and
two jets of its input-to-cap ratio. This uses the entire quotient at zero.
Source: `02-flags.tex:426–447,521–533`. -/
theorem initialSmallCap_vertical_jets {U : Set ℝ} (openU : IsOpen U)
    {X Y : ℝ → ℂ} {x M : ℝ} (xNonnegative : 0 ≤ x) (MNonnegative : 0 ≤ M)
    (smoothX : VSm X U) (smoothRatio : VSm (fun v => X v / Y v) U)
    (inputBound : ∀ w ∈ U, ‖X w‖ ≤ x) (inputJets : VJ 2 x X U)
    (nonzero : ∀ w ∈ U, Y w ≠ 0)
    (smallRatio : ∀ w ∈ U, ‖X w / Y w‖ ≤ 1 / 2)
    (ratioJets : VJ 2 M (fun v => X v / Y v) U) :
    VJ 2 (8 * x * (32 * (1 + M) ^ 2 + 2))
      (fun v => Y v * (1 - Complex.exp (-(X v / Y v)))) U := by
  let ζ (v : ℝ) := X v / Y v
  let h (v : ℝ) := capPhi (ζ v)
  let C := 32 * (1 + M) ^ 2
  have CNonnegative : 0 ≤ C := by dsimp [C]; positivity
  have hSmooth : VSm h U := fun n =>
    ((capPhi_differentiable.contDiff (n := n)).restrict_scalars ℝ).comp_contDiffOn (smoothRatio n)
  have hSize (w : ℝ) (hw : w ∈ U) : ‖h w‖ ≤ 2 :=
    norm_capPhi_le ((smallRatio w hw).trans (by norm_num))
  have hJets : VJ 2 C h U := by
    intro w hw r positive order
    have one : 1 ≤ 1 + M := by linarith only [MNonnegative]
    have growth (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ r) : ‖iteratedDeriv i ζ w‖ ≤ (1 + M) ^ i := by
      have base : M ≤ 1 + M := by linarith
      exact (ratioJets w hw i hi (hi'.trans order)).trans
        (base.trans (by simpa only [pow_one] using pow_le_pow_right₀ one hi))
    have chain := norm_iteratedDeriv_capPhi_comp_le openU smoothRatio hw (smallRatio w hw) r growth
    have coeff : (r.factorial : ℝ) * ((r.factorial : ℝ) * 2 * 2 ^ r) ≤ 32 := by
      have which : r = 1 ∨ r = 2 := by omega
      rcases which with rfl | rfl <;> norm_num
    exact chain.trans (mul_le_mul coeff (pow_le_pow_right₀ one order) (by positivity) (by norm_num))
  have product := VJ.mul openU inputJets hJets smoothX hSmooth
    inputBound hSize xNonnegative CNonnegative
  have same : EqOn (fun v => Y v * (1 - Complex.exp (-(X v / Y v)))) (fun v => X v * h v) U := by
    intro w hw
    change Y w * (1 - Complex.exp (-(X w / Y w))) = X w * h w
    rw [one_sub_exp_neg_eq]
    dsimp only [h, ζ]
    have eq : Y w * (X w / Y w) = X w := by field_simp [nonzero w hw]
    rw [← mul_assoc, eq]
  have budget := product.congr openU same
  convert budget using 1
  dsimp only [C]
  norm_num
  ring

#print axioms initialSmallCap_vertical_jets


/-- The first two vertical derivatives of the input-to-cap ratio carry its
small amplitude. The linear input has vertical rate `I`, and the controlling
logarithm has first and second rates bounded by multiples of the corresponding
powers of its real rate. Source: `02-flags.tex:426–447,521–533`. -/
theorem initialSmallCap_vertical_ratio_jets {U : Set ℝ} (openU : IsOpen U)
    {X G : ℝ → ℂ} {c : ℂ} (nonzero : c ≠ 0) {ratio rate : ℝ}
    (ratioNonnegative : 0 ≤ ratio) (rateOne : 1 ≤ rate)
    (smoothG : VSm G U) (xDerivative : ∀ w ∈ U, HasDerivAt X (Complex.I * X w) w)
    (ratioSize : ∀ w ∈ U, ‖X w / (c * Complex.exp (G w))‖ ≤ 2 * ratio)
    (logSpeed : ∀ w ∈ U, ‖deriv G w‖ ≤ 2 * rate)
    (logSecond : ∀ w ∈ U, ‖deriv (deriv G) w‖ ≤ rate ^ 2) :
    VJ 2 (20 * ratio * rate ^ 2) (fun w => X w / (c * Complex.exp (G w))) U := by
  let ζ (w : ℝ) := X w / (c * Complex.exp (G w))
  let a (w : ℝ) := Complex.I - deriv G w
  have oneBound (w : ℝ) (hw : w ∈ U) : ‖a w‖ ≤ 3 * rate := by
    have triangle := norm_sub_le Complex.I (deriv G w)
    rw [Complex.norm_I] at triangle
    exact triangle.trans (by linarith only [logSpeed w hw, rateOne])
  have derivative (w : ℝ) (hw : w ∈ U) : HasDerivAt ζ (ζ w * a w) w := by
    have gD := ((smoothG.contDiffAt openU hw 1).differentiableAt (by norm_num)).hasDerivAt
    have yNonzero := mul_ne_zero nonzero (Complex.exp_ne_zero (G w))
    convert (xDerivative w hw).div (gD.cexp.const_mul c) yNonzero using 1
    dsimp only [ζ, a]
    field_simp [yNonzero, nonzero, Complex.exp_ne_zero]
  intro w hw r hr hr₂
  have common : ‖ζ w‖ ≤ 2 * ratio := ratioSize w hw
  have rateNonnegative := zero_le_one.trans rateOne
  have cases : r = 1 ∨ r = 2 := by omega
  rcases cases with rfl | rfl
  · rw [iteratedDeriv_one, (derivative w hw).deriv, norm_mul]
    have h := mul_le_mul common (oneBound w hw) (norm_nonneg _) (by positivity)
    have square : rate ≤ rate ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr rateOne) rateNonnegative]
    have h' := mul_le_mul_of_nonneg_left square ratioNonnegative
    linarith only [h, h', mul_nonneg ratioNonnegative rateNonnegative]
  · have gRateD : DifferentiableAt ℝ (deriv G) w :=
      ((smoothG.contDiffAt openU hw 2).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have aDerivative : HasDerivAt a (-(deriv (deriv G) w)) w :=
      gRateD.hasDerivAt.const_sub Complex.I
    have near : deriv ζ =ᶠ[nhds w] (fun v => ζ v * a v) :=
      Filter.eventuallyEq_of_mem (openU.mem_nhds hw) (fun v hv => (derivative v hv).deriv)
    have second : deriv (deriv ζ) w = ζ w * (a w ^ 2 - deriv (deriv G) w) := by
      refine near.deriv_eq.trans (((derivative w hw).mul aDerivative).deriv.trans ?_)
      ring
    have part : ‖a w ^ 2 - deriv (deriv G) w‖ ≤ 10 * rate ^ 2 := by
      have square := pow_le_pow_left₀ (norm_nonneg _) (oneBound w hw) 2
      have triangle := norm_sub_le (a w ^ 2) (deriv (deriv G) w)
      rw [norm_pow] at triangle
      linarith only [square, triangle, logSecond w hw]
    rw [iteratedDeriv_succ, iteratedDeriv_one, second, norm_mul]
    calc
      _ ≤ (2 * ratio) * (10 * rate ^ 2) := mul_le_mul common part (norm_nonneg _) (by positivity)
      _ = 20 * ratio * rate ^ 2 := by ring

#print axioms initialSmallCap_vertical_ratio_jets

end Hilbert16.FramePolynomial.ChartRoomAssembly
