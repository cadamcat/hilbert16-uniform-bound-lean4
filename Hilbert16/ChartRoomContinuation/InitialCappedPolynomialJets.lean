import Hilbert16.ChartRoomContinuation.InitialCappedLargeVertical
import Hilbert16.ChartRoomContinuation.InitialCappedVerticalSector
import Hilbert16.FlagPaths.CxFree
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealCap
import Hilbert16.FlagPaths.VertCalc
/-! # Finite vertical jets of a cap in the left logarithm's scale -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.FlagPaths

/-- At every finite order, polynomial bounds for the child's vertical jets
give polynomial bounds for the cap jets in the left logarithm. The sector
condition uses the real gap's first jet and the child's angular approximation.
Source: `02-flags.tex:305–322,366–407,426–447,470–492`. -/
theorem initialCap_vertical_polynomial_exists {J K W : ℝ} (realCap : 0 ≤ J) (verticalCap : 0 ≤ K)
    (N p q : ℕ) :
    ∃ (C floor : ℝ) (power : ℕ), 0 ≤ C ∧
      ∀ {U : Set ℝ}, IsOpen U → ∀ {x₀ a τ : ℝ} {f : ℝ → ℝ} {G : ℝ → ℂ}
        {u left Λ : ℝ}, 0 < x₀ → 0 < τ → Smooth f →
        let gap := capFun x₀ a τ f u
        let childRate := deriv f u
        1 ≤ gap → gap ≤ left → floor ≤ left → 1 ≤ f u → f u ≤ left →
        0 ≤ childRate → left / 2 ≤ Λ → JetsAt 2 J p (capFun x₀ a τ f) u →
        VSm G U → VJ N (K * (f u) ^ q) G U →
        (∀ w ∈ U, |w| * Λ ≤ W ∧ |w| ≤ 1 / 4 ∧
          |(G w).re - f u| ≤ 1 / 4 ∧ |(G w).im - w * childRate| ≤ 1 / 4) →
        let X := vexp x₀ (u - a)
        let Y := fun w => (τ : ℂ) * Complex.exp (G w)
        VJ N (C * left ^ power) (fun w => Y w * (1 - Complex.exp (-(X w / Y w)))) U := by
  obtain ⟨floor, sector⟩ := initialCap_vertical_sector_exists (W := W) realCap p
  obtain ⟨C, power, nonnegative, core⟩ := initialCap_vertical_jets_of_majorant_exists verticalCap N q
  refine ⟨C, floor, power + 1, nonnegative, ?_⟩
  intro U openU x₀ a τ f G u left Λ hx hτ smooth gap childRate gapOne gapBelow late childOne childBelow
    rate leftRate realJets gSmooth gJets close X Y
  have slice := sector hx hτ smooth gapOne gapBelow late rate leftRate realJets close
  have cNonzero : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have xJets (w : ℝ) (_ : w ∈ U) (r : ℕ) (_ : r ≤ N) : ‖iteratedDeriv r X w‖ ≤ ‖X w‖ := by
    change ‖iteratedDeriv r (vexp x₀ (u - a)) w‖ ≤ ‖vexp x₀ (u - a) w‖
    rw [iteratedDeriv_vexp, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
  have larger : K * (f u) ^ q ≤ K * left ^ q :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans childOne) childBelow _) verticalCap
  have leftOne := gapOne.trans gapBelow
  have jets := core openU cNonzero (vexp_smooth x₀ (u - a) U) gSmooth leftOne xJets (gJets.mono larger)
    (fun w hw => (slice w hw).1) (fun w hw => (slice w hw).2)
  refine jets.mono ?_
  calc
    _ ≤ C * left * left ^ power :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left gapBelow nonnegative) (by positivity)
    _ = _ := by rw [pow_succ]; ring

#print axioms initialCap_vertical_polynomial_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
