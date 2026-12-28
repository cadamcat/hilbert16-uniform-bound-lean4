import Hilbert16.ChartRoomContinuation.InitialVerticalExponentialLevel
import Hilbert16.ChartRoomContinuation.InitialVerticalTowerJets
import Hilbert16.FlagPaths.CxFree
import Hilbert16.FlagPaths.CxTower
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.VertCalc
/-! # Vertical boundary tower jets from polynomial terminal bounds -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.FlagPaths

/-- A square and an uncapped exponential term have a common jet bound
measured in their combined real reference.
Source: `02-flags.tex:323–336,366–387,449–465`. -/
theorem initialVerticalSquarePlusExp_jets {N p : ℕ} {K f x clock ρ : ℝ} {g : ℝ → ℂ}
    (cap : 0 ≤ K) (one : 1 ≤ f) (positive : 0 < x)
    (smooth : VSm g (Ioo (-ρ) ρ))
    (jets : VJ N (K * f * plog p f) g (Ioo (-ρ) ρ))
    (size : ∀ w ∈ Ioo (-ρ) ρ, ‖g w‖ ≤ Real.exp 1 * f) :
    let reference := f ^ 2 + x * Real.exp clock
    VJ N ((2 ^ N * (K + Real.exp 1) ^ 2 + 1) * reference * plog (p + p) reference)
      (fun w => g w ^ 2 + vexp x clock w) (Ioo (-ρ) ρ) := by
  let R := f ^ 2 + x * Real.exp clock
  let M := K * f * plog p f
  have fNonnegative := zero_le_one.trans one
  have MNonnegative : 0 ≤ M := mul_nonneg (mul_nonneg cap fNonnegative) (plog_nonneg one p)
  have xPositive := mul_pos positive (Real.exp_pos clock)
  have square : f ^ 2 ≤ R := by dsimp [R]; linarith only [xPositive]
  have larger : f ≤ R := by
    nlinarith only [square, mul_nonneg fNonnegative (sub_nonneg.mpr one)]
  have ROne := one.trans larger
  have gSquared := VJ.mul isOpen_Ioo jets jets smooth smooth size size MNonnegative MNonnegative
  have exponential := vexp_jets (S := N) x clock (Ioo (-ρ) ρ)
  rw [abs_of_pos positive] at exponential
  have sum := gSquared.add isOpen_Ioo exponential (smooth.mul smooth) (vexp_smooth _ _ _)
  have linear : M + Real.exp 1 * f ≤ (K + Real.exp 1) * f * plog p f := by
    have pay := le_mul_of_one_le_right (show 0 ≤ Real.exp 1 * f by positivity) (one_le_plog one p)
    dsimp only [M]
    linarith only [pay]
  have own : (M + Real.exp 1 * f) * (M + Real.exp 1 * f) ≤ (K + Real.exp 1) ^ 2 * R * plog (p + p) R := by
    have sq := mul_self_le_mul_self (show 0 ≤ M + Real.exp 1 * f by positivity) linear
    calc
      _ ≤ (K + Real.exp 1) ^ 2 * f ^ 2 * plog (p + p) f := by
        rw [plog_add]
        linarith only [sq]
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left square (sq_nonneg _))
        (plog_mono one larger _) (plog_nonneg one _) (by positivity)
  have slow : x * Real.exp clock ≤ R * plog (p + p) R := by
    have less : x * Real.exp clock ≤ R := by dsimp [R]; linarith only [sq_nonneg f]
    exact less.trans (le_mul_of_one_le_right (zero_le_one.trans ROne) (one_le_plog ROne _))
  have final := sum.mono (add_le_add (mul_le_mul_of_nonneg_left own
    (show (0 : ℝ) ≤ 2 ^ N by positivity)) slow)
  convert final using 1
  · ring
  · funext w
    rw [pow_two]

/-- Every positive-length boundary tower has polylogarithmic jets relative
to its real reference even if the terminal jets are bounded by a polynomial.
The first exponential converts the polynomial factor to a polylogarithm.
Source: `02-flags.tex:323–336,366–407,449–465`. -/
theorem initialVerticalTower_polynomial_exists {K W : ℝ} (cap : 0 ≤ K) (width : 0 ≤ W)
    (N p length : ℕ) (order : 1 ≤ N) (positiveLength : 0 < length) :
    ∃ (C floor : ℝ) (q : ℕ), 0 ≤ C ∧
      ∀ {ρ f x clock : ℝ} {terminal : ℝ → ℂ},
        (0 : ℝ) ∈ Ioo (-ρ) ρ → floor ≤ f → 0 < x → terminal 0 = (f : ℂ) →
        VSm terminal (Ioo (-ρ) ρ) → VJ N (K * f ^ p) terminal (Ioo (-ρ) ρ) →
        (∀ w ∈ Ioo (-ρ) ρ, |w| * (Real.exp^[length]) f ≤ W) →
        let L := ((Real.exp^[length]) f) ^ 2 + x * Real.exp clock
        VJ N (C * L * plog q L)
          (fun w => ((Complex.exp^[length]) (terminal w)) ^ 2 + vexp x clock w) (Ioo (-ρ) ρ) := by
  obtain ⟨firstCap, firstFloor, nonnegative, exponential⟩ :=
    initialVerticalExponentialLevel_exists cap width N p order
  obtain ⟨n, lengthEq⟩ := Nat.exists_eq_succ_of_ne_zero positiveLength.ne'
  subst length
  cases n with
  | zero =>
    let C := 2 ^ N * (firstCap + Real.exp 1) ^ 2 + 1
    let floor := max 1 firstFloor
    refine ⟨C, floor, p * N + p * N, by dsimp [C]; positivity, ?_⟩
    intro ρ f x clock terminal zero late inputPositive atZero smooth jets angular
    simp only [Function.iterate_one] at angular ⊢
    obtain ⟨firstJets, firstSize⟩ := exponential zero ((le_max_right _ _).trans late) atZero smooth jets angular
    have fOne : 1 ≤ f := (le_max_left _ _).trans late
    have fLe : f ≤ Real.exp f := by linarith only [Real.add_one_le_exp f]
    have eOne : 1 ≤ Real.exp f := fOne.trans fLe
    exact initialVerticalSquarePlusExp_jets nonnegative eOne inputPositive smooth.cexp firstJets firstSize
  | succ n =>
    obtain ⟨C, towerFloor, q, towerNonnegative, tower⟩ :=
      initialVerticalTower_jets_exists nonnegative width N (p * N) (n + 1) order (Nat.succ_pos n)
    refine ⟨C, max firstFloor towerFloor, q, towerNonnegative, ?_⟩
    intro ρ f x clock terminal zero late inputPositive atZero smooth jets angular
    have firstEarly : firstFloor ≤ f := (le_max_left _ _).trans late
    have firstAngular (w : ℝ) (hw : w ∈ Ioo (-ρ) ρ) : |w| * Real.exp f ≤ W := by
      have small := exp_iterate_mono f (show 1 ≤ n + 1 + 1 by omega)
      rw [Function.iterate_one] at small
      exact (mul_le_mul_of_nonneg_left small (abs_nonneg _)).trans (angular w hw)
    obtain ⟨firstJets, _⟩ := exponential zero firstEarly atZero smooth jets firstAngular
    have firstZero : (fun w => Complex.exp (terminal w)) 0 = (Real.exp f : ℂ) := by
      change Complex.exp (terminal 0) = (Real.exp f : ℂ)
      rw [atZero, Complex.ofReal_exp]
    have laterAngular (w : ℝ) (hw : w ∈ Ioo (-ρ) ρ) :
        |w| * (Real.exp^[n + 1]) (Real.exp f) ≤ W := by
      rw [← Function.iterate_succ_apply]
      exact angular w hw
    have fLe : f ≤ Real.exp f := by linarith only [Real.add_one_le_exp f]
    have result := tower (clock := clock) zero ((le_max_right _ _).trans (late.trans fLe))
      inputPositive firstZero smooth.cexp firstJets laterAngular
    simpa only [← Function.iterate_succ_apply] using result

#print axioms initialVerticalSquarePlusExp_jets
#print axioms initialVerticalTower_polynomial_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
