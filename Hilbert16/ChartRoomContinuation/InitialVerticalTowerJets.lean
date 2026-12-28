import Hilbert16.FlagPaths.CxBoundary
import Hilbert16.FlagPaths.CxCapped
import Hilbert16.FlagPaths.CxFree
import Hilbert16.FlagPaths.CxTower
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.TowerCompare
import Hilbert16.FlagPaths.VertCalc
/-! # Vertical jets for the tower at a free-to-dependent boundary -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.FlagPaths

/-- At a free boundary, the squared tower and the slow exponential term
have a common vertical jet cap measured by their combined real logarithm.
Source: `02-flags.tex:323–336,366–387,409–424`. -/
theorem initialVerticalTower_jets_exists {K W : ℝ} (cap : 0 ≤ K) (width : 0 ≤ W)
    (N p length : ℕ) (order : 1 ≤ N) (positiveLength : 0 < length) :
    ∃ (C floor : ℝ) (q : ℕ), 0 ≤ C ∧
      ∀ {ρ f x clock : ℝ} {terminal : ℝ → ℂ},
        (0 : ℝ) ∈ Ioo (-ρ) ρ → floor ≤ f → 0 < x → terminal 0 = (f : ℂ) →
        VSm terminal (Ioo (-ρ) ρ) → VJ N (K * f * plog p f) terminal (Ioo (-ρ) ρ) →
        (∀ w ∈ Ioo (-ρ) ρ, |w| * (Real.exp^[length]) f ≤ W) →
        let L := ((Real.exp^[length]) f) ^ 2 + x * Real.exp clock
        VJ N (C * L * plog q L)
          (fun w => ((Complex.exp^[length]) (terminal w)) ^ 2 + vexp x clock w) (Ioo (-ρ) ρ) := by
  let T (s : ℕ) := clevelConst N s (K, p)
  have nonnegative (s : ℕ) : 0 ≤ (T s).1 := clevelConst_nonneg N s cap
  have limits (s : ℕ) := eventually_cap_threshold W (T s).1 (T s).2
  choose floor bound using limits
  let common := max 1 (∑ s ∈ Finset.range length, |floor s|)
  let C := 2 ^ N * ((T length).1 + Real.exp 1) ^ 2 + 1
  let q := (T length).2 + (T length).2
  refine ⟨C, common, q, by dsimp [C]; positivity, ?_⟩
  intro ρ f x clock terminal zero late inputPositive atZero smooth jets angular
  let t (s : ℕ) := (Real.exp^[s]) f
  let z := t length
  let v (w : ℝ) := (Complex.exp^[length]) (terminal w)
  let L := z ^ 2 + x * Real.exp clock
  have fOne : 1 ≤ f := (le_max_left _ _).trans late
  have tOne (s : ℕ) : 1 ≤ t s := fOne.trans (exp_iter_ge _ _)
  have threshold (s : ℕ) (hs : s < length) :
      W * ((T s).1 * t s * plog (T s).2 (t s)) ≤ Real.exp (t s) := by
    have single : |floor s| ≤ ∑ j ∈ Finset.range length, |floor j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (floor j)) (Finset.mem_range.mpr hs)
    have late' : floor s ≤ t s :=
      (le_abs_self _).trans (single.trans ((le_max_right _ _).trans (late.trans (exp_iter_ge _ _))))
    have controlled := bound s (t s) late'
    have realNonnegative := mul_nonneg (nonnegative s) (zero_le_one.trans (tOne s))
    have product : 0 ≤ W * ((T s).1 * t s * plog (T s).2 (t s)) :=
      mul_nonneg width (mul_nonneg realNonnegative (plog_nonneg (tOne s) _))
    exact (by linarith only [controlled, product] :
      W * ((T s).1 * t s * plog (T s).2 (t s)) ≤ Real.exp (3 / 4 * t s)).trans
      (Real.exp_le_exp.mpr (by linarith only [tOne s]))
  have levels := clevel_bounds order smooth fOne cap jets atZero zero angular threshold
  have vz : VJ N ((T length).1 * z * plog (T length).2 z) v (Ioo (-ρ) ρ) :=
    (levels length le_rfl).1
  have vSmooth := smooth.cexp_iterate length
  have vBound (w : ℝ) (hw : w ∈ Ioo (-ρ) ρ) : ‖v w‖ ≤ Real.exp 1 * z := by
    have before : length - 1 < length := by omega
    have real := (levels (length - 1) before.le).2 before w hw
    change ‖(Complex.exp^[length]) (terminal w)‖ ≤ _
    rw [cexp_iterate_pred positiveLength, Complex.norm_exp, show z = Real.exp (t (length - 1))
      from rexp_iterate_pred positiveLength f, ← Real.exp_add, add_comm 1]
    exact Real.exp_le_exp.mpr real
  have zOne : 1 ≤ z := tOne length
  have slowPositive : 0 < x * Real.exp clock := mul_pos inputPositive (Real.exp_pos _)
  have square : z ^ 2 ≤ L := by dsimp [L]; linarith only [slowPositive]
  have zLe : z ≤ L := by
    have product := mul_nonneg (sub_nonneg.mpr zOne) (zero_le_one.trans zOne)
    nlinarith only [product, square]
  have LOne := zOne.trans zLe
  have zPoly := one_le_plog zOne (T length).2
  let M := (T length).1 * z * plog (T length).2 z
  have nonnegativeM : 0 ≤ M :=
    mul_nonneg (mul_nonneg (nonnegative _) (zero_le_one.trans zOne)) (plog_nonneg zOne _)
  have squares := VJ.mul isOpen_Ioo vz vz vSmooth vSmooth vBound vBound nonnegativeM nonnegativeM
  have slowJets := vexp_jets (S := N) x clock (Ioo (-ρ) ρ)
  rw [abs_of_pos inputPositive] at slowJets
  have sum := squares.add isOpen_Ioo slowJets (vSmooth.mul vSmooth) (vexp_smooth _ _ _)
  have productBound : M + Real.exp 1 * z ≤ ((T length).1 + Real.exp 1) * z * plog (T length).2 z := by
    have pay := le_mul_of_one_le_right (show 0 ≤ Real.exp 1 * z by positivity) zPoly
    dsimp only [M]
    linarith only [pay]
  have squareBound : (M + Real.exp 1 * z) * (M + Real.exp 1 * z) ≤
      ((T length).1 + Real.exp 1) ^ 2 * z ^ 2 * plog q z := by
    have h := mul_self_le_mul_self (show 0 ≤ M + Real.exp 1 * z by positivity) productBound
    dsimp only [q]
    rw [plog_add]
    linarith only [h]
  have towerBound : ((T length).1 + Real.exp 1) ^ 2 * z ^ 2 * plog q z ≤
      ((T length).1 + Real.exp 1) ^ 2 * L * plog q L :=
    mul_le_mul (mul_le_mul_of_nonneg_left square (sq_nonneg _))
      (plog_mono zOne zLe q) (plog_nonneg zOne q) (by positivity)
  have slowBound : x * Real.exp clock ≤ L * plog q L := by
    have h : x * Real.exp clock ≤ L := by dsimp [L]; linarith only [sq_nonneg z]
    exact h.trans (le_mul_of_one_le_right (zero_le_one.trans LOne) (one_le_plog LOne q))
  have final := sum.mono (add_le_add (mul_le_mul_of_nonneg_left
    (squareBound.trans towerBound) (show (0 : ℝ) ≤ 2 ^ N by positivity)) slowBound)
  convert final using 1
  · dsimp only [C]
    ring
  · funext w
    dsimp [v]
    rw [pow_two]

#print axioms initialVerticalTower_jets_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
