import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.ChartRoomContinuation.InitialChartVerticalSegments
import Hilbert16.ChartRoomContinuation.InitialFreeBoundaryTowerData
import Hilbert16.ChartRoomContinuation.InitialVerticalTowerPolynomial
import Hilbert16.FlagPaths.CxFree
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.VertCalc
/-! # Finite vertical jets of the actual free boundary logarithm -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths

/-- At every requested order, the free logarithm at a dependent boundary
has polynomial vertical jet bounds from those of the terminal free
logarithm in its leading chain. The constants are uniform over possible
finite leading chains. Source: `02-flags.tex:323–336,366–407,449–465`. -/
theorem initialFreeBoundary_vertical_polynomial_exists {m k : ℕ} (F : FlagSignature m k)
    {K : ℝ} (cap : 0 ≤ K) (N p : ℕ) (order : 1 ≤ N) :
    ∃ (C floor : ℝ) (power : ℕ), 0 ≤ C ∧
      ∀ (P : FreePath F), FollowsFreeRules P → ∀ u, P.start < u →
      ∀ (D : BandDetermination P) (l : Fin k) (j : Fin m),
        j.val = (F.freeNode l).val + 1 → j ∉ Set.range F.freeNode →
        let i := F.freeNode l
        let U := initialVerticalSegment P i u
        (∀ w ∈ U, (u : ℂ) + Complex.I * w ∈ D.domain ∩ P.domain) →
        1 ≤ P.referenceLog i u →
        (∀ s, i < s → floor ≤ P.referenceLog s u) →
        P.referenceLog i u / 2 ≤ P.rate i u →
        (∀ s, i < s → initialVerticalLog D s u 0 = (P.referenceLog s u : ℂ)) →
        (∀ s, i < s → VSm (initialVerticalLog D s u) U) →
        (∀ s : Fin k, i < F.freeNode s →
          VJ N (K * (P.referenceLog (F.freeNode s) u) ^ p) (initialVerticalLog D (F.freeNode s) u) U) →
        VJ N (C * (P.referenceLog i u) ^ power) (initialVerticalLog D i u) U := by
  choose constant threshold exponent nonnegative tower using fun a : Fin m =>
    initialVerticalTower_polynomial_exists (K := 2 * K) (mul_nonneg (by norm_num) cap)
      (by norm_num : (0 : ℝ) ≤ 4) N p (a.val + 1) order (Nat.succ_pos a.val)
  obtain ⟨floor, late⟩ := eventually_atTop.mp
    (eventually_all.mpr fun a : Fin m => eventually_ge_atTop (threshold a))
  let C := ∑ a : Fin m, constant a
  let power := (∑ a : Fin m, exponent a) + 1
  have CNonnegative : 0 ≤ C := Finset.sum_nonneg fun a _ => nonnegative a
  refine ⟨C * 2 ^ power, max 2 floor, power, by positivity, ?_⟩
  intro P rules u past D l j adjacent dependent i U inDomain nodeOne floors rate atZero smooth jets
  obtain ⟨a, terminal, x, after, xPositive, reference, angular, zero, same⟩ :=
    initialFreeBoundary_tower_data P rules D l j adjacent dependent u past rate
      (fun s hs => (le_max_left _ _).trans (floors s hs)) inDomain
  let f := P.referenceLog (F.freeNode terminal) u
  let v := initialVerticalLog D (F.freeNode terminal) u
  have fLarge : max 2 floor ≤ f := floors _ after
  have fOne : 1 ≤ f := (by norm_num : (1 : ℝ) ≤ 2).trans ((le_max_left _ _).trans fLarge)
  have twice : f ≤ 2 * f := by linarith only [fOne]
  have vJets : VJ N ((2 * K) * (2 * f) ^ p) (fun w => 2 * v w) U := by
    refine ((jets _ after).const_mul isOpen_Ioo (smooth _ after) 2).mono ?_
    change ‖(2 : ℂ)‖ * (K * f ^ p) ≤ _
    rw [show ‖(2 : ℂ)‖ = 2 by norm_num, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans fOne) twice _) (by positivity)
  have vZero : (fun w => (2 : ℂ) * v w) 0 = ((2 * f : ℝ) : ℂ) := by
    change 2 * initialVerticalLog D (F.freeNode terminal) u 0 = _
    rw [atZero _ after]
    push_cast
    rfl
  let T := (Real.exp^[a.val + 1]) (2 * f)
  have small : VJ N (constant a * (T ^ 2 + x * Real.exp (u - P.anchor)) *
      plog (exponent a) (T ^ 2 + x * Real.exp (u - P.anchor)))
      (fun w => ((Complex.exp^[a.val + 1]) (2 * v w)) ^ 2 + vexp x (u - P.anchor) w) U :=
    tower a (clock := u - P.anchor) zero
      (show threshold a ≤ 2 * f from (late _ ((le_max_right _ _).trans fLarge) a).trans twice)
      xPositive vZero ((smooth _ after).const_mul 2) vJets angular
  have bound := VJ.congr isOpen_Ioo same small
  rw [← reference] at bound
  let R := P.referenceLog i u
  have ROne : 1 ≤ R := nodeOne
  have constLe : constant a ≤ C := Finset.single_le_sum (fun b _ => nonnegative b) (Finset.mem_univ _)
  have polyLe : exponent a + 1 ≤ power := Nat.add_le_add_right
    (Finset.single_le_sum (fun b _ => Nat.zero_le _) (Finset.mem_univ a)) 1
  refine bound.mono ?_
  calc
    _ = constant a * (R * plog (exponent a) R) := by change _ * R * _ = _; ring
    _ ≤ C * (1 + R) ^ (exponent a + 1) :=
      mul_le_mul constLe (mul_plog_le ROne _)
        (mul_nonneg (zero_le_one.trans ROne) (plog_nonneg ROne _)) CNonnegative
    _ ≤ C * (2 * R) ^ power := mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ (by linarith only [ROne]) polyLe).trans
        (pow_le_pow_left₀ (by linarith only [ROne]) (by linarith only [ROne]) _)) CNonnegative
    _ = _ := by rw [mul_pow, mul_assoc]

#print axioms initialFreeBoundary_vertical_polynomial_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
