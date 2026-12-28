import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.Band
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart2
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Side
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # A strict barrier allowance at the second phase level -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

/-- At the second phase level the barrier is negative by more than the
small absolute error allowed in the definition of the side.
Source `02-flags.tex:602–630,659–697` and `04-calculus.tex:795–812`. -/
theorem initialSetup_barrier_level_two_lt_neg_one_hundredth
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (T : Setup H)
    (sign : Bool) (j : Fin m) {u : ℝ} (late : T.S0 < u) :
    ((D sign j).barrier j T.w T.K (atHeight sign u (T.lroot sign j 2 u))).re < -(1 / 100 : ℝ) := by
  let f := P.referenceLog j u
  let A := f ^ (T.K + 1)
  let s := T.lroot sign j 2 u
  let z := atHeight sign u s
  let phase := th (D sign j) sign j u s
  have regime := T.reg late
  have fLarge : 100 ≤ f := regime.f_ge j
  have fPositive : 0 < f := by linarith only [fLarge]
  have APositive : 0 < A := T.fpow_pos late j
  have height := T.abs_lroot_le sign j 2 late
  obtain ⟨sPositive, _, phaseEquation⟩ := T.lroot_spec sign j 2 late
  have phaseUpper : phase ≤ Real.pi / 2 := by
    change th (D sign j) sign j u (T.lroot sign j 2 u) ≤ Real.pi / 2
    rw [phaseEquation]
    exact (T.arccos_level_le_pi_div_two late j 2).le
  have phaseNonnegative : 0 ≤ phase :=
    (later_phase regime T.hw sign le_rfl height sPositive.le).1
  have phaseAbs : |phase| ≤ Real.pi / 2 := by rwa [abs_of_nonneg phaseNonnegative]
  have cosEq : Real.cos phase = 1 / (32 * A) := by
    change Real.cos (th (D sign j) sign j u (T.lroot sign j 2 u)) = _
    rw [phaseEquation, Real.cos_arccos ((by norm_num : (-1 : ℝ) ≤ 0).trans (T.level_pos late j 2).le)
      ((T.level_le late j 2).trans (by norm_num))]
    rfl
  have expUpper : Real.exp (rl (D sign j) sign j u s) ≤ Real.exp f * (51 / 50) := by
    calc
      _ ≤ Real.exp (f + H.error.value u) := Real.exp_le_exp.mpr (rl_bounds regime T.hw sign le_rfl height).2
      _ = Real.exp f * Real.exp (H.error.value u) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_err_le regime) (Real.exp_pos _).le
  have own : ((D sign j).scale j z).re ≤ (51 / 1600 : ℝ) * (Real.exp f / A) := by
    change ((D sign j).scale j (atHeight sign u s)).re ≤ _
    rw [scale_re_eq, cosEq]
    exact (mul_le_mul_of_nonneg_right expUpper (by positivity)).trans_eq (by ring)
  have marginLower : (1 / 5 : ℝ) * (Real.exp f / A) ≤ (margin (D sign j) j T.K z).re := by
    convert margin_re_ge regime T.hw sign j T.hK2 T.hK4 height phaseAbs using 1
    dsimp only [f, A]
    ring
  have later : 0 ≤ T.w * ∑ i ∈ Finset.univ.filter (j < ·), ((D sign j).scale i z).re := by
    apply mul_nonneg (by linarith [T.hwt])
    exact Finset.sum_nonneg fun i hi =>
      later_re_nonneg regime T.hw sign (Finset.mem_filter.mp hi).2.le height sPositive.le phaseUpper
  have powerBound : A ≤ f ^ 5 := by
    have h : f ^ (T.K + 1) ≤ f ^ (5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [fLarge]) (by linarith [T.hK4])
    simpa only [A, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using h
  have expBudget : f ^ 5 ≤ Real.exp f := by
    have h := Real.pow_div_factorial_le_exp f fPositive.le 7
    have exponential : f ^ 7 / 5040 ≤ Real.exp f := by
      norm_num [Nat.factorial] at h ⊢
      exact h
    refine le_trans ?_ exponential
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 5040)).mpr
    have square : (5040 : ℝ) ≤ f ^ 2 := by
      nlinarith only [fLarge, sq_nonneg (f - 100)]
    have product := mul_le_mul_of_nonneg_left square (pow_nonneg fPositive.le 5)
    simpa only [← pow_add] using product
  have ratio : 1 ≤ Real.exp f / A := by
    rw [le_div_iff₀ APositive, one_mul]
    exact powerBound.trans expBudget
  change ((D sign j).barrier j T.w T.K z).re < _
  rw [barrier_re]
  unfold margin at marginLower
  linarith only [own, marginLower, later, ratio]

#print axioms initialSetup_barrier_level_two_lt_neg_one_hundredth

end Hilbert16.FramePolynomial.ChartRoomAssembly
