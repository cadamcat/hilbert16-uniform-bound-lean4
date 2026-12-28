import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ChartRoomContinuation.InitialBoundaryChainBounds
import Hilbert16.ChartRoomContinuation.InitialBoundaryLevelBounds
import Hilbert16.ChartRoomContinuation.InitialExceptionalLogGap
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.RealTower
import Hilbert16.FlagPaths.Rules
/-! # The free-to-dependent boundary gap -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Filter Hilbert16.Blueprint Hilbert16.FlagPaths
open scoped Topology

/-- At a free-to-dependent boundary, the real logarithm is the square of
its terminal exponential tower plus the uncapped exponential term.
Source: `02-flags.tex:323–336`. -/
theorem initialBoundary_referenceLog_formula
    {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {q : ℕ} {P : FreePath F}
    {l terminal : Fin k} {n : ℕ} {chain : Fin ((n + 1) + 1) → Fin m}
    (rule : BoundaryRule A q P l (n + 1) chain terminal) {v : ℝ} (hv : P.start < v) :
    let x := Real.log (A.scale q (F.freeNode l)) -
      ((Real.exp^[n]) (A.scale q (F.freeNode terminal) ^ 2)) ^ 2
    P.referenceLog (F.freeNode l) v =
      ((Real.exp^[n + 1]) (2 * P.referenceLog (F.freeNode terminal) v)) ^ 2 +
        x * Real.exp (v - P.anchor) := by
  let f := P.referenceLog (F.freeNode terminal)
  let T := levelFun (n + 1) (fun v => 2 * f v)
  let x := Real.log (A.scale q (F.freeNode l)) -
    ((Real.exp^[n]) (A.scale q (F.freeNode terminal) ^ 2)) ^ 2
  have real (t : Fin k) : P.freeLog (v : ℂ) t = (P.referenceLog (F.freeNode t) v : ℂ) :=
    Complex.ext (P.free_agreement t v hv).symm (by simpa using P.freeLog_real v hv t)
  have h := rule.formula (v : ℂ) (P.ray v hv)
  change P.freeLog (v : ℂ) l = ((Complex.exp^[n + 1 - 1])
    (Complex.exp (P.freeLog (v : ℂ) terminal) ^ 2)) ^ 2 +
      (x : ℂ) * Complex.exp ((v : ℂ) - (P.anchor : ℂ)) at h
  have expSquare (w : ℝ) : Real.exp w ^ 2 = Real.exp (2 * w) := by
    rw [pow_two, ← Real.exp_add, two_mul]
  have towerEq : (Real.exp^[n]) (Real.exp (2 * f v)) = T v := by
    exact (Function.iterate_succ_apply Real.exp n (2 * f v)).symm
  rw [Nat.add_sub_cancel, real l, real terminal, ← Complex.ofReal_exp, ← Complex.ofReal_pow,
    expSquare, complex_exp_iterate_ofReal] at h
  change (P.referenceLog (F.freeNode l) v : ℂ) =
    ((↑((Real.exp^[n]) (Real.exp (2 * f v))) : ℂ) ^ 2) +
      (x : ℂ) * Complex.exp ((v : ℂ) - (P.anchor : ℂ)) at h
  rw [towerEq, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_add] at h
  exact Complex.ofReal_injective h

/-- At a free-to-dependent boundary, uniform exponential link bounds and
the terminal jet estimate give both the relative gap speed and a sharp
logarithmic gap estimate for the actual boundary rule.
Source `02-flags.tex:323–336,409–424,793–829`. -/
theorem initialPath_boundary_gap_exists
    {m k : ℕ} {F : FlagSignature m k} {a b C : ℝ}
    (aPositive : 0 < a) (bNonnegative : 0 ≤ b) (cap : 0 ≤ C) (p n : ℕ) :
    ∃ floor : ℝ, ∀ {A : FlagSequence F} {q : ℕ} {P : FreePath F} {l terminal : Fin k}
      {chain : Fin ((n + 1) + 1) → Fin m}, BoundaryRule A q P l (n + 1) chain terminal →
      ∀ {j : Fin m}, j.val = (F.freeNode l).val + 1 → ∀ {u : ℝ}, P.start < u →
      floor ≤ P.referenceLog (F.freeNode terminal) u → 1 ≤ P.referenceLog (F.freeNode terminal) u →
      1 ≤ P.referenceLog j u → 1 ≤ P.rate j u → P.referenceLog j u / 2 ≤ P.rate j u →
      u - P.anchor ≤ P.referenceLog j u →
      |P.rate (F.freeNode terminal) u| ≤
        C * P.referenceLog (F.freeNode terminal) u * plog p (P.referenceLog (F.freeNode terminal) u) →
      (∀ r : Fin (n + 1), a * Real.exp (P.referenceLog (chain r.succ) u) ≤
        P.referenceLog (chain r.castSucc) u ∧
          P.referenceLog (chain r.castSucc) u ≤ b * Real.exp (P.referenceLog (chain r.succ) u)) →
      (P.rate (F.freeNode l) u - P.rate j u) /
        (P.referenceLog (F.freeNode l) u - P.referenceLog j u) ≤ 2 * P.rate j u ∧
      Real.log (1 + (P.referenceLog (F.freeNode l) u - P.referenceLog j u)) ≤
        P.enteringExceptional j + (1 + Real.log 2) * P.referenceLog j u := by
  obtain ⟨chainFloor, chainBound⟩ := initialBoundary_chain_bounds aPositive bNonnegative
  obtain ⟨levelFloor, levelBound⟩ := initialBoundary_level_bounds C cap p n
  refine ⟨max chainFloor levelFloor, ?_⟩
  intro A q P l terminal chain rule j adjacent u late ready terminalOne nextOne nextRate nextLower
    clock terminalRate links
  let f := P.referenceLog (F.freeNode terminal)
  let L := levelFun n (fun v => 2 * f v)
  let T := levelFun (n + 1) (fun v => 2 * f v)
  let x := Real.log (A.scale q (F.freeNode l)) -
    ((Real.exp^[n]) (A.scale q (F.freeNode terminal) ^ 2)) ^ 2
  let slow := fun v => x * Real.exp (v - P.anchor)
  have xPositive : 0 < x := by simpa only [x, Nat.add_sub_cancel] using rule.input_pos
  have slowPositive : 0 ≤ slow u := mul_nonneg xPositive.le (Real.exp_pos _).le
  have chainZero : chain 0 = j := Fin.ext (rule.chain_zero.trans adjacent.symm)
  let s (r : ℕ) := P.referenceLog (chain ⟨min r (n + 1), by omega⟩) u
  have sZero : s 0 = P.referenceLog j u := by simp [s, chainZero]
  have sEnd : s (n + 1) = f u := by
    simpa only [s, min_self, Fin.last, f] using congrArg (fun i => P.referenceLog i u) rule.chain_last
  have link (r : ℕ) (hr : r < n + 1) : a * Real.exp (s (r + 1)) ≤ s r ∧
      s r ≤ b * Real.exp (s (r + 1)) := by
    simpa only [s, min_eq_left (show r ≤ n + 1 by omega), min_eq_left (show r + 1 ≤ n + 1 by omega),
      Fin.castSucc_mk, Fin.succ_mk]
      using links ⟨r, hr⟩
  have chainReady : chainFloor ≤ s (n + 1) := by
    rw [sEnd]
    exact (le_max_left _ _).trans ready
  have bracket := chainBound s (n + 1) chainReady link (n + 1) le_rfl
  rw [Nat.sub_self, sZero, sEnd] at bracket
  change 2 * levelFun (n + 1) (fun v => f v / 2) u ≤ P.referenceLog j u ∧
    P.referenceLog j u ≤ T u / 2 at bracket
  have smoothF : Smooth f := fun r => (P.referenceLog_smooth _).of_le (by exact_mod_cast le_top)
  have smoothDouble : Smooth (fun v => 2 * f v) := smoothF.const_mul 2
  have ⟨level, levelRate⟩ := levelBound f u smoothF ((le_max_right _ _).trans ready) terminalOne terminalRate
  rw [levelFun_succ] at bracket
  change 2 * Real.exp (levelFun n (fun v => f v / 2) u) ≤ P.referenceLog j u ∧
    P.referenceLog j u ≤ T u / 2 at bracket
  have levelSmall : 2 * L u ≤ P.referenceLog j u := by
    change 2 * L u ≤ Real.exp (levelFun n (fun v => f v / 2) u) at level
    linarith only [level, bracket.1, Real.exp_pos (levelFun n (fun v => f v / 2) u)]
  have rateSmall : 2 * deriv L u ≤ P.rate j u := by
    change 2 * |deriv L u| ≤ Real.exp (levelFun n (fun v => f v / 2) u) at levelRate
    linarith only [levelRate, bracket.1, nextLower, le_abs_self (deriv L u)]
  have towerOne : 1 ≤ T u := by
    exact le_trans (by linarith : 1 ≤ 2 * f u) (le_levelFun (fun v => 2 * f v) (n + 1) u)
  have formula (v : ℝ) (hv : P.start < v) : P.referenceLog (F.freeNode l) v = T v ^ 2 + slow v :=
    initialBoundary_referenceLog_formula rule hv
  have germ : P.referenceLog (F.freeNode l) =ᶠ[𝓝 u] (fun v => T v ^ 2 + slow v) := by
    filter_upwards [Ioi_mem_nhds late] with v hv
    exact formula v hv
  have slowDeriv : HasDerivAt slow (slow u) u := by
    simpa only [slow, id_eq, mul_one] using (((hasDerivAt_id u).sub_const P.anchor).exp.const_mul x)
  have towerDeriv : HasDerivAt T (T u * deriv L u) u := hasDerivAt_levelFun smoothDouble n u
  have rateEq : P.rate (F.freeNode l) u = 2 * T u ^ 2 * deriv L u + slow u := by
    have derivative := ((towerDeriv.pow 2).add slowDeriv).deriv
    change deriv (fun v => T v ^ 2 + slow v) u = _ at derivative
    rw [FreePath.rate, germ.deriv_eq, derivative]
    norm_num
    ring
  have gapLower : T u ^ 2 / 2 + slow u ≤ P.referenceLog (F.freeNode l) u - P.referenceLog j u := by
    rw [formula u late]
    nlinarith only [bracket.2, towerOne, mul_nonneg (sub_nonneg.mpr towerOne) (by linarith : 0 ≤ T u)]
  have gapPositive : 0 < P.referenceLog (F.freeNode l) u - P.referenceLog j u :=
    (by positivity : 0 < T u ^ 2 / 2 + slow u).trans_le gapLower
  constructor
  · apply (div_le_iff₀ gapPositive).mpr
    rw [rateEq]
    nlinarith only [mul_le_mul_of_nonneg_right rateSmall (sq_nonneg (T u)),
      mul_le_mul_of_nonneg_left gapLower (by linarith : 0 ≤ 2 * P.rate j u),
      mul_le_mul_of_nonneg_right nextRate slowPositive, nextRate, slowPositive]
  · have towerBound : T u ^ 2 ≤ Real.exp (P.referenceLog j u) := by
      change (levelFun (n + 1) (fun v => 2 * f v) u) ^ 2 ≤ _
      rw [levelFun_succ, pow_two, ← Real.exp_add, ← two_mul]
      exact Real.exp_le_exp.mpr levelSmall
    have contribution : P.referenceLog (F.freeNode l) u - P.referenceLog j u ≤
        1 * Real.exp (P.referenceLog j u) + x * Real.exp (u - P.anchor) := by
      rw [formula u late]
      change T u ^ 2 + slow u - P.referenceLog j u ≤ 1 * Real.exp (P.referenceLog j u) + slow u
      linarith only [towerBound, nextOne]
    have positive : 0 < j.val := by omega
    have pred : (⟨j.val - 1, by omega⟩ : Fin m) = F.freeNode l := by
      apply Fin.ext
      exact Nat.sub_eq_of_eq_add adjacent
    have uncapped : P.uncappedAnchor (F.freeNode l) = some x := by
      simpa only [x, Nat.add_sub_cancel] using rule.anchor
    rw [FreePath.enteringExceptional, dite_eq_left positive, pred, FreePath.exceptional, uncapped]
    simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using
      initialExceptional_log_gap gapPositive.le nextOne xPositive.le (by norm_num) clock contribution

#print axioms initialBoundary_referenceLog_formula
#print axioms initialPath_boundary_gap_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
