import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.GlobalFreeRuleRestriction
import Hilbert16.ChartRoomContinuation.InitialAdjacentFreeGap
import Hilbert16.ChartRoomContinuation.InitialFreeBoundaryGap
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealCap
import Hilbert16.FlagPaths.RealClasses
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.RealTower
import Hilbert16.FlagPaths.Rules
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.GlobalCapReferences
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.GlobalUncappedReferences
/-! # Lower real rates of the explicit free logarithms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.InversePackets.DatumEstimates
open scoped Topology

/-- A real tower square plus an uncapped exponential has rate at least
its value once the terminal logarithm and rate reach their stated floors.
Source: `02-flags.tex:323–336,409–424`. -/
theorem initialPath_tower_rate_ge_log {m k : ℕ} {F : FlagSignature m k} (P : FreePath F)
    (i : Fin m) (terminal : Fin k) (n : ℕ) (x : ℝ) {u : ℝ} (past : P.start < u)
    (nonnegative : 0 ≤ P.referenceLog (F.freeNode terminal) u)
    (rate : 1 ≤ P.rate (F.freeNode terminal) u)
    (formula : ∀ v, P.start < v → P.referenceLog i v =
      ((Real.exp^[n + 1]) (2 * P.referenceLog (F.freeNode terminal) v)) ^ 2 +
        x * Real.exp (v - P.anchor)) : P.referenceLog i u ≤ P.rate i u := by
  let f := P.referenceLog (F.freeNode terminal)
  let h (v : ℝ) := 2 * f v
  let T := levelFun (n + 1) h
  let slow (v : ℝ) := x * Real.exp (v - P.anchor)
  have smoothF : Smooth f := fun r => (P.referenceLog_smooth _).of_le (by exact_mod_cast le_top)
  have smoothH : Smooth h := smoothF.const_mul 2
  have nonnegH : 0 ≤ h u := mul_nonneg (by norm_num) nonnegative
  have rateH : 1 ≤ deriv h u := by
    have derivative := (((smoothF 1).differentiable (by norm_num) u).hasDerivAt.const_mul 2).deriv
    change deriv h u = 2 * P.rate (F.freeNode terminal) u at derivative
    rw [derivative]
    linarith only [rate]
  have towerGrowth := (levelFun_deriv_ge smoothH nonnegH rateH n).1
  have germ : P.referenceLog i =ᶠ[𝓝 u] (fun v => T v ^ 2 + slow v) :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds past) formula
  have slowDeriv : HasDerivAt slow (slow u) u := by
    simpa only [slow, id_eq, mul_one] using (((hasDerivAt_id u).sub_const P.anchor).exp.const_mul x)
  have towerDeriv : HasDerivAt T (T u * deriv (levelFun n h) u) u := hasDerivAt_levelFun smoothH n u
  have derivative := ((towerDeriv.pow 2).add slowDeriv).deriv
  change deriv (fun v => T v ^ 2 + slow v) u = _ at derivative
  norm_num at derivative
  rw [germ.eq_of_nhds, FreePath.rate, germ.deriv_eq, derivative]
  nlinarith only [mul_le_mul_of_nonneg_left towerGrowth (sq_nonneg (T u)), sq_nonneg (T u)]

private theorem initialAdjacentFree_growth_of_rule
    {m k : ℕ} {F : FlagSignature m k} (A : FlagSequence F) (q : ℕ)
    (P : FreePath F) (B : ℝ) (tuning : Fin k → ℝ) (l next : Fin k)
    (adjacent : (F.freeNode next).val = (F.freeNode l).val + 1)
    (rule : GlobalFreeNodeRule A q P B tuning l) {u : ℝ} (past : P.start < u)
    (laterRate : ∀ a : Fin k, F.freeNode l < F.freeNode a → 1 ≤ P.rate (F.freeNode a) u) :
    P.referenceLog (F.freeNode l) u - P.referenceLog (F.freeNode next) u ≤
      P.rate (F.freeNode l) u - P.rate (F.freeNode next) u := by
  by_cases capped : ∃ d child, CapOwner A (F.freeNode l) d child
  · obtain ⟨d, child, owner⟩ := capped
    obtain ⟨_, _, _, _, _, speed⟩ :=
      globalFreeNodeRule_capped_reference_estimates A q P B tuning l next child adjacent d owner rule u past
    exact (speed (laterRate child owner.2.2.1)).1
  · obtain ⟨_, _, jet, _⟩ :=
      globalFreeNodeRule_uncapped_reference_controls A q P B tuning l next adjacent capped rule u past
    have speed : P.rate (F.freeNode l) u - P.rate (F.freeNode next) u =
        P.referenceLog (F.freeNode l) u - P.referenceLog (F.freeNode next) u :=
      (deriv_sub ((P.referenceLog_smooth _).differentiable (by simp) u)
        ((P.referenceLog_smooth _).differentiable (by simp) u)).symm.trans jet
    exact speed.ge

/-- On a real slice with logarithms at least one, every free logarithm has
rate at least its logarithm. The controlling free nodes in each formula
are later in the flag. Source: `02-flags.tex:288–336,429–487`. -/
theorem initialPath_free_rate_ge_log {m k : ℕ} {F : FlagSignature m k} (P : FreePath F)
    (rules : FollowsFreeRules P) {u : ℝ} (past : P.start < u)
    (floor : ∀ l : Fin k, 1 ≤ P.referenceLog (F.freeNode l) u) (l : Fin k) :
    P.referenceLog (F.freeNode l) u ≤ P.rate (F.freeNode l) u := by
  obtain ⟨A, q, B, tuning, rule⟩ := rules
  induction l using (measure (fun l : Fin k => m - (F.freeNode l).val)).wf.induction with
  | h l ih =>
    have later (a : Fin k) (order : F.freeNode l < F.freeNode a) :
        P.referenceLog (F.freeNode a) u ≤ P.rate (F.freeNode a) u := by
      apply ih a
      change m - (F.freeNode a).val < m - (F.freeNode l).val
      rw [Fin.lt_def] at order
      have size := (F.freeNode a).isLt
      omega
    by_cases last : (F.freeNode l).val + 1 = m
    · have smallest : F.freeNode l = P.smallestNode := Fin.ext (by have := P.smallest_last; omega)
      have germ : P.referenceLog P.smallestNode =ᶠ[𝓝 u] Real.exp :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds past) (fun v hv => P.smallest_log v hv)
      rw [smallest, P.smallest_log u past, FreePath.rate, germ.deriv_eq, (Real.hasDerivAt_exp u).deriv]
    · have size := (F.freeNode l).isLt
      have nextExists : (F.freeNode l).val + 1 < m := by omega
      let j : Fin m := ⟨(F.freeNode l).val + 1, nextExists⟩
      have nextOrder : F.freeNode l < j := Fin.lt_def.mpr (by dsimp [j]; omega)
      by_cases free : j ∈ Set.range F.freeNode
      · obtain ⟨next, index⟩ := free
        have adjacent : (F.freeNode next).val = (F.freeNode l).val + 1 := congrArg Fin.val index
        have below := later next (index.symm ▸ nextOrder)
        have gap := initialAdjacentFree_growth_of_rule A q P B tuning l next adjacent (rule l) past
          (fun a order => (floor a).trans (later a order))
        linarith only [below, gap]
      · obtain ⟨length, chain, terminal, boundary⟩ :=
          rule_boundary ((rule l).on_domain A q P B tuning l) (n := j) rfl free
        have lengthPositive := boundary.length_pos
        obtain ⟨n, lengthEq⟩ := Nat.exists_eq_succ_of_ne_zero lengthPositive.ne'
        subst length
        have first : chain 0 = j := Fin.ext boundary.chain_zero
        have ordered : StrictMono chain := Fin.strictMono_iff_lt_succ.mpr fun r => (boundary.links r).2.1
        have endOrder : F.freeNode l < F.freeNode terminal := by
          rw [← boundary.chain_last]
          exact nextOrder.trans_le (first ▸ ordered.monotone (Fin.zero_le (Fin.last (n + 1))))
        let x := Real.log (A.scale q (F.freeNode l)) -
          ((Real.exp^[n]) (A.scale q (F.freeNode terminal) ^ 2)) ^ 2
        exact initialPath_tower_rate_ge_log P (F.freeNode l) terminal n x past
          (zero_le_one.trans (floor terminal)) ((floor terminal).trans (later terminal endOrder))
          (fun _ hv => initialBoundary_referenceLog_formula boundary hv)

/-- A capped or uncapped gap between consecutive free nodes grows at least
as fast as its value once the free logarithms are at least one.
Source: `02-flags.tex:298–322,429–487`. -/
theorem initialPath_adjacent_free_gap_growth {m k : ℕ} {F : FlagSignature m k} (P : FreePath F)
    (rules : FollowsFreeRules P) {u : ℝ} (past : P.start < u)
    (floor : ∀ l : Fin k, 1 ≤ P.referenceLog (F.freeNode l) u) (l next : Fin k)
    (adjacent : (F.freeNode next).val = (F.freeNode l).val + 1) :
    P.referenceLog (F.freeNode l) u - P.referenceLog (F.freeNode next) u ≤
      P.rate (F.freeNode l) u - P.rate (F.freeNode next) u := by
  have rates (a : Fin k) := (floor a).trans (initialPath_free_rate_ge_log P rules past floor a)
  obtain ⟨A, q, B, tuning, rule⟩ := rules
  exact initialAdjacentFree_growth_of_rule A q P B tuning l next adjacent (rule l) past (fun a _ => rates a)

#print axioms initialPath_tower_rate_ge_log
#print axioms initialPath_free_rate_ge_log
#print axioms initialPath_adjacent_free_gap_growth

end Hilbert16.FramePolynomial.ChartRoomAssembly
