import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.FreeDependentBoundaryLimits
import Hilbert16.ChartRoomContinuation.InterpolatedFreeJets
import Hilbert16.FlagPaths.RealBoundary
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealCap
import Hilbert16.FlagPaths.RealClasses
import Hilbert16.FlagPaths.RealFree
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.RealTower
import Hilbert16.FlagPaths.Rules
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.GlobalCapReferences
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.GlobalUncappedReferences
import Hilbert16.Separation.BlockBoundary
import Hilbert16.Separation.BoundaryFreeIdentity
import Hilbert16.Separation.FreeGapPaths
/-! # Real growth at free chart nodes and their adjacent gaps -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.OneRateLayers
  Hilbert16.InversePackets.DatumEstimates
open scoped Topology

private theorem rate_sub_eq {m k : ℕ} {F : FlagSignature m k} (P : FreePath F)
    (j l : Fin m) (u : ℝ) :
    deriv (fun v => P.referenceLog j v - P.referenceLog l v) u = P.rate j u - P.rate l u :=
  deriv_sub ((P.referenceLog_smooth j).differentiable (by simp) u)
    ((P.referenceLog_smooth l).differentiable (by simp) u)

/-- An adjacent gap of free nodes grows at least at its own value on every
individual path. The eventual threshold for a cap only needs its fixed
controlling rate to exceed one. Source: `02-flags.tex:426–447,501–508`. -/
theorem interpolatedPath_free_free_gap_growth
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F} (G : AngularGeometry P)
    (rules : FollowsFreeRules P) {l next : Fin k}
    (adjacent : (F.freeNode next).val = (F.freeNode l).val + 1) :
    ∀ᶠ u in atTop, P.referenceLog (F.freeNode l) u - P.referenceLog (F.freeNode next) u ≤
      P.rate (F.freeNode l) u - P.rate (F.freeNode next) u := by
  obtain ⟨A, q, B, tuning, rule⟩ := rules
  by_cases capped : ∃ d child, CapOwner A (F.freeNode l) d child
  · obtain ⟨d, child, owner⟩ := capped
    filter_upwards [eventually_gt_atTop P.start,
      (G.rate_diverges (F.freeNode child)).eventually_ge_atTop 1] with u hu rate
    exact ((globalFreeNodeRule_capped_reference_estimates A q P B tuning l next child
      adjacent d owner (rule l) u hu).2.2.2.2.2 rate).1
  · filter_upwards [eventually_gt_atTop P.start] with u hu
    have equality := (globalFreeNodeRule_uncapped_reference_controls A q P B tuning l next
      adjacent capped (rule l) u hu).2.2.1
    rw [rate_sub_eq] at equality
    exact equality.ge

/-- Each real free logarithm eventually grows at least as fast as its
value. Source: `02-flags.tex:412,426–468,501–508`. -/
theorem interpolatedPath_free_growth
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F} (G : AngularGeometry P)
    (rules : FollowsFreeRules P) (l : Fin k) :
    ∀ᶠ u in atTop, P.referenceLog (F.freeNode l) u ≤ P.rate (F.freeNode l) u := by
  obtain ⟨A, q, B, tuning, allRules⟩ := rules
  have smooth (j : Fin m) : Smooth (P.referenceLog j) := fun r =>
    (P.referenceLog_smooth j).of_le (by exact_mod_cast le_top)
  have every : ∀ d : ℕ, ∀ l : Fin k, m - (F.freeNode l).val = d →
      ∀ᶠ u in atTop, P.referenceLog (F.freeNode l) u ≤ P.rate (F.freeNode l) u := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro l dist
      rcases allRules l with ⟨_, formula⟩ | ⟨next, adjacent, _⟩ |
        ⟨length, chain, terminal, lengthPos, _, _, _, xPos, _, formula⟩
      · have eq (u : ℝ) (hu : P.start < u) : P.referenceLog (F.freeNode l) u = Real.exp u := by
          rw [P.free_agreement l u hu, (formula u).1, ← Complex.ofReal_exp, Complex.ofReal_re]
        filter_upwards [eventually_gt_atTop P.start] with u hu
        change P.referenceLog (F.freeNode l) u ≤ deriv (P.referenceLog (F.freeNode l)) u
        rw [eq u hu, deriv_eq_of_eqOn eq hu, Real.deriv_exp]
      · have smaller : m - (F.freeNode next).val < d := by
          have := (F.freeNode next).isLt
          omega
        filter_upwards [ih _ smaller next rfl,
          interpolatedPath_free_free_gap_growth G ⟨A, q, B, tuning, allRules⟩ adjacent] with u h₁ h₂
        linarith
      · let f := P.referenceLog (F.freeNode terminal)
        let top := levelFun length (fun v => 2 * f v)
        let x := Real.log (A.scale q (F.freeNode l)) -
          ((Real.exp^[length - 1]) (A.scale q (F.freeNode terminal) ^ 2)) ^ 2
        have eq (u : ℝ) (hu : P.start < u) :
            P.referenceLog (F.freeNode l) u = top u ^ 2 + expGap x P.anchor u := by
          have real : P.referenceLog (F.freeNode l) u = towerFun length f u + expGap x P.anchor u :=
            (Hilbert16.Separation.boundary_free_reference_and_rate P l terminal (length - 1) x
              (fun z _ => formula z) hu).1
          rw [towerFun_eq lengthPos] at real
          exact real
        filter_upwards [eventually_gt_atTop P.start,
          (G.reference_diverges (F.freeNode terminal)).eventually_ge_atTop 1,
          (G.rate_diverges (F.freeNode terminal)).eventually_ge_atTop 1] with u hu fpos rpos
        have sf : Smooth (fun v => 2 * f v) := (smooth _).const_mul 2
        have first : HasDerivAt (fun v => 2 * f v) (2 * P.rate (F.freeNode terminal) u) u :=
          (((smooth _ 1).differentiable (by norm_num) u).hasDerivAt).const_mul 2
        have topGrowth : top u ≤ deriv top u :=
          (levelFun_deriv_ge sf (by linarith)
            (by rw [first.deriv]; linarith) length).2 lengthPos
        have topPositive : 0 ≤ top u := by
          have := le_levelFun (fun v => 2 * f v) length u
          change 0 ≤ levelFun length (fun v => 2 * f v) u
          change 1 ≤ f u at fpos
          linarith
        have topSmooth : Smooth top := levelFun_smooth sf length
        have sqSmooth : Smooth (fun v => top v ^ 2) := fun r => (topSmooth r).pow 2
        change P.referenceLog (F.freeNode l) u ≤ deriv (P.referenceLog (F.freeNode l)) u
        rw [eq u hu, deriv_eq_of_eqOn eq hu,
          deriv_add_smooth sqSmooth (expGap_smooth x P.anchor), deriv_sq_smooth topSmooth, deriv_expGap]
        have h := mul_le_mul_of_nonneg_left topGrowth topPositive
        nlinarith
  exact every _ l rfl

/-- The gap to a dependent successor grows at least at half its value.
Source: `02-flags.tex:449–468,501–508`. -/
theorem interpolatedPath_free_dependent_gap_half_growth
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R : PacketRequest m n k b} {t : PacketTest F n b R}
    (I : InterpolatedMember E t) (rules : FollowsFreeRules t.path) {l : Fin k} {e : Fin m}
    (adjacent : e.val = (F.freeNode l).val + 1) (dependent : e ∉ range F.freeNode) :
    ∀ᶠ u in atTop, (t.path.referenceLog (F.freeNode l) u - t.path.referenceLog e u) / 2 ≤
      t.path.rate (F.freeNode l) u - t.path.rate e u := by
  have limit := (interpolatedPath_free_dependent_boundary_limits E t I rules adjacent dependent).2
  filter_upwards [interpolatedPath_free_growth t.geometry rules l,
    (t.geometry.reference_diverges e).eventually_ge_atTop 0,
    (t.geometry.rate_diverges (F.freeNode l)).eventually_ge_atTop 1,
    (tendsto_order.mp limit).2 (1 / 2) (by norm_num)] with u free pos rate small
  have bound := (div_lt_iff₀ (zero_lt_one.trans_le rate)).mp small
  linarith

#print axioms interpolatedPath_free_free_gap_growth
#print axioms interpolatedPath_free_growth
#print axioms interpolatedPath_free_dependent_gap_half_growth

end Hilbert16.FramePolynomial.ChartRoomAssembly
