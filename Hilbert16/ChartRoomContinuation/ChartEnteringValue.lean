import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.ChartClock
import Hilbert16.ChartRoomContinuation.DependentLeadingLimits
import Hilbert16.ChartRoomContinuation.FreeGapGrowth
import Hilbert16.FlagPaths.Blocks
import Hilbert16.FlagPaths.CxBoundary
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealCap
import Hilbert16.FlagPaths.RealClasses
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.RealTower
import Hilbert16.FlagPaths.Rules
import Hilbert16.FlagPaths.TowerCompare
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.GlobalCapReferences
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.GlobalUncappedReferences
import Hilbert16.Separation.BlockBoundary
import Hilbert16.Separation.BoundaryFreeIdentity
import Hilbert16.Separation.FreeGapPaths
/-! # The real logarithm before an entering chart band -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.OneRateLayers
  Hilbert16.InversePackets.DatumEstimates
open scoped Topology

/-- Repeated positive leading terms give a lower tower bound along a
chain of dependent nodes, on the selected real ray.
Source: `02-flags.tex:419–424,449–460,817–826`. -/
theorem interpolatedPath_chain_lower_tower
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R : PacketRequest m n k b} (t : PacketTest F n b R) (I : InterpolatedMember E t)
    {length : ℕ} (chain : Fin (length + 1) → Fin m)
    (link : ∀ s : Fin length, LeadingChild F (chain s.castSucc) (chain s.succ)) :
    ∀ᶠ u in atTop, 2 * (Real.exp^[length]) (t.path.referenceLog (chain (Fin.last length)) u / 2) ≤
      t.path.referenceLog (chain 0) u := by
  let P := t.path
  let f := P.referenceLog (chain (Fin.last length))
  let T (r : ℕ) (u : ℝ) := (Real.exp^[r]) (f u / 2)
  have ftop : Tendsto f atTop atTop := t.geometry.reference_diverges _
  have top (r : ℕ) : Tendsto (T r) atTop atTop :=
    tendsto_atTop_mono' _ (Eventually.of_forall fun u => exp_iter_ge (f u / 2) r)
      (ftop.atTop_div_const (by norm_num))
  have aux (r : ℕ) (hr : r ≤ length) :
      ∀ᶠ u in atTop, 2 * T r u ≤ P.referenceLog (chain ⟨length - r, by omega⟩) u := by
    induction r with
    | zero =>
      have idx : (⟨length - 0, by omega⟩ : Fin (length + 1)) = Fin.last length := rfl
      rw [idx]
      exact Eventually.of_forall fun u => by simp [T, f]; ring_nf; rfl
    | succ r ih =>
      let s : Fin length := ⟨length - (r + 1), by omega⟩
      have childIndex : chain s.succ = chain ⟨length - r, by omega⟩ := by
        apply congrArg chain
        apply Fin.ext
        change length - (r + 1) + 1 = length - r
        omega
      let a := F.coefficient (chain s.castSucc) (chain s.succ)
      have ha : 0 < a := (link s).2.2.1
      have lower := (interpolatedPath_dependent_limits E t I (link s)).1
      have child := ih (by omega)
      rw [← childIndex] at child
      filter_upwards [child, (tendsto_order.mp lower).1 (a / 2) (by linarith),
        (top r).eventually_ge_atTop (4 / a)] with u hchild hparent big
      have hpar := (lt_div_iff₀ (Real.exp_pos (P.referenceLog (chain s.succ) u))).mp hparent
      have hlarge : 4 / a ≤ Real.exp (T r u) := by linarith [Real.add_one_le_exp (T r u)]
      have denominator := (div_le_iff₀ ha).mp hlarge
      have hrec : T (r + 1) u = Real.exp (T r u) := Function.iterate_succ_apply' _ _ _
      change 2 * T (r + 1) u ≤ P.referenceLog (chain s.castSucc) u
      rw [hrec]
      calc
        _ ≤ (a / 2) * Real.exp (2 * T r u) := by
          rw [show 2 * T r u = T r u + T r u by ring, Real.exp_add]
          nlinarith [mul_le_mul_of_nonneg_right denominator (Real.exp_pos (T r u)).le]
        _ ≤ (a / 2) * Real.exp (P.referenceLog (chain s.succ) u) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hchild) (half_pos ha).le
        _ ≤ _ := hpar.le
  simpa only [Nat.sub_self, Fin.zero_eta, T] using aux length le_rfl

/-- On one fixed path the logarithm preceding a band is bounded by the
band's real scale, up to a constant depending on that path.
Source: `02-flags.tex:793–835`. -/
theorem interpolatedPath_entering_value
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R : PacketRequest m n k b} {t : PacketTest F n b R} (I : InterpolatedMember E t)
    (rules : FollowsFreeRules t.path) {i j : Fin m} (next : j.val = i.val + 1) :
    ∃ B, 1 ≤ B ∧ ∀ᶠ u in atTop, t.path.referenceLog i u ≤ B * t.path.scale j u := by
  let P := t.path
  let G := t.geometry
  by_cases free : i ∈ range F.freeNode
  · obtain ⟨l, rfl⟩ := free
    obtain ⟨A, q, back, tuning, rule⟩ := rules
    have common {x : ℝ} (hx : 0 < x)
        (bound : ∀ᶠ u in atTop, P.referenceLog (F.freeNode l) u ≤ P.scale j u + expGap x P.anchor u) :
        ∃ B, 1 ≤ B ∧ ∀ᶠ u in atTop, P.referenceLog (F.freeNode l) u ≤ B * P.scale j u := by
      let B := x * Real.exp (-P.anchor)
      have Bnonneg : 0 ≤ B := by dsimp [B]; positivity
      refine ⟨1 + B, by linarith, ?_⟩
      filter_upwards [bound, referenceLog_eventually_ge_clock G j] with u hu hclock
      have xeq : expGap x P.anchor u = B * Real.exp u := by
        change x * Real.exp (u - P.anchor) = x * Real.exp (-P.anchor) * Real.exp u
        rw [sub_eq_add_neg, Real.exp_add]; ring
      have expBound : P.referenceLog j u ≤ P.scale j u := by
        dsimp only [FreePath.scale]; linarith [Real.add_one_le_exp (P.referenceLog j u)]
      have h := mul_le_mul_of_nonneg_left (hclock.trans expBound) Bnonneg
      rw [xeq] at hu
      change B * Real.exp u ≤ B * P.scale j u at h
      linarith only [hu, h, show (1 + B) * P.scale j u = P.scale j u + B * P.scale j u by ring]
    by_cases nextFree : j ∈ range F.freeNode
    · obtain ⟨nxt, rfl⟩ := nextFree
      by_cases capped : ∃ d child, CapOwner A (F.freeNode l) d child
      · obtain ⟨d, child, owner⟩ := capped
        have cap := rule_capped (globalFreeNodeRule_on_domain (rule l)) next owner
        refine common cap.input_pos ?_
        filter_upwards [eventually_gt_atTop P.start] with u hu
        have h := (globalFreeNodeRule_capped_reference_estimates A q P back tuning l nxt child
          next d owner (rule l) u hu).2.2.2.1
        have hupper := Real.add_one_le_exp (P.referenceLog (F.freeNode nxt) u)
        change P.referenceLog (F.freeNode l) u ≤
          Real.exp (P.referenceLog (F.freeNode nxt) u) +
            expGap (capInput (gapAt A q (F.freeNode l) (F.freeNode nxt))
              (tuning l * A.scale q (F.freeNode child))) P.anchor u
        linarith only [h, hupper]
      · have uncapped := rule_uncapped (globalFreeNodeRule_on_domain (rule l)) next capped
        refine common uncapped.1 ?_
        filter_upwards [eventually_gt_atTop P.start] with u hu
        have h := (globalFreeNodeRule_uncapped_reference_controls A q P back tuning l nxt
          next capped (rule l) u hu).1
        have hupper := Real.add_one_le_exp (P.referenceLog (F.freeNode nxt) u)
        change P.referenceLog (F.freeNode l) u ≤
          Real.exp (P.referenceLog (F.freeNode nxt) u) + _
        linarith
    · obtain ⟨length, chain, terminal, boundary⟩ :=
        rule_boundary (globalFreeNodeRule_on_domain (rule l)) next nextFree
      let f := P.referenceLog (F.freeNode terminal)
      let x := Real.log (A.scale q (F.freeNode l)) -
        ((Real.exp^[length - 1]) (A.scale q (F.freeNode terminal) ^ 2)) ^ 2
      have idx : chain 0 = j := Fin.ext (boundary.chain_zero.trans next.symm)
      have lower := interpolatedPath_chain_lower_tower E t I chain boundary.links
      rw [idx, boundary.chain_last] at lower
      have proper := (G.reference_diverges (F.freeNode terminal)).eventually
        (eventually_level_compare (length - 1) 1 le_rfl)
      refine common (x := x) boundary.input_pos ?_
      filter_upwards [lower, proper, eventually_gt_atTop P.start] with u hlow hprop hu
      have properLevel : (Real.exp^[length - 1]) (2 * f u) ≤
          (Real.exp^[length]) (f u / 2) := by
        have h := boundary.length_pos
        have split : length = (length - 1) + 1 := by omega
        have hp : (Real.exp^[length - 1]) (2 * f u) ≤
            Real.exp ((Real.exp^[length - 1]) (f u / 2)) := by
          change 1 * (1 + (Real.exp^[length - 1]) (2 * f u)) ^ ⌈(1 : ℝ)⌉₊ ≤
            Real.exp ((Real.exp^[length - 1]) (f u / 2)) at hprop
          norm_num at hprop
          linarith
        have equality : (Real.exp^[length]) (f u / 2) =
            Real.exp ((Real.exp^[length - 1]) (f u / 2)) := by
          conv_lhs => rw [split, Function.iterate_succ_apply']
        exact hp.trans_eq equality.symm
      have real : P.referenceLog (F.freeNode l) u = towerFun length f u + expGap x P.anchor u :=
        (Hilbert16.Separation.boundary_free_reference_and_rate P l terminal (length - 1) x
          boundary.formula hu).1
      rw [real, towerFun_eq boundary.length_pos]
      refine add_le_add ?_ le_rfl
      change ((Real.exp^[length]) (2 * f u)) ^ 2 ≤ Real.exp (P.referenceLog j u)
      rw [rexp_iterate_pred boundary.length_pos, pow_two, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
  · obtain ⟨lead, child⟩ := exists_leadingChild free
    have hlead : j ≤ lead := Fin.le_def.mpr (by have := Fin.lt_def.mp child.2.1; omega)
    let B := F.coefficient i lead + 1
    have B₁ : 1 ≤ B := by dsimp [B]; linarith [child.2.2.1]
    have ordered : ∀ᶠ u in atTop, P.referenceLog lead u ≤ P.referenceLog j u := by
      rcases hlead.eq_or_lt with rfl | h
      · exact Eventually.of_forall fun _ => le_rfl
      · exact ((G.gap_diverges j lead h).eventually_ge_atTop 0).mono fun _ hu => sub_nonneg.mp hu
    refine ⟨B, B₁, ?_⟩
    filter_upwards [(tendsto_order.mp (interpolatedPath_dependent_limits E t I child).1).2 B
      (by dsimp [B]; linarith), ordered] with u hu hord
    exact ((div_lt_iff₀ (Real.exp_pos _)).mp hu).le.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hord) (zero_le_one.trans B₁))

#print axioms interpolatedPath_chain_lower_tower
#print axioms interpolatedPath_entering_value

end Hilbert16.FramePolynomial.ChartRoomAssembly
