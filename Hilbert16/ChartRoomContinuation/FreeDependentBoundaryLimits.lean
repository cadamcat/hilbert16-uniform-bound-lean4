import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.GlobalFreeRuleRestriction
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.DependentLeadingLimits
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.Rules
import Hilbert16.FlagPaths.TowerCompare
/-! # The real gap at a free-to-dependent boundary -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.OneRateLayers
open scoped Topology

/-- At a free-to-dependent boundary, the following dependent logarithm
and rate are negligible compared with the free logarithm and rate. The
boundary tower uses the actual fixed free-path data.
Source: `02-flags.tex:323–336,409–424`, `04-calculus.tex:755–784`. -/
theorem interpolatedPath_free_dependent_boundary_limits
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (I : InterpolatedMember E T) (rules : FollowsFreeRules T.path)
    {l : Fin k} {e : Fin m} (next : e.val = (F.freeNode l).val + 1)
    (dependent : e ∉ Set.range F.freeNode) :
    Tendsto (fun u => T.path.referenceLog e u / T.path.referenceLog (F.freeNode l) u)
      atTop (𝓝 0) ∧
    Tendsto (fun u => T.path.rate e u / T.path.rate (F.freeNode l) u) atTop (𝓝 0) := by
  let P := T.path
  let G := T.geometry
  obtain ⟨A, q, B, tuning, rule⟩ := rules
  obtain ⟨len, chain, terminal, boundary⟩ :=
    rule_boundary (GlobalFreeNodeRule.on_domain A q P B tuning l (rule l)) next dependent
  have chainZero : chain 0 = e := Fin.ext (boundary.chain_zero.trans next.symm)
  let tower (r : ℕ) (u : ℝ) := (Real.exp^[r]) (2 * P.referenceLog (F.freeNode terminal) u)
  have towerTop (r : ℕ) : Tendsto (tower r) atTop atTop := by
    induction r with
    | zero =>
      simpa only [tower, Function.iterate_zero, id_eq] using
        (G.reference_diverges (F.freeNode terminal)).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
    | succ r ih =>
      simpa only [tower, Function.comp_def, Function.iterate_succ_apply'] using
        Real.tendsto_exp_atTop.comp ih
  have chainUpper (r : ℕ) (hr : r ≤ len) :
      ∀ᶠ u in atTop, P.referenceLog (chain ⟨len - r, by omega⟩) u ≤ tower r u / 2 := by
    induction r with
    | zero =>
      have idx : (⟨len - 0, by omega⟩ : Fin (len + 1)) = Fin.last len := by rfl
      rw [idx, boundary.chain_last]
      exact Eventually.of_forall fun u => by simp [tower]
    | succ r ih =>
      let s : Fin len := ⟨len - (r + 1), by omega⟩
      have hlink := boundary.links s
      let c := F.coefficient (chain s.castSucc) (chain s.succ) + 1
      have largeParent :
          ∀ᶠ u in atTop, P.referenceLog (chain s.castSucc) u ≤
            c * Real.exp (P.referenceLog (chain s.succ) u) := by
        have lim := (interpolatedPath_dependent_limits E T I hlink).1
        filter_upwards [(tendsto_order.mp lim).2 c (by dsimp [c]; linarith)] with u h
        exact ((div_lt_iff₀ (Real.exp_pos _)).mp h).le
      have predIdx : chain s.succ = chain ⟨len - r, by omega⟩ := by
        apply congrArg chain
        apply Fin.ext
        change len - (r + 1) + 1 = len - r
        omega
      have child := ih (by omega)
      rw [← predIdx] at child
      filter_upwards [largeParent, child, (towerTop r).eventually_ge_atTop (4 * c)] with
        u parent small large
      have cpos : 0 < c := by dsimp [c]; linarith [hlink.2.2.1]
      have abs : c ≤ Real.exp (tower r u / 2) / 2 := by
        linarith [Real.add_one_le_exp (tower r u / 2)]
      change P.referenceLog (chain s.castSucc) u ≤ tower (r + 1) u / 2
      have square : tower (r + 1) u = Real.exp (tower r u / 2) ^ 2 := by
        rw [show tower (r + 1) u = Real.exp (tower r u) from
          Function.iterate_succ_apply' Real.exp r _]
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
      rw [square]
      calc
        _ ≤ c * Real.exp (P.referenceLog (chain s.succ) u) := parent
        _ ≤ c * Real.exp (tower r u / 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr small) cpos.le
        _ ≤ (Real.exp (tower r u / 2) / 2) * Real.exp (tower r u / 2) :=
          mul_le_mul_of_nonneg_right abs (Real.exp_pos _).le
        _ = _ := by ring
  have dependentUpper : ∀ᶠ u in atTop, P.referenceLog e u ≤ tower len u / 2 := by
    simpa only [Nat.sub_self, Fin.zero_eta, chainZero] using chainUpper len le_rfl
  have freeLower : ∀ᶠ u in atTop, tower len u ^ 2 ≤ P.referenceLog (F.freeNode l) u := by
    let x := Real.log (A.scale q (F.freeNode l)) -
      ((Real.exp^[len - 1]) (A.scale q (F.freeNode terminal) ^ 2)) ^ 2
    have xpos : 0 < x := boundary.input_pos
    filter_upwards [eventually_gt_atTop P.start] with u hu
    have real (j : Fin k) : P.freeLog (u : ℂ) j = (P.referenceLog (F.freeNode j) u : ℂ) := by
      exact Complex.ext (P.free_agreement j u hu).symm (by simpa using P.freeLog_real u hu j)
    have formula := boundary.formula (u : ℂ) (P.ray u hu)
    change P.freeLog (u : ℂ) l =
      ((Complex.exp^[len - 1]) (Complex.exp (P.freeLog (u : ℂ) terminal) ^ 2)) ^ 2 +
        (x : ℂ) * Complex.exp ((u : ℂ) - (P.anchor : ℂ)) at formula
    have expSquare (v : ℝ) : Real.exp v ^ 2 = Real.exp (2 * v) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [real l, real terminal, ← Complex.ofReal_exp, ← Complex.ofReal_pow, expSquare,
      complex_exp_iterate_ofReal] at formula
    have towerEq : (Real.exp^[len - 1]) (Real.exp (2 * P.referenceLog (F.freeNode terminal) u)) =
        tower len u := by
      change _ = (Real.exp^[len]) (2 * P.referenceLog (F.freeNode terminal) u)
      have lenSucc : (len - 1).succ = len := by have := boundary.length_pos; omega
      rw [← Function.iterate_succ_apply, lenSucc]
    rw [towerEq, ← Complex.ofReal_pow, ← Complex.ofReal_sub, ← Complex.ofReal_exp,
      ← Complex.ofReal_mul, ← Complex.ofReal_add] at formula
    rw [Complex.ofReal_injective formula]
    exact le_add_of_nonneg_right (mul_nonneg xpos.le (Real.exp_pos _).le)
  let H := tower len
  have Htop : Tendsto H atTop atTop := towerTop len
  have Hlarge := Htop.eventually_ge_atTop (1 : ℝ)
  have start := eventually_gt_atTop G.commonStart
  constructor
  · have inverse : Tendsto (fun u => 1 / H u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Htop
    refine squeeze_zero_norm' ?_ inverse
    filter_upwards [Hlarge, dependentUpper, freeLower, start] with u hH hsmall hbig hu
    have pos := G.reference_positive true e e u (by rwa [G.common_start true e])
    have fpos : 0 < P.referenceLog (F.freeNode l) u :=
      (pow_pos (zero_lt_one.trans_le hH) 2).trans_le hbig
    change ‖P.referenceLog e u / P.referenceLog (F.freeNode l) u‖ ≤ 1 / H u
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (zero_lt_one.trans pos).le fpos.le)]
    calc
      _ ≤ H u / (H u ^ 2) :=
        (div_le_div_of_nonneg_right (by linarith) fpos.le).trans
          (div_le_div_of_nonneg_left (by positivity) (pow_pos (zero_lt_one.trans_le hH) 2) hbig)
      _ = _ := by field_simp
  · let p := G.polylogPower
    have logTop : Tendsto (fun u => 1 + Real.log (H u)) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 (Real.tendsto_log_atTop.comp Htop)
    have plog : Tendsto (fun u => (1 + Real.log (H u)) ^ p / H u) atTop (𝓝 0) := by
      have lim := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p).comp logTop).const_mul (Real.exp 1)
      rw [mul_zero] at lim
      refine lim.congr' ?_
      filter_upwards [Hlarge] with u hH
      simp only [Function.comp_apply, Real.exp_neg, Real.exp_add,
        Real.exp_log (zero_lt_one.trans_le hH)]
      field_simp
    have majorant := plog.const_mul (G.constant ^ 2)
    rw [mul_zero] at majorant
    refine squeeze_zero_norm' ?_ majorant
    filter_upwards [Hlarge, dependentUpper, freeLower, start] with u hH hsmall hbig hu
    have eStart : (G.room true e).start < u := by rwa [G.common_start true e]
    have iStart : (G.room true (F.freeNode l)).start < u := by rwa [G.common_start true (F.freeNode l)]
    have ipos := G.rates_positive true (F.freeNode l) u iStart
    have epos := G.rates_positive true e u eStart
    have fH : P.referenceLog e u ≤ H u := by linarith
    have Cpos := G.constant_positive
    have logLE : 1 + Real.log (P.referenceLog e u) ≤ 1 + Real.log (H u) :=
      add_le_add le_rfl (Real.log_le_log (zero_lt_one.trans (G.reference_positive true e e u eStart)) fH)
    have logNonneg : 0 ≤ 1 + Real.log (P.referenceLog e u) :=
      add_nonneg zero_le_one (Real.log_nonneg (G.reference_positive true e e u eStart).le)
    have eUpper := (G.real_rate_bounds true e e u eStart).2
    have iLower := (G.real_rate_bounds true e (F.freeNode l) u eStart).1
    have lower : H u ^ 2 / G.constant ≤ P.rate (F.freeNode l) u :=
      (div_le_div_of_nonneg_right hbig Cpos.le).trans iLower
    have upper : P.rate e u ≤ G.constant * H u * (1 + Real.log (H u)) ^ p :=
      eUpper.trans (mul_le_mul (mul_le_mul_of_nonneg_left fH Cpos.le)
        (pow_le_pow_left₀ logNonneg logLE _) (by positivity) (by positivity))
    change ‖P.rate e u / P.rate (F.freeNode l) u‖ ≤
      G.constant ^ 2 * ((1 + Real.log (H u)) ^ p / H u)
    rw [Real.norm_eq_abs, abs_of_pos (div_pos epos ipos)]
    calc
      _ ≤ (G.constant * H u * (1 + Real.log (H u)) ^ p) / (H u ^ 2 / G.constant) :=
        (div_le_div_of_nonneg_right upper ipos.le).trans
          (div_le_div_of_nonneg_left (epos.le.trans upper)
            (div_pos (pow_pos (zero_lt_one.trans_le hH) 2) Cpos) lower)
      _ = _ := by field_simp

#print axioms interpolatedPath_free_dependent_boundary_limits

end Hilbert16.FramePolynomial.ChartRoomAssembly
