import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteVisibleCenterRead
import Hilbert16.CleanRoom.CenterLine
import Hilbert16.CleanRoom.CenterTerms
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Multiplicity
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.TaylorScaling
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.VisibleExit
import Hilbert16.EliminationCharts.SegmentTaylor
/-! # Numerical center scales before a prepared lift -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open scoped Topology

/-- Smallness at every fixed numerical floor power, along the already
selected clock. Source: `05-elimination.tex:593–597,741–748,870–875`. -/
def PreparedNumericallyNegligible (δ : NumericalWidth) (v : ℕ → ℝ) : Prop :=
  ∀ K : ℕ, ∀ᶠ a in atTop, |v a| ≤ δ.value a ^ K

/-- A negligible value divided by a fixed floor power tends to zero.
Source: `05-elimination.tex:593–597,818–821,870–875`. -/
theorem PreparedNumericallyNegligible.div_pow_tendsto_zero {δ : NumericalWidth} {v : ℕ → ℝ}
    (small : PreparedNumericallyNegligible δ v) (K : ℕ) :
    Tendsto (fun a => v a / δ.value a ^ K) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [small (K + 1), δ.tends_zero.eventually (gt_mem_nhds hε)] with a hs hd
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (pow_pos (δ.positive a) K),
    div_lt_iff₀ (pow_pos (δ.positive a) K)]
  rw [pow_succ, mul_comm] at hs
  exact hs.trans_lt (mul_lt_mul_of_pos_right hd (pow_pos (δ.positive a) K))

/-- Visible and negligible values can be separated on a strict cofinal
clock. Source: `05-elimination.tex:593–597,741–748`. -/
theorem prepared_visible_or_negligible (δ : NumericalWidth) (v : ℕ → ℝ) :
    (∃ (s : ℕ → ℕ) (_ : StrictMono s) (K : ℕ), 0 < K ∧
      ∀ a, δ.value (s a) ^ K ≤ |v (s a)|) ∨ PreparedNumericallyNegligible δ v := by
  by_cases seen : ∃ K : ℕ, 0 < K ∧ ∃ᶠ a in atTop, δ.value a ^ K ≤ |v a|
  · obtain ⟨K, hK, cofinal⟩ := seen
    obtain ⟨s, strict, bound⟩ := extraction_of_frequently_atTop cofinal
    exact Or.inl ⟨s, strict, K, hK, bound⟩
  · refine Or.inr fun K => ?_
    have absent : ¬ ∃ᶠ a in atTop, δ.value a ^ (K + 1) ≤ |v a| :=
      fun h => seen ⟨K + 1, Nat.succ_pos _, h⟩
    filter_upwards [not_frequently.mp absent] with a ha
    exact (lt_of_not_ge ha).le.trans (by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg (δ.positive a).le _) (δ.small a))

/-- A negligible transverse sequence cannot dominate a center width
visible in the inherited numerical floor.
Source: `05-elimination.tex:741–748,818–825`. -/
theorem prepared_negligible_ratio_of_visible_width {δ : NumericalWidth} {w s : ℕ → ℝ}
    (small : PreparedNumericallyNegligible δ w) (positive : ∀ a, 0 < s a) (visible : Visible δ s) :
    Tendsto (fun a => w a / s a) atTop (𝓝 0) := by
  obtain ⟨K, _, visible⟩ := visible
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [visible, small (K + 1), δ.tends_zero.eventually (gt_mem_nhds hε)] with a hs hw hδ
  rw [abs_of_pos (positive a)] at hs
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (positive a), div_lt_iff₀ (positive a), mul_comm]
  calc
    |w a| ≤ δ.value a ^ (K + 1) := hw
    _ = δ.value a ^ K * δ.value a := pow_succ _ _
    _ ≤ s a * δ.value a := mul_le_mul_of_nonneg_right hs (δ.positive a).le
    _ < s a * ε := mul_lt_mul_of_pos_left hδ (positive a)

/-- The fitted width selects either a finite signed ratio on a strict
clock or a transverse magnitude tending to infinity relative to the
width. Source: `05-elimination.tex:750–769,818–825`. -/
theorem prepared_center_transverse_ratio_split (w s : ℕ → ℝ) (positive : ∀ a, 0 < s a) :
    (∃ (clock : ℕ → ℕ) (_ : StrictMono clock) (u : ℝ),
      Tendsto (fun a => w (clock a) / s (clock a)) atTop (𝓝 u)) ∨
      Tendsto (fun a => |w a| / s a) atTop atTop := by
  let ratio (a : ℕ) := w a / s a
  by_cases bounded : ∃ K : ℝ, ∃ᶠ a in atTop, |ratio a| ≤ K
  · obtain ⟨K, bounded⟩ := bounded
    obtain ⟨sub, strict, inside⟩ := extraction_of_frequently_atTop bounded
    have closed (a : ℕ) : ratio (sub a) ∈ closedBall (0 : ℝ) K := by
      rw [mem_closedBall, Real.dist_eq, sub_zero]
      exact inside a
    obtain ⟨limit, _, clock, grows, tends⟩ := (isCompact_closedBall (0 : ℝ) K).tendsto_subseq closed
    exact Or.inl ⟨sub ∘ clock, strict.comp grows, limit, tends⟩
  · refine Or.inr (tendsto_atTop.mpr fun K => ?_)
    have beyond : ∀ᶠ a in atTop, ¬ |ratio a| ≤ K := not_frequently.mp fun h => bounded ⟨K, h⟩
    filter_upwards [beyond] with a ha
    have larger := (lt_of_not_ge ha).le
    rwa [show |ratio a| = |w a| / s a from by
      change |w a / s a| = _
      rw [abs_div, abs_of_pos (positive a)]] at larger

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {Q : RealPacketField Tag F n b} {W : PacketRegimeWitness Q.core}
  {j : Fin n} {p l : ℕ} {samples : ℕ → ℝ}

/-- When the transverse magnitude dominates the visible center width,
the actual physical samples divided by its fixed Taylor power converge
to a nonzero value on a constant sign subsequence.
Source: `05-elimination.tex:818–834`. -/
theorem prepared_center_unbounded_transverse_limit (C : PreparedCenterLine Q W j p l samples)
    (high : 1 < p) (multiple : ∀ e, 1 ≤ e → e ≤ p → e ∣ l) (positive : 0 < l)
    (s : ℕ → ℝ) (pos : ∀ a, 0 < s a) {K : ℝ} (hK : 1 ≤ K)
    (bound : ∀ᶠ a in atTop, |samples a| ≤ K * s a ^ (2 * l))
    (unbounded : Tendsto (fun a => |C.transverse a| / s a) atTop atTop) :
    ∃ (t : ℕ → ℕ) (_ : StrictMono t) (c : ℝ), c ≠ 0 ∧
      Tendsto (fun a => Q.value (W.point (C.clock (t a))) / |C.transverse (t a)| ^ p) atTop (𝓝 c) := by
  have nz : ∀ᶠ a in atTop, C.transverse a ≠ 0 := by
    filter_upwards [tendsto_atTop.mp unbounded 1] with a ha
    intro zero
    simp only [zero, abs_zero, zero_div] at ha
    exact one_ne_zero (le_antisymm ha zero_le_one)
  have sign : ∃ (t : ℕ → ℕ) (_ : StrictMono t) (ε : ℝ), ε ≠ 0 ∧
      (∀ a, 0 < |C.transverse (t a)|) ∧ ∀ a, C.transverse (t a) / |C.transverse (t a)| = ε := by
    by_cases plus : ∃ᶠ a in atTop, 0 < C.transverse a
    · obtain ⟨t, ht, paid⟩ := extraction_of_frequently_atTop plus
      exact ⟨t, ht, 1, one_ne_zero, fun a => abs_pos.mpr (paid a).ne',
        fun a => by rw [abs_of_pos (paid a), div_self (paid a).ne']⟩
    · have negative : ∀ᶠ a in atTop, C.transverse a < 0 := by
        filter_upwards [not_frequently.mp plus, nz] with a ha hn
        exact lt_of_le_of_ne (le_of_not_gt ha) hn
      obtain ⟨N, negative⟩ := eventually_atTop.mp negative
      let t := fun a => a + N
      have neg (a : ℕ) : C.transverse (t a) < 0 := negative _ (Nat.le_add_left _ _)
      exact ⟨t, fun _ _ hab => Nat.add_lt_add_right hab _, -1, by norm_num,
        fun a => abs_pos.mpr (neg a).ne, fun a => by rw [abs_of_neg (neg a), div_neg, div_self (neg a).ne]⟩
  obtain ⟨t, ht, ε, hε, nonzero, direction⟩ := sign
  have reciprocal : Tendsto (fun a => s (t a) / |C.transverse (t a)|) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp (unbounded.comp ht.tendsto_atTop)).congr fun a => ?_
    simp only [Function.comp_apply, inv_div]
  obtain ⟨c, hc, limit⟩ := C.transverse_limit high multiple positive t ht (s ∘ t)
    (fun a => |C.transverse (t a)|) (fun a => (pos (t a)).le) nonzero reciprocal hε hK
    (tendsto_const_nhds.congr fun a => (direction a).symm) (ht.tendsto_atTop.eventually bound)
  exact ⟨t, ht, c, hc, limit⟩

/-- If both the transverse coordinate and the even sum are negligible
relative to the inherited numerical floor, the physical scalar on the
actual independent Taylor line is negligible in that same floor.
Source: `05-elimination.tex:737–748,766–790,870–889`. -/
theorem prepared_center_negligible_of_negligible (C : PreparedCenterLine Q W j p l samples)
    (high : 1 < p) (multiple : ∀ e, 1 ≤ e → e ≤ p → e ∣ l) (positive : 0 < l)
    (δ : NumericalWidth) (smallW : PreparedNumericallyNegligible δ C.transverse)
    (smallH : PreparedNumericallyNegligible δ samples) :
    PreparedNumericallyNegligible δ (fun a => Q.value (W.point (C.clock a))) := by
  intro K
  let ρ := fun a => δ.value a ^ K
  let σ := fun a => δ.value a ^ (K + 1)
  have ρpos (a : ℕ) : 0 < ρ a := pow_pos (δ.positive a) _
  have σnonneg (a : ℕ) : 0 ≤ σ a := pow_nonneg (δ.positive a).le _
  have ratio : Tendsto (fun a => σ a / ρ a) atTop (𝓝 0) := by
    refine δ.tends_zero.congr fun a => ?_
    dsimp only [σ, ρ]
    rw [pow_succ, mul_comm, mul_div_cancel_right₀ _ (ρpos a).ne']
  have bounds : ∀ᶠ a in atTop, |samples a| ≤ 1 * σ a ^ (2 * l) := by
    simpa only [one_mul, σ, ← pow_mul] using smallH ((K + 1) * (2 * l))
  obtain ⟨M, onLine⟩ := C.bound
  obtain ⟨g, hg, top⟩ := C.top
  let f : PacketFormula 1 n m k := .base 0
  let ξ := Fin.castAdd k j
  have lower (e : ℕ) (he : e < p - 1) : Tendsto (fun a =>
      ambientJet (List.replicate e ξ) Q.value (C.center a) / ρ a ^ (p - e)) atTop (𝓝 0) := by
    refine VisibleCenter.smaller_scale (K := 1) (by omega) ρpos ?_ ratio
    filter_upwards [bounds] with a ha
    have onCenter := (le_abs_self (samples a)).trans ha
    rw [C.sample a] at onCenter
    exact f.derivative_le_of_center j (inputs := fun _ => Q.value) (scales := Q.scale)
      multiple positive e he _ (σnonneg a) le_rfl onCenter
  have read : Tendsto (fun a => ambientJet (List.replicate (p - 1) ξ) Q.value
      (coordinateLine ξ (C.center a) 1 (C.step a)) / ρ a) atTop (𝓝 0) := by
    refine (smallW.div_pow_tendsto_zero K).congr fun a => ?_
    rw [C.actual]
    rfl
  have limit := VisibleCenter.line_limit Q.value ξ high C.center C.step ρ
    (K := M) (γ := fun _ => 0) Q.core.realDomain Q.core.realDomain_open Q.analytic
    C.segment onLine C.gap C.small read hg top lower
  simp only [VisibleCenter.eval_polynomial, zero_mul, zero_div, Finset.sum_const_zero, zero_add,
    mul_zero, zero_pow (show p ≠ 0 by omega)] at limit
  have physical : Tendsto (fun a => Q.value (W.point (C.clock a)) / ρ a ^ p) atTop (𝓝 0) :=
    limit.congr fun a => by rw [C.actual]
  filter_upwards [physical.abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < 1 by norm_num))] with a hs
  rw [abs_div, abs_of_pos (pow_pos (ρpos a) p), div_lt_iff₀ (pow_pos (ρpos a) p), one_mul] at hs
  have power_le : ρ a ^ p ≤ ρ a := by
    have small : ρ a ≤ 1 := pow_le_one₀ (δ.positive a).le (δ.small a)
    calc
      ρ a ^ p ≤ ρ a ^ 1 := pow_le_pow_of_le_one (ρpos a).le small (by omega)
      _ = ρ a := pow_one _
  exact hs.le.trans power_le

/-- In the inherited-floor case the two negligible center inputs
exclude the visible branch. Source: `05-elimination.tex:866–875`. -/
theorem prepared_center_not_visible_of_negligible (C : PreparedCenterLine Q W j p l samples)
    (high : 1 < p) (multiple : ∀ e, 1 ≤ e → e ≤ p → e ∣ l) (positive : 0 < l)
    (δ : NumericalWidth) (smallW : PreparedNumericallyNegligible δ C.transverse)
    (smallH : PreparedNumericallyNegligible δ samples) :
    ¬ Visible δ (fun a => Q.value (W.point (C.clock a))) := by
  intro visible
  apply visible.not_negligible
  intro K
  simpa only [Real.norm_eq_abs] using prepared_center_negligible_of_negligible C high multiple positive δ smallW smallH K

/-- In the nonzero transverse case, negligibility of the even sum in
the transverse floor forces the normalized physical samples to have a
nonzero limit on the selected sign clock. Source: `05-elimination.tex:836–868`. -/
theorem prepared_center_negligible_transverse_limit (C : PreparedCenterLine Q W j p l samples)
    (high : 1 < p) (multiple : ∀ e, 1 ≤ e → e ≤ p → e ∣ l) (positive : 0 < l)
    (δ : NumericalWidth) (t : ℕ → ℕ) (strict : StrictMono t)
    (width : ∀ a, δ.value a = |C.transverse (t a)|)
    {ε : ℝ} (nonzero : ε ≠ 0)
    (sign : ∀ a, C.transverse (t a) / |C.transverse (t a)| = ε)
    (small : PreparedNumericallyNegligible δ (samples ∘ t)) :
    ∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun a => Q.value (W.point (C.clock (t a))) / δ.value a ^ p)
      atTop (𝓝 c) := by
  let σ : ℕ → ℝ := fun a => δ.value a ^ 2
  have ratio : Tendsto (fun a => σ a / δ.value a) atTop (𝓝 0) := by
    refine δ.tends_zero.congr fun a => ?_
    change δ.value a = δ.value a ^ 2 / δ.value a
    rw [pow_two, mul_div_cancel_right₀ _ (δ.positive a).ne']
  have bounds : ∀ᶠ a in atTop, |samples (t a)| ≤ 1 * σ a ^ (2 * l) := by
    simpa only [one_mul, σ, ← pow_mul, Function.comp_apply] using small (2 * (2 * l))
  have direction : Tendsto (fun a => C.transverse (t a) / δ.value a) atTop (𝓝 ε) := by
    refine tendsto_const_nhds.congr (fun a => ?_)
    rw [width a, sign a]
  exact C.transverse_limit high multiple positive t strict σ δ.value
    (fun a => pow_nonneg (δ.positive a).le _) δ.positive ratio nonzero le_rfl direction bounds

#print axioms PreparedNumericallyNegligible.div_pow_tendsto_zero
#print axioms prepared_visible_or_negligible
#print axioms prepared_negligible_ratio_of_visible_width
#print axioms prepared_center_transverse_ratio_split
#print axioms prepared_center_unbounded_transverse_limit
#print axioms prepared_center_negligible_of_negligible
#print axioms prepared_center_not_visible_of_negligible
#print axioms prepared_center_negligible_transverse_limit

end Hilbert16.CleanRoom.Route
