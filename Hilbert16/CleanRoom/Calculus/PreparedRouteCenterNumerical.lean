import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterLine
import Hilbert16.CleanRoom.CenterTerms
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Multiplicity
import Hilbert16.CleanRoom.TaylorScaling
import Hilbert16.CleanRoom.VisibleExit
import Hilbert16.EliminationCharts.SegmentTaylor
/-! # Exact numerical bounds on a selected physical derivative line -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {Q : RealPacketField Tag F n b} {W : PacketRegimeWitness Q.core}

/-- The Taylor interval reads a selected physical anchor and its
derivative center in the same independent coordinates.
Source: `05-elimination.tex:737–784,818–869`. -/
structure PreparedCenterLine (Q : RealPacketField Tag F n b) (W : PacketRegimeWitness Q.core)
    (j : Fin n) (p l : ℕ) (samples : ℕ → ℝ) where
  clock : ℕ → ℕ
  strict : StrictMono clock
  center : ℕ → Space (n + k)
  step : ℕ → ℝ
  actual : ∀ a, coordinateLine (Fin.castAdd k j) (center a) 1 (step a) = W.point (clock a)
  small : Tendsto step atTop (𝓝 0)
  segment : ∀ a, ∀ t ∈ uIcc (0 : ℝ) (step a),
    coordinateLine (Fin.castAdd k j) (center a) 1 t ∈ Q.core.realDomain
  bound : ∃ K : ℝ, ∀ᶠ a in atTop, ∀ t ∈ uIcc (0 : ℝ) (step a),
    |ambientJet (List.replicate (p + 1) (Fin.castAdd k j)) Q.value
      (coordinateLine (Fin.castAdd k j) (center a) 1 t)| ≤ K
  gap : ∀ a, ambientJet (List.replicate (p - 1) (Fin.castAdd k j)) Q.value (center a) = 0
  top : ∃ g : ℝ, g ≠ 0 ∧ Tendsto (fun a =>
    ambientJet (List.replicate p (Fin.castAdd k j)) Q.value (center a)) atTop (𝓝 g)
  sample : ∀ a, samples a =
    ((PacketFormula.base (0 : Fin 1) : PacketFormula 1 n m k).centerSum j p l (p - 1)).eval
      (fun _ => Q.value) Q.scale (center a)

namespace PreparedCenterLine

variable {j : Fin n} {p l : ℕ} {samples : ℕ → ℝ} (C : PreparedCenterLine Q W j p l samples)

def transverse (a : ℕ) : ℝ :=
  ambientJet (List.replicate (p - 1) (Fin.castAdd k j)) Q.value (W.point (C.clock a))

/-- If the lower center scale is negligible compared with the
transverse width, the physical value has a nonzero Taylor limit.
Source: `05-elimination.tex:750–769,818–869`. -/
theorem transverse_limit (high : 1 < p) (multiple : ∀ e, 1 ≤ e → e ≤ p → e ∣ l)
    (positive : 0 < l) (t : ℕ → ℕ) (ht : StrictMono t) (σ ρ : ℕ → ℝ)
    (nonneg : ∀ a, 0 ≤ σ a) (pos : ∀ a, 0 < ρ a)
    (ratio : Tendsto (fun a => σ a / ρ a) atTop (𝓝 0)) {u K : ℝ} (hu : u ≠ 0) (hK : 1 ≤ K)
    (direction : Tendsto (fun a => C.transverse (t a) / ρ a) atTop (𝓝 u))
    (bounds : ∀ᶠ a in atTop, |samples (t a)| ≤ K * σ a ^ (2 * l)) :
    ∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun a => Q.value (W.point (C.clock (t a))) / ρ a ^ p) atTop (𝓝 c) := by
  obtain ⟨M, onLine⟩ := C.bound
  obtain ⟨g, hg, top⟩ := C.top
  let f : PacketFormula 1 n m k := .base 0
  have lower (e : ℕ) (he : e < p - 1) : Tendsto (fun a =>
      ambientJet (List.replicate e (Fin.castAdd k j)) Q.value (C.center (t a)) / ρ a ^ (p - e))
      atTop (𝓝 0) := by
    refine VisibleCenter.smaller_scale (K := K) (by omega) pos ?_ ratio
    filter_upwards [bounds] with a ha
    have onCenter := (le_abs_self (samples (t a))).trans ha
    rw [C.sample (t a)] at onCenter
    exact f.derivative_le_of_center j (inputs := fun _ => Q.value) (scales := Q.scale)
      multiple positive e he _ (nonneg a) hK onCenter
  have read : Tendsto (fun a => ambientJet (List.replicate (p - 1) (Fin.castAdd k j)) Q.value
      (coordinateLine (Fin.castAdd k j) (C.center (t a)) 1 (C.step (t a))) / ρ a) atTop (𝓝 u) := by
    exact direction.congr fun a => by rw [C.actual]; rfl
  have limit := VisibleCenter.line_limit Q.value (Fin.castAdd k j) high (C.center ∘ t) (C.step ∘ t) ρ
    (K := M) (γ := fun _ => 0) Q.core.realDomain Q.core.realDomain_open Q.analytic
    (fun a => C.segment (t a)) (ht.tendsto_atTop.eventually onLine)
    (fun a => C.gap (t a)) (C.small.comp ht.tendsto_atTop) read hg (top.comp ht.tendsto_atTop) lower
  simp only [VisibleCenter.eval_polynomial, zero_mul, zero_div, Finset.sum_const_zero, zero_add] at limit
  refine ⟨g * (g⁻¹ * u) ^ p / (p.factorial : ℝ),
    div_ne_zero (mul_ne_zero hg (pow_ne_zero _ (mul_ne_zero (inv_ne_zero hg) hu)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), ?_⟩
  exact limit.congr fun a => by simp only [Function.comp_apply, C.actual]

private theorem signed_ratio_selection (w : ℕ → ℝ) (nonzero : ∀ a, w a ≠ 0) :
    ∃ (s : ℕ → ℕ), StrictMono s ∧ ∃ c : ℝ, c ≠ 0 ∧ ∀ a, w (s a) / |w (s a)| = c := by
  by_cases positive : ∃ᶠ a in atTop, 0 < w a
  · obtain ⟨s, hs, pos⟩ := extraction_of_frequently_atTop positive
    exact ⟨s, hs, 1, one_ne_zero, fun a => by rw [abs_of_pos (pos a), div_self (nonzero _)]⟩
  · have negative : ∀ᶠ a in atTop, w a < 0 := by
      filter_upwards [not_frequently.mp positive] with a ha
      exact lt_of_le_of_ne (le_of_not_gt ha) (nonzero a)
    obtain ⟨N, negative⟩ := eventually_atTop.mp negative
    let s (a : ℕ) := a + N
    refine ⟨s, fun _ _ h => Nat.add_lt_add_right h _, -1, by norm_num, fun a => ?_⟩
    rw [abs_of_neg (negative _ (Nat.le_add_left _ _)), div_neg, div_self (nonzero _)]

/-- Along exact zeros and nonzero transverse hits the even sum pays
a cofinal lower numerical bound before the visible center is selected.
Source: `05-elimination.tex:737–784,818–869`. -/
theorem exact_center_power_frequently (high : 1 < p) (multiple : ∀ e, 1 ≤ e → e ≤ p → e ∣ l)
    (positive : 0 < l) (zeros : ∀ a, Q.value (W.point a) = 0) (nonzero : ∀ a, C.transverse a ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∃ᶠ a in atTop, |C.transverse a| ^ (2 * l) ≤ K * |samples a| := by
  by_contra absent
  let w (a : ℕ) := |C.transverse a|
  have wp (a : ℕ) : 0 < w a := abs_pos.mpr (nonzero a)
  let q (a : ℕ) := |samples a| / w a ^ (2 * l)
  have qnonneg (a : ℕ) : 0 ≤ q a := div_nonneg (abs_nonneg _) (pow_nonneg (wp a).le _)
  have tends : Tendsto q atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have inverse : 0 < ε⁻¹ := inv_pos.mpr hε
    have no : ∀ᶠ a in atTop, ¬ w a ^ (2 * l) ≤ ε⁻¹ * |samples a| :=
      not_frequently.mp (fun h => absent ⟨ε⁻¹, inverse, h⟩)
    filter_upwards [no] with a strict
    have small : |samples a| * ε⁻¹ < w a ^ (2 * l) := by
      rw [mul_comm]
      exact lt_of_not_ge strict
    have bound : |samples a| < w a ^ (2 * l) * ε := by
      have scaled := mul_lt_mul_of_pos_right small hε
      rwa [mul_assoc, inv_mul_cancel₀ hε.ne', mul_one] at scaled
    have lt : q a < ε := (div_lt_iff₀ (pow_pos (wp a) _)).mpr (by simpa only [mul_comm] using bound)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (qnonneg a)]
  let α : ℝ := 1 / (2 * (l : ℝ))
  have αpos : 0 < α := by dsimp [α]; positivity
  let σ (a : ℕ) := q a ^ α * w a
  have scale (a : ℕ) : 0 ≤ σ a := mul_nonneg (Real.rpow_nonneg (qnonneg a) _) (wp a).le
  have ratio : Tendsto (fun a => σ a / w a) atTop (𝓝 0) := by
    have limit := (Real.continuousAt_rpow_const 0 α (Or.inr αpos.le)).tendsto.comp tends
    rw [Real.zero_rpow αpos.ne'] at limit
    exact limit.congr (fun a => (mul_div_cancel_right₀ (q a ^ α) (wp a).ne').symm)
  have power (a : ℕ) : (q a ^ α) ^ (2 * l) = q a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (qnonneg a)]
    push_cast
    rw [show α * (2 * (l : ℝ)) = 1 from div_mul_cancel₀ _ (by positivity), Real.rpow_one]
  have pay (a : ℕ) : |samples a| ≤ 1 * σ a ^ (2 * l) := by
    change |samples a| ≤ 1 * (q a ^ α * w a) ^ (2 * l)
    rw [one_mul, mul_pow, power]
    exact (div_mul_cancel₀ _ (pow_pos (wp a) _).ne').ge
  obtain ⟨t, ht, u, hu, sign⟩ := signed_ratio_selection C.transverse nonzero
  have read : Tendsto (fun a => C.transverse (t a) / w (t a)) atTop (𝓝 u) :=
    tendsto_const_nhds.congr (fun a => (sign a).symm)
  obtain ⟨c, hc, limit⟩ :=
    C.transverse_limit high multiple positive t ht (σ ∘ t) (w ∘ t) (fun a => scale (t a))
      (fun a => wp (t a)) (ratio.comp ht.tendsto_atTop) hu le_rfl read
      (Eventually.of_forall fun a => pay (t a))
  obtain ⟨a, hn⟩ := (limit.eventually_ne hc).exists
  exact hn (by rw [zeros, zero_div])

#print axioms transverse_limit
#print axioms exact_center_power_frequently

end PreparedCenterLine

end Hilbert16.CleanRoom
