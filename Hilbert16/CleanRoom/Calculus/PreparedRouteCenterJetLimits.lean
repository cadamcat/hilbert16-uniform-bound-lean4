import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterSurvival
import Hilbert16.CleanRoom.CenterTerms
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Multiplicity
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Tools.BoundedJetLimits
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
/-! # The finite coefficient limits on the selected center line -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PreparedCenterLine

open Filter Set Metric Polynomial Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {Q : RealPacketField Tag F n b} {W : PacketRegimeWitness Q.core}
  {j : Fin n} {p l : ℕ} {samples : ℕ → ℝ} (C : PreparedCenterLine Q W j p l samples)

/-- The nonzero lower unit bounds the normalized finite coefficient
vector on the selected center line. Extract its limit on one clock and
use the exact divided even sum to keep at least one coefficient.
Source: `05-elimination.tex:737–759,773–790`. -/
theorem selected_normalized_coefficients (multiple : ∀ e, 1 ≤ e → e ≤ p → e ∣ l)
    (positive : 0 < l) (t : ℕ → ℕ) (σ : ℕ → ℝ)
    (pos : ∀ a, 0 < σ a) {unit : ℝ} (nonzero : unit ≠ 0)
    (normalized : Tendsto (fun a => samples (t a) / σ a ^ (2*l)) atTop (𝓝 unit)) :
    ∃ (s : ℕ → ℕ) (_ : StrictMono s) (γ : ℕ → ℝ),
      (∃ i < p-1, γ i ≠ 0) ∧
      ∀ i < p-1, Tendsto (fun a => ambientJet (List.replicate i (Fin.castAdd k j)) Q.value
        (C.center (t (s a))) / σ (s a) ^ (p-i)) atTop (𝓝 (γ i)) := by
  let f : PacketFormula 1 n m k := .base 0
  let c (i a : ℕ) := ambientJet (List.replicate i (Fin.castAdd k j)) Q.value (C.center (t a))
  let ν (a : ℕ) (i : Fin (p-1)) := c i a / σ a ^ (p-i.val)
  let K := |unit| + 1
  have K₁ : 1 ≤ K := le_add_of_nonneg_left (abs_nonneg unit)
  have normBound : ∀ᶠ a in atTop, |samples (t a)| ≤ K * σ a ^ (2*l) := by
    filter_upwards [normalized.abs.eventually (gt_mem_nhds (lt_add_one (|unit|)))] with a ha
    rw [abs_div, abs_of_pos (pow_pos (pos a) _)] at ha
    exact ((div_lt_iff₀ (pow_pos (pos a) _)).mp ha).le
  have coeffBound : ∀ᶠ a in atTop, ∀ i : Fin (p-1), ‖ν a i‖ ≤ K := by
    filter_upwards [normBound] with a ha i
    have onCenter := (le_abs_self (samples (t a))).trans ha
    rw [C.sample (t a)] at onCenter
    have estimate := f.derivative_le_of_center j (inputs := fun _ => Q.value) (scales := Q.scale)
      multiple positive i.val i.isLt _ (pos a).le K₁ onCenter
    change |c i a| ≤ K * σ a ^ (p-i.val) at estimate
    rw [Real.norm_eq_abs, show ν a i = c i a / σ a ^ (p-i.val) from rfl, abs_div,
      abs_of_pos (pow_pos (pos a) _)]
    exact (div_le_iff₀ (pow_pos (pos a) _)).mpr estimate
  obtain ⟨N, tail⟩ := eventually_atTop.mp coeffBound
  let skip (a : ℕ) := a + N
  have skipStrict : StrictMono skip := fun _ _ h => Nat.add_lt_add_right h _
  let box := Set.pi Set.univ (fun _ : Fin (p-1) => closedBall (0 : ℝ) K)
  have compact : IsCompact box := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have inside (a : ℕ) : ν (skip a) ∈ box := by
    intro i _
    rw [mem_closedBall, dist_zero_right]
    exact tail _ (Nat.le_add_left _ _) i
  obtain ⟨γ₀, _, pick, pickStrict, limits⟩ := compact.tendsto_subseq inside
  let s := skip ∘ pick
  have hs : StrictMono s := skipStrict.comp pickStrict
  let γ (i : ℕ) := if h : i < p-1 then γ₀ ⟨i, h⟩ else 0
  have lower (i : ℕ) (hi : i < p-1) : Tendsto (fun a => c i (s a) /
      σ (s a) ^ (p-i)) atTop (𝓝 (γ i)) := by
    simpa [s, ν, γ, hi, Function.comp_apply] using
      (tendsto_pi_nhds.mp limits ⟨i, hi⟩)
  have sum : ∀ a, samples (t (s a)) =
      ∑ i ∈ Finset.range (p-1), c i (s a) ^ (2 * (l / (p-i))) := by
    intro a
    rw [C.sample, eval_centerSum]
    simp only [c, eval_iterate_deriv, PacketFormula.eval]
  have survives := Route.prepared_center_surviving_coefficient p l positive multiple
    (σ ∘ s) (samples ∘ t ∘ s) (fun i a => c i (s a)) γ
    (Eventually.of_forall sum) lower (normalized.comp hs.tendsto_atTop) nonzero
  exact ⟨s, hs, γ, survives, lower⟩

/-- The top jet shares its limit at the center and at the exact
physical hit, by the next derivative bound along that interval.
Source: `05-elimination.tex:741–772`. -/
theorem top_jet_at_hits {g : ℝ} (top : Tendsto (fun a =>
    ambientJet (List.replicate p (Fin.castAdd k j)) Q.value (C.center a)) atTop (𝓝 g)) :
    Tendsto (fun a => ambientJet (List.replicate p (Fin.castAdd k j)) Q.value
      (W.point (C.clock a))) atTop (𝓝 g) := by
  let z := Fin.castAdd k j
  let f := ambientJet (List.replicate p z) Q.value
  let line (a : ℕ) := coordinateLine z (C.center a) 1
  let G (a : ℕ) := f ∘ line a
  obtain ⟨K, bound⟩ := C.bound
  have compare : Tendsto (fun a => G a (C.step a) - G a 0) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using C.small.abs.const_mul K)
    filter_upwards [bound] with a ha
    have diff (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) (C.step a)) : DifferentiableAt ℝ (G a) t := by
      have an : AnalyticAt ℝ f (line a t) := analyticAt_ambientJet (Q.analytic _ (C.segment a t ht)) _
      have straight : AnalyticAt ℝ (line a) t := by unfold line coordinateLine; fun_prop
      exact (an.comp straight).differentiableAt
    have speed (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) (C.step a)) : ‖deriv (G a) t‖ ≤ K := by
      have an : AnalyticAt ℝ f (line a t) := analyticAt_ambientJet (Q.analytic _ (C.segment a t ht)) _
      let v : Space (n+k) := Pi.single z 1
      have lineEq : line a = fun s : ℝ => C.center a + s • v := by
        funext s
        simp only [line, coordinateLine, v, one_smul]
      have straight : HasDerivAt (line a) v t := by
        rw [lineEq]
        simpa only [one_smul] using
          ((hasDerivAt_id' t).smul_const v).const_add (C.center a)
      have composite := an.differentiableAt.hasFDerivAt.comp_hasDerivAt t straight
      have same : deriv (G a) t = ambientJet (List.replicate (p+1) z) Q.value (line a t) := by
        rw [List.replicate_succ]
        change deriv (G a) t = fderiv ℝ f (line a t) v
        exact composite.deriv
      rw [same, Real.norm_eq_abs]
      exact ha t ht
    have estimate := (convex_uIcc (0 : ℝ) (C.step a)).norm_image_sub_le_of_norm_deriv_le
      diff speed left_mem_uIcc right_mem_uIcc
    simpa only [Real.norm_eq_abs, sub_zero] using estimate
  have joined := compare.add top
  rw [zero_add] at joined
  refine joined.congr fun a => ?_
  have start : line a 0 = C.center a := by simp [line, coordinateLine]
  change G a (C.step a) - G a 0 + f (C.center a) = f (W.point (C.clock a))
  rw [← start, show f (line a 0) = G a 0 from rfl, sub_add_cancel]
  exact congrArg f (C.actual a)

/-- The finite polynomial jets on the original physical hits are read
from the selected lower unit, its center line, and its transverse ratio.
Source: `05-elimination.tex:741–802`. -/
theorem selected_physical_jet_limits (high : 1 < p) (multiple : ∀ e, 1 ≤ e → e ≤ p → e ∣ l)
    (positive : 0 < l) (t : ℕ → ℕ) (ht : StrictMono t) (σ : ℕ → ℝ)
    (pos : ∀ a, 0 < σ a) {unit u : ℝ} (nonzero : unit ≠ 0)
    (normalized : Tendsto (fun a => samples (t a) / σ a ^ (2*l)) atTop (𝓝 unit))
    (ratio : Tendsto (fun a => C.transverse (t a) / σ a) atTop (𝓝 u)) :
    ∃ (s : ℕ → ℕ) (_ : StrictMono s) (top : ℝ) (γ : ℕ → ℝ),
      top ≠ 0 ∧ (∃ i < p-1, γ i ≠ 0) ∧
      (Tendsto (fun a => ambientJet (List.replicate p (Fin.castAdd k j)) Q.value
        (W.point (C.clock (t (s a))))) atTop (𝓝 top)) ∧
      ∀ q < p, Tendsto (fun a => (top⁻¹)^q * ambientJet (List.replicate q (Fin.castAdd k j)) Q.value
        (W.point (C.clock (t (s a)))) / σ (s a) ^ (p-q)) atTop
        (𝓝 (((Polynomial.derivative^[q]) (VisibleCenter.polynomial p top top⁻¹ γ)).eval u)) := by
  obtain ⟨s, hs, γ, survives, lower⟩ := C.selected_normalized_coefficients
    multiple positive t σ pos nonzero normalized
  obtain ⟨top, topNZ, topLimit⟩ := C.top
  let clock := t ∘ s
  have grows := ht.comp hs
  have topOn := topLimit.comp grows.tendsto_atTop
  obtain ⟨K, bound⟩ := C.bound
  have input : Tendsto (fun a => ambientJet (List.replicate (p-1) (Fin.castAdd k j)) Q.value
      (coordinateLine (Fin.castAdd k j) (C.center (clock a)) 1 (C.step (clock a))) / σ (s a))
        atTop (𝓝 u) :=
    (ratio.comp hs.tendsto_atTop).congr fun a => by rw [C.actual]; rfl
  refine ⟨s, hs, top, γ, topNZ, survives, (C.top_jet_at_hits topLimit).comp grows.tendsto_atTop, ?_⟩
  intro q hq
  have lim := VisibleCenter.line_jet_limit Q.value (Fin.castAdd k j) high hq (C.center ∘ clock)
    (C.step ∘ clock) (σ ∘ s) (K := K) Q.core.realDomain Q.core.realDomain_open Q.analytic
    (fun a => C.segment (clock a)) (grows.tendsto_atTop.eventually bound)
    (fun a => C.gap (clock a)) (C.small.comp grows.tendsto_atTop) input topNZ topOn lower
  exact lim.congr fun a => by simp only [clock, Function.comp_apply, C.actual]

#print axioms selected_normalized_coefficients
#print axioms top_jet_at_hits
#print axioms selected_physical_jet_limits

end Hilbert16.CleanRoom.PreparedCenterLine
