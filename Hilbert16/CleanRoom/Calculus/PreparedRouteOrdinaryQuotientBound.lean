import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRoutePhysicalTaylor
import Hilbert16.CleanRoom.CenterLine
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Tools.OrdinaryRegularTaylorBound
import Hilbert16.EliminationCharts.SegmentTaylor
/-! # The uniform bound of the fitted ordinary quotient -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

/-- Bounds for all convergent ordinary variations along cofinal
subsequences give a fixed ordinary ball at the selected free inputs.
The numerical bound is fixed before the variations are tested.
Source: `04-calculus.tex:197–205,561–586,607–652`; `05-elimination.tex:741–772`. -/
theorem boundedNear_of_frozen_tests {n k : ℕ} {b : Space n} (anchors : ℕ → Space (n+k))
    (f : Space (n+k) → ℝ) (M : ℝ) (hM : 0 < M)
    (test : ∀ (s : ℕ → ℕ) (_ : StrictMono s) (t : ℕ → Space n),
      Tendsto t atTop (𝓝 b) → ∀ᶠ a in atTop,
        |f (Fin.append (t a) (packetFreeInput (anchors (s a))))| ≤ M) :
    BoundedNear anchors b f := by
  classical
  by_contra absent
  have bad (a : ℕ) : ∃ q ≥ a, ∃ t ∈ ball b (1 / ((a : ℝ) + 1)),
      ¬ |f (Fin.append t (packetFreeInput (anchors q)))| ≤ M := by
    by_contra none
    apply absent
    refine ⟨1 / ((a : ℝ) + 1), M, by positivity, hM, ?_⟩
    filter_upwards [eventually_ge_atTop a] with q hq t ht
    exact of_not_not fun h => none ⟨q, hq, t, ht, h⟩
  choose q hq t ht misses using bad
  have diverges : Tendsto q atTop atTop := tendsto_atTop_mono hq tendsto_id
  obtain ⟨v, hv, strict⟩ := strictMono_subseq_of_tendsto_atTop diverges
  have limit : Tendsto t atTop (𝓝 b) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun a => (mem_ball.mp (ht a)).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨a, holds⟩ := (test (q ∘ v) strict (t ∘ v) (limit.comp hv.tendsto_atTop)).exists
  exact misses (v a) holds

/-- The selected power-small replay error transports the uniform
one-dimensional Taylor bound from the original center line to the
actual physical variation. The constant is independent of the width
and of the ordinary inputs used in the test.
Source: `05-elimination.tex:741–772`. -/
theorem prepared_regular_quotient_bound {D : ℕ} (G : Space D → ℝ) (ξ : Fin D)
    (room : Set (Space D)) (op : IsOpen room) (analytic : AnalyticOnNhd ℝ G room)
    (p accuracy : ℕ) (high : 1 < p) (large : p < accuracy)
    (B K α : ℝ) (hB : 0 ≤ B) (hK : 0 < K) (hα : 0 < α)
    (x y : Space D) (h σ : ℝ) (hσ : 0 < σ) (smallσ : σ ≤ 1) :
    let xLine := coordinateLine ξ x 1
    let F₀ := ambientJet (List.replicate (p-1) ξ) G
    (∀ t ∈ uIcc (0 : ℝ) h, xLine t ∈ room) →
    F₀ x = 0 →
    α ≤ |ambientJet (List.replicate p ξ) G x| →
    |F₀ y| ≤ B * σ →
    K * |h| ≤ α / 2 →
    (∀ q < p-1, |ambientJet (List.replicate q ξ) G x| ≤ K * σ ^ (p-q)) →
    (∀ q, p ≤ q → q ≤ p+1 → ∀ t ∈ uIcc (0 : ℝ) h,
      |ambientJet (List.replicate q ξ) G (xLine t)| ≤ K) →
    |G y - G (xLine h)| ≤ K * σ ^ accuracy →
    |F₀ y - F₀ (xLine h)| ≤ K * σ ^ accuracy →
    |G y / σ ^ p| ≤ K * (∑ q ∈ Finset.range (p+1), (2*(B+K)/α)^q) + K := by
  dsimp only
  intro segment gap top size near lower higher valueError derivativeError
  let line := coordinateLine ξ x 1
  let f := G ∘ line
  let F₀ := ambientJet (List.replicate (p-1) ξ) G
  have lineAn (t : ℝ) : AnalyticAt ℝ line t := by unfold line coordinateLine; fun_prop
  have lineOpen : IsOpen (line ⁻¹' room) := op.preimage
    (continuous_iff_continuousAt.mpr fun t => (lineAn t).continuousAt)
  have fAn : AnalyticOnNhd ℝ f (line ⁻¹' room) :=
    fun t ht => (analytic _ ht).comp (lineAn t)
  have der (q : ℕ) (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) h) :
      iteratedDeriv q f t = ambientJet (List.replicate q ξ) G (line t) :=
    VisibleCenter.line_derivative G ξ x t q (analytic _ (segment t ht))
  have der0 (q : ℕ) : iteratedDeriv q f 0 = ambientJet (List.replicate q ξ) G x := by
    rw [der q 0 left_mem_uIcc]
    simp [line, coordinateLine]
  have powers (q : ℕ) (hq : q ≤ accuracy) : σ ^ accuracy ≤ σ ^ q :=
    pow_le_pow_of_le_one hσ.le smallσ hq
  have front : |iteratedDeriv (p-1) f h| ≤ (B+K) * σ := by
    rw [der _ h right_mem_uIcc]
    change |F₀ (line h)| ≤ _
    calc
      _ ≤ |F₀ y| + |F₀ y - F₀ (line h)| := by
        simpa only [abs_sub_comm, sub_zero, add_comm] using abs_sub_le (F₀ (line h)) (F₀ y) 0
      _ ≤ B*σ + K*σ^accuracy := add_le_add size derivativeError
      _ ≤ (B+K)*σ := by
        rw [add_mul]
        exact add_le_add_right (mul_le_mul_of_nonneg_left
          (by simpa only [pow_one] using powers 1 (by omega)) hK.le) _
  have bound := VisibleCenter.normalized_regular_taylor_bound lineOpen fAn p high hσ
    (add_nonneg hB hK.le) hK hα segment ((der0 _).trans gap)
    (by rwa [der0]) front (by simpa only [sub_zero] using near)
    (fun q hq => by rw [der0]; exact lower q hq)
    (fun t ht => by rw [der p t ht]; exact higher p le_rfl (by omega) t ht)
    (fun t ht => by rw [der (p+1) t ht]; exact higher (p+1) (by omega) le_rfl t ht)
  have changeBound : |(G y - G (line h)) / σ^p| ≤ K := by
    rw [abs_div, abs_of_pos (pow_pos hσ _), div_le_iff₀ (pow_pos hσ _)]
    exact valueError.trans (mul_le_mul_of_nonneg_left (powers p large.le) hK.le)
  calc
    |G y / σ^p| = |G (line h) / σ^p + (G y - G (line h)) / σ^p| := by rw [← add_div]; ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add bound changeBound)

#print axioms boundedNear_of_frozen_tests
#print axioms prepared_regular_quotient_bound

end Hilbert16.CleanRoom.Route
