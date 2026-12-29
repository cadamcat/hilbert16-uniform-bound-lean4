import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.CleanRoom.Tools.OrdinaryRegularTaylorBound
import Hilbert16.Blueprint.Elimination.Normalization.TendstoRegimeValue
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Mathlib.Algebra.Polynomial.FieldDivision
import Hilbert16.CleanRoom.Calculus.PreparedRouteChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteLeadingFromReading
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalFromFormation
import Hilbert16.CleanRoom.Tools.PhysicalCurveDirections
import Hilbert16.CleanRoom.CenterLine
/-! # The uniform bound of the fitted ordinary quotient -/

noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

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

end Hilbert16.CleanRoom.Route
