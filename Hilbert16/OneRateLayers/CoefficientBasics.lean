import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ProfileTaylorCoefficient
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFieldTaylor
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerLeftCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRightCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.NormalResidualDefs
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# Basic calculus of multi-index Taylor coefficients

Taylor coefficients at the origin are linear on functions analytic on a ball
about the origin. The fast-and-slow multi-index of a formal coefficient is the
fast index with the slow degree appended; retained indices form a down-set, and
the side weights read off the left or right charge of such an index.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators Topology

section Linear

variable {m : ℕ} {ρ : ℝ}

theorem multiTaylorCoefficient_add (hρ : 0 < ρ) {f g : ComplexSpace m → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 ρ)) (hg : AnalyticOnNhd ℂ g (Metric.ball 0 ρ))
    (α : Fin m → ℕ) :
    multiTaylorCoefficient (fun X => f X + g X) α =
      multiTaylorCoefficient f α + multiTaylorCoefficient g α := by
  unfold multiTaylorCoefficient
  have h := Hilbert16.AdditivePrimitives.complexProfileJet_add Metric.isOpen_ball hf hg
    ((List.finRange m).flatMap fun i => List.replicate (α i) i) 0 (Metric.mem_ball_self hρ)
  change complexProfileJet _ (f + g) 0 / _ = _
  rw [h, add_div]

theorem multiTaylorCoefficient_const_mul (hρ : 0 < ρ) {f : ComplexSpace m → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 ρ)) (c : ℂ) (α : Fin m → ℕ) :
    multiTaylorCoefficient (fun X => c * f X) α = c * multiTaylorCoefficient f α := by
  unfold multiTaylorCoefficient
  rw [Hilbert16.AdditivePrimitives.complexProfileJet_const_mul Metric.isOpen_ball hf c
    ((List.finRange m).flatMap fun i => List.replicate (α i) i) 0 (Metric.mem_ball_self hρ),
    mul_div_assoc]

theorem multiTaylorCoefficient_sub (hρ : 0 < ρ) {f g : ComplexSpace m → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 ρ)) (hg : AnalyticOnNhd ℂ g (Metric.ball 0 ρ))
    (α : Fin m → ℕ) :
    multiTaylorCoefficient (fun X => f X - g X) α =
      multiTaylorCoefficient f α - multiTaylorCoefficient g α := by
  have hg' : AnalyticOnNhd ℂ (fun X => (-1 : ℂ) * g X) (Metric.ball 0 ρ) :=
    fun X hX => analyticAt_const.mul (hg X hX)
  have h := multiTaylorCoefficient_add hρ hf hg' α
  rw [multiTaylorCoefficient_const_mul hρ hg] at h
  simp only [neg_one_mul, ← sub_eq_add_neg] at h
  rw [h]

theorem multiTaylorCoefficient_congr (hρ : 0 < ρ) {f g : ComplexSpace m → ℂ}
    (hfg : ∀ X, ‖X‖ < ρ → f X = g X) (α : Fin m → ℕ) :
    multiTaylorCoefficient f α = multiTaylorCoefficient g α := by
  unfold multiTaylorCoefficient
  rw [Hilbert16.AdditivePrimitives.complexProfileJet_congr Metric.isOpen_ball
    (fun X hX => hfg X (mem_ball_zero_iff.mp hX)) _ 0 (Metric.mem_ball_self hρ)]

end Linear

/-- The fast-and-slow index of a formal coefficient is determined by its fast
part and its last (slow) entry. -/
theorem layerFormalIndex_eq_self (S : LayerSpec) (a : Fin (layerFastDimension S + 1) → ℕ) :
    layerFormalIndex S (a (Fin.last _)) (fun i => a (Fin.castAdd 1 i)) = a := by
  funext i
  unfold layerFormalIndex
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp [Fin.append_left]
  · rw [Fin.append_right]
    congr 1
    ext; simp [Fin.natAdd, Fin.last]

theorem layerFormalIndex_castAdd (S : LayerSpec) (j : ℕ) (μ : LayerFastIndex S)
    (i : Fin (layerFastDimension S)) : layerFormalIndex S j μ (Fin.castAdd 1 i) = μ i := by
  simp [layerFormalIndex, Fin.append_left]

theorem layerFormalIndex_last (S : LayerSpec) (j : ℕ) (μ : LayerFastIndex S) :
    layerFormalIndex S j μ (Fin.last _) = j := by
  unfold layerFormalIndex
  have : Fin.last (layerFastDimension S) = Fin.natAdd (layerFastDimension S) (0 : Fin 1) := by
    ext; simp
  rw [this, Fin.append_right]

theorem layerLeftCharge_mono (S : LayerSpec) {ν μ : LayerFastIndex S} (h : ν ≤ μ) :
    layerLeftCharge S ν ≤ layerLeftCharge S μ :=
  Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (h _)

theorem layerRightCharge_mono (S : LayerSpec) {ν μ : LayerFastIndex S} (h : ν ≤ μ) :
    layerRightCharge S ν ≤ layerRightCharge S μ :=
  Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (h _)

/-- Retained fast indices form a down-set. -/
theorem chargeRetained_of_le (S : LayerSpec) (K : ℕ) {ν μ : LayerFastIndex S} (h : ν ≤ μ)
    (hμ : chargeRetained S K μ) : chargeRetained S K ν := by
  rcases hμ with hμ | hμ
  · exact Or.inl ((layerLeftCharge_mono S h).trans hμ)
  · exact Or.inr ((layerRightCharge_mono S h).trans hμ)

/-- Weights of the joint fast-and-slow variables reading off the left charge
(`left = true`) or the right charge (`left = false`) of a formal index; the
slow variable has weight zero. -/
def layerSideWeight (S : LayerSpec) (left : Bool) : Fin (layerFastDimension S + 1) → ℕ :=
  Fin.append (show Fin (layerFastDimension S) → ℕ from
    if left then Fin.append S.left.weight (fun _ : Fin S.right.count => 0)
    else Fin.append (fun _ : Fin S.left.count => 0) S.right.weight) (fun _ : Fin 1 => 0)

theorem sum_layerSideWeight_true (S : LayerSpec) (j : ℕ) (μ : LayerFastIndex S) :
    ∑ i, layerSideWeight S true i * layerFormalIndex S j μ i = layerLeftCharge S μ := by
  unfold layerSideWeight layerFormalIndex layerLeftCharge
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Finset.univ_unique, Finset.sum_singleton,
    mul_zero, add_zero, ite_true]
  have h := Fin.sum_univ_add (a := S.left.count) (b := S.right.count)
    (fun i => Fin.append S.left.weight (fun _ : Fin S.right.count => 0) i * μ i)
  simp only [Fin.append_left, Fin.append_right, zero_mul, Finset.sum_const_zero,
    add_zero] at h
  simp only [↓reduceIte, zero_mul, add_zero]
  exact h

theorem sum_layerSideWeight_false (S : LayerSpec) (j : ℕ) (μ : LayerFastIndex S) :
    ∑ i, layerSideWeight S false i * layerFormalIndex S j μ i = layerRightCharge S μ := by
  unfold layerSideWeight layerFormalIndex layerRightCharge
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Finset.univ_unique, Finset.sum_singleton,
    mul_zero, add_zero, Bool.false_eq_true, ite_false]
  have h := Fin.sum_univ_add (a := S.left.count) (b := S.right.count)
    (fun i => Fin.append (fun _ : Fin S.left.count => 0) S.right.weight i * μ i)
  simp only [Fin.append_left, Fin.append_right, zero_mul, Finset.sum_const_zero,
    zero_add] at h
  simp only [↓reduceIte, zero_mul, add_zero]
  exact h

/-- The Taylor coefficients of the rectified field are multi-index Taylor
coefficients of the field in the fast arguments and the state increment. -/
theorem layerFieldTaylor_eq {S : LayerSpec} (R : LayerRectification S)
    (x : OneRatePoint S.ordinaryDimension) :
    layerFieldTaylor R x = multiTaylorCoefficient (fun Y : ComplexSpace (layerFastDimension S + 1) =>
      R.field ((x.1, x.2.1 + Y (Fin.last _), x.2.2), fun i => Y (Fin.castAdd 1 i))) := by
  funext ν
  unfold layerFieldTaylor profileTaylorCoefficient multiTaylorCoefficient
  congr 2
  funext X
  congr 1
  funext i
  simp [Fin.append_right_nil]

end Hilbert16.OneRateLayers
