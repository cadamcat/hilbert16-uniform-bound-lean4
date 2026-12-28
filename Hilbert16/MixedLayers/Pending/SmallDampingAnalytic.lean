import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallNormalDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:691–705,737–753`.

The product room is open by N.room_open. Its m-th summand is N.analytic composed with the second projection, times the m-th power of the first. N.bounded gives the common nonnegative coefficient bound C=tsum majorant. Dominate by C*(1/2)^m, apply hNormal, and sum the geometric majorant to2C. Constants: fixed slow-exponential radius1/2, unchanged ordinary room; hNormal is explicit, so the proof need not import a pending normal-series theorem. -/
theorem mixedSmall_dampingSeries_analytic_bound {S : MixedSpec} (G : MixedTreeCoefficients S)
    (lamRoom : ℝ) (N : MixedSmallNormalCoefficients G lamRoom)
    (hNormal : ∀ (U : Set (ℂ × MixedCoefficientPoint S)) (hU : IsOpen U)
      (f : ℕ → (ℂ × MixedCoefficientPoint S) → ℂ) (v : ℕ → ℝ), Summable v →
      (∀ m, 0 ≤ v m) → (∀ m, AnalyticOnNhd ℂ (f m) U) →
      (∀ m y, y ∈ U → ‖f m y‖ ≤ v m) →
      AnalyticOnNhd ℂ (fun y => ∑' m : ℕ, f m y) U ∧
        ∀ y ∈ U, ‖∑' m : ℕ, f m y‖ ≤ ∑' m : ℕ, v m) :
    IsOpen (mixedSmallDampingRoom G lamRoom) ∧ ∀ ν : ℝ, 0 ≤ ν → ∀ l e,
      AnalyticOnNhd ℂ (mixedSmallDampingSeries S ν l e) (mixedSmallDampingRoom G lamRoom) ∧
        ∀ y ∈ mixedSmallDampingRoom G lamRoom,
        ‖mixedSmallDampingSeries S ν l e y‖ ≤ 2 * ∑' T : OrderedMixedTree S,
          mixedSmallSeparatedMajorant G ν e T := by
  have hroom_eq : mixedSmallDampingRoom G lamRoom =
      Metric.ball (0 : ℂ) (1 / 2 : ℝ) ×ˢ mixedSmallCoefficientRoom G lamRoom := by
    ext y
    simp [mixedSmallDampingRoom, Metric.mem_ball, dist_zero_right]
  have hroom : IsOpen (mixedSmallDampingRoom G lamRoom) := by
    rw [hroom_eq]
    exact Metric.isOpen_ball.prod N.room_open
  refine ⟨hroom, ?_⟩
  intro ν hν l e
  let C : ℝ := ∑' T : OrderedMixedTree S, mixedSmallSeparatedMajorant G ν e T
  let f : ℕ → (ℂ × MixedCoefficientPoint S) → ℂ := fun m y =>
    mixedTreeSeparatedSum (S := S) 0 ν (mixedSmallSlopeIndex S ν m) l e y.2 * y.1 ^ m
  let v : ℕ → ℝ := fun m => C * (1 / 2 : ℝ) ^ m
  have hC : 0 ≤ C := by
    dsimp [C]
    exact tsum_nonneg (N.majorant_nonnegative ν e)
  have hv : Summable v := by
    simpa [v] using (summable_geometric_two.mul_left C)
  have hv0 : ∀ m, 0 ≤ v m := by
    intro m
    dsimp [v]
    exact mul_nonneg hC (by positivity)
  have hf : ∀ m, AnalyticOnNhd ℂ (f m) (mixedSmallDampingRoom G lamRoom) := by
    intro m y hy
    have hcoef : AnalyticOnNhd ℂ
        (fun z : ℂ × MixedCoefficientPoint S =>
          mixedTreeSeparatedSum (S := S) 0 ν (mixedSmallSlopeIndex S ν m) l e z.2)
        (mixedSmallDampingRoom G lamRoom) := by
      exact (N.analytic ν hν (mixedSmallSlopeIndex S ν m) l e).comp
        ((ContinuousLinearMap.snd ℂ ℂ (MixedCoefficientPoint S)).analyticOnNhd
          (mixedSmallDampingRoom G lamRoom)) (fun z hz => hz.2)
    have hfst : AnalyticOnNhd ℂ
        (fun z : ℂ × MixedCoefficientPoint S => z.1) (mixedSmallDampingRoom G lamRoom) :=
      (ContinuousLinearMap.fst ℂ ℂ (MixedCoefficientPoint S)).analyticOnNhd
        (mixedSmallDampingRoom G lamRoom)
    exact (hcoef.mul (hfst.pow m)) y hy
  have hbound : ∀ m y, y ∈ mixedSmallDampingRoom G lamRoom → ‖f m y‖ ≤ v m := by
    intro m y hy
    rcases hy with ⟨hy₁, hy₂⟩
    have hcoef := N.bounded ν hν (mixedSmallSlopeIndex S ν m) l e y.2 hy₂
    have hcoef' :
        ‖mixedTreeSeparatedSum (S := S) 0 ν (mixedSmallSlopeIndex S ν m) l e y.2‖ ≤ C := by
      simpa [C] using hcoef
    have hy₁lt : ‖y.1‖ < (1 / 2 : ℝ) := by
      simpa only [Metric.mem_ball, dist_zero_right] using hy₁
    have hy₁' : ‖y.1‖ ≤ (1 / 2 : ℝ) := le_of_lt hy₁lt
    have hpow : ‖y.1 ^ m‖ ≤ (1 / 2 : ℝ) ^ m := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hy₁' m
    calc
      ‖f m y‖ =
          ‖mixedTreeSeparatedSum (S := S) 0 ν (mixedSmallSlopeIndex S ν m) l e y.2‖ *
            ‖y.1 ^ m‖ := by simp [f]
      _ ≤ C * (1 / 2 : ℝ) ^ m :=
        mul_le_mul hcoef' hpow (by positivity) hC
      _ = v m := by rfl
  have hsum := hNormal (mixedSmallDampingRoom G lamRoom) hroom f v hv hv0 hf hbound
  have hsum_analytic :
      AnalyticOnNhd ℂ (mixedSmallDampingSeries S ν l e)
        (mixedSmallDampingRoom G lamRoom) := by
    change AnalyticOnNhd ℂ
      (fun y : ℂ × MixedCoefficientPoint S =>
        ∑' m : ℕ,
          mixedTreeSeparatedSum (S := S) 0 ν (mixedSmallSlopeIndex S ν m) l e y.2 * y.1 ^ m)
      (mixedSmallDampingRoom G lamRoom)
    exact hsum.1
  have hgeom : (∑' m : ℕ, v m) = 2 * C := by
    rw [tsum_mul_left, tsum_geometric_two]
    ring
  refine ⟨hsum_analytic, ?_⟩
  intro y hy
  calc
    ‖mixedSmallDampingSeries S ν l e y‖ ≤ ∑' m : ℕ, v m := by
      simpa [f, mixedSmallDampingSeries] using hsum.2 y hy
    _ = 2 * ∑' T : OrderedMixedTree S, mixedSmallSeparatedMajorant G ν e T := by
      simpa [C] using hgeom

end Hilbert16.MixedLayers
