import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDispersal
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers.ProportionalFieldsLaterBound

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}

/- Expand `mixedTheta` at equal ordinary coordinates and distribute subtraction over the sum.
Each ratio term is bounded by `|mixedRatioCoeff A l| * H`; the clock term is bounded by `K₀ * H`.
Apply the triangle inequality and `Finset.sum_le_sum`, then factor out `H`.
Source: `08-mixed.tex:100–208,1239–1246`.
The same calculation occurs inside `mixedValue_smallTaylorCoeff_bound`. -/
theorem theta_motion_same_ordinary (Y : MixedChartData A E) (P : ℕ)
    (y₀ y : (Fin (P + m + 2) → ℂ) × ComplexSpace n) {H K₀ : ℝ}
    (hK₀ : 0 ≤ K₀) (hy : y.2 = y₀.2)
    (hclock : ‖(Y.clock 0).value y₀.2‖ ≤ K₀)
    (hslots : ∀ t, ‖y.1 t - y₀.1 t‖ ≤ H) :
    ‖mixedTheta Y P y - mixedTheta Y P y₀‖ ≤
      ((∑ l : Fin m, |mixedRatioCoeff A l|) + K₀) * H := by
  let h₀ : Fin (P + m + 2) := ⟨P + 1, by omega⟩
  let ratioSlot : Fin m → Fin (P + m + 2) := fun l => ⟨P + 2 + l.val, by omega⟩
  have hthetaDiff : mixedTheta Y P y - mixedTheta Y P y₀ =
      (∑ l : Fin m, (mixedRatioCoeff A l : ℂ) * (y.1 (ratioSlot l) - y₀.1 (ratioSlot l))) +
        (Y.clock 0).value y₀.2 * (y.1 h₀ - y₀.1 h₀) := by
    unfold mixedTheta
    rw [hy]
    simp only [ratioSlot, h₀, mul_sub, Finset.sum_sub_distrib]
    ring
  have hratio : ∀ l : Fin m,
      ‖(mixedRatioCoeff A l : ℂ) * (y.1 (ratioSlot l) - y₀.1 (ratioSlot l))‖ ≤
        |mixedRatioCoeff A l| * H := by
    intro l
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hslots (ratioSlot l)) (abs_nonneg _)
  have hclockTerm :
      ‖(Y.clock 0).value y₀.2 * (y.1 h₀ - y₀.1 h₀)‖ ≤ K₀ * H := by
    rw [norm_mul]
    exact mul_le_mul hclock (hslots h₀) (norm_nonneg _) hK₀
  calc
    _ ≤ ‖∑ l : Fin m, (mixedRatioCoeff A l : ℂ) * (y.1 (ratioSlot l) - y₀.1 (ratioSlot l))‖ +
          ‖(Y.clock 0).value y₀.2 * (y.1 h₀ - y₀.1 h₀)‖ := by
      rw [hthetaDiff]
      exact norm_add_le _ _
    _ ≤ (∑ l : Fin m, ‖(mixedRatioCoeff A l : ℂ) * (y.1 (ratioSlot l) - y₀.1 (ratioSlot l))‖) +
          ‖(Y.clock 0).value y₀.2 * (y.1 h₀ - y₀.1 h₀)‖ :=
      add_le_add (norm_sum_le _ _) le_rfl
    _ ≤ (∑ l : Fin m, |mixedRatioCoeff A l| * H) + K₀ * H :=
      add_le_add (Finset.sum_le_sum fun l _ => hratio l) hclockTerm
    _ = ((∑ l : Fin m, |mixedRatioCoeff A l|) + K₀) * H := by
      rw [← Finset.sum_mul, ← add_mul]

end Hilbert16.MixedLayers.ProportionalFieldsLaterBound
