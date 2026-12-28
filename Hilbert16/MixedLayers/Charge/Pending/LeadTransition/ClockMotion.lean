import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Pending.Motion
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.OneRateLayers.LayerRawDefs
/-! # Full affine-clock motion from retained scale motion -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/-- Motion of retained scales and of an ordinary offset controls their full affine sum. -/
theorem affine_clock_norm_motion {m : ℕ} (j : Fin m) (c : Fin m → ℝ)
    (Z₀ Z : Fin m → ℂ) (o₀ o : ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hzero : ∀ l, l < j → c l = 0)
    (hscale : ∀ l, j ≤ l → ‖Z l - Z₀ l‖ ≤ ε) (ho : ‖o - o₀‖ ≤ ε) :
    ‖((∑ l, (c l : ℂ) * Z l) + o) - ((∑ l, (c l : ℂ) * Z₀ l) + o₀)‖ ≤
      (1 + ∑ l, |c l|) * ε := by
  have heq : ((∑ l, (c l : ℂ) * Z l) + o) - ((∑ l, (c l : ℂ) * Z₀ l) + o₀) =
      (∑ l, (c l : ℂ) * (Z l - Z₀ l)) + (o - o₀) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    ring
  rw [heq]
  calc
    _ ≤ ‖∑ l, (c l : ℂ) * (Z l - Z₀ l)‖ + ‖o - o₀‖ := norm_add_le _ _
    _ ≤ (∑ l, |c l| * ε) + ε := by
      apply add_le_add _ ho
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      by_cases hl : j ≤ l
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hscale l hl) (abs_nonneg _)
      · simp [hzero l (lt_of_not_ge hl)]
    _ = _ := by rw [← Finset.sum_mul]; ring

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The coefficient mass, including the ordinary offset, of one full clock. -/
def clockMotionMass (A : PrimitiveFlagMap (.mixed S C) D) (i : Fin 2) : ℝ :=
  1 + ∑ l, |clockCoefficients (A.clockExpression i) l|

theorem clockMotionMass_pos (A : PrimitiveFlagMap (.mixed S C) D) (i : Fin 2) :
    0 < clockMotionMass A i := by
  have h : 0 ≤ ∑ l, |clockCoefficients (A.clockExpression i) l| :=
    Finset.sum_nonneg fun l _ => abs_nonneg _
  dsimp only [clockMotionMass]
  linarith

/-- The detuning motion pays both full clock masses. -/
def detuningMotionMass (A : PrimitiveFlagMap (.mixed S C) D) (c₀ : ℝ) : ℝ :=
  clockMotionMass A 1 + |c₀| * clockMotionMass A 0

/-- The full first clock, second clock and detuning move by fixed coefficient masses times
the motion bound for retained scales and ordinary clock offsets. -/
theorem full_clock_norm_motion (X : MixedChargeChart G c₀ word A)
    (x₀ x : ComplexSpace (n + k)) {ε : ℝ} (hε : 0 ≤ ε)
    (ho : ∀ i, ‖(X.data.clock i).value (complexOrdinaryPart x) -
      (X.data.clock i).value (complexOrdinaryPart x₀)‖ ≤ ε)
    (hscale : ∀ l, mixedLeadNode A ≤ l →
      ‖flagScales X.extension x l - flagScales X.extension x₀ l‖ ≤ ε) :
    ‖(X.data.point x).1.1 - (X.data.point x₀).1.1‖ ≤ clockMotionMass A 0 * ε ∧
      ‖(X.data.point x).1.2 - (X.data.point x₀).1.2‖ ≤ clockMotionMass A 1 * ε ∧
      ‖((X.data.point x).1.2 - (c₀ : ℂ) * (X.data.point x).1.1) -
        ((X.data.point x₀).1.2 - (c₀ : ℂ) * (X.data.point x₀).1.1)‖ ≤ detuningMotionMass A c₀ * ε := by
  have hclock (i : Fin 2) :
      ‖flagComplexClock X.extension (A.clockExpression i) (X.data.clock i) x -
        flagComplexClock X.extension (A.clockExpression i) (X.data.clock i) x₀‖ ≤
        clockMotionMass A i * ε :=
    affine_clock_norm_motion (mixedLeadNode A) _ _ _ _ _ hε (X.clock_lead i) hscale (ho i)
  have hL : ‖(X.data.point x).1.1 - (X.data.point x₀).1.1‖ ≤ clockMotionMass A 0 * ε := hclock 0
  have hW : ‖(X.data.point x).1.2 - (X.data.point x₀).1.2‖ ≤ clockMotionMass A 1 * ε := hclock 1
  refine ⟨hL, hW, ?_⟩
  have heq : ((X.data.point x).1.2 - (c₀ : ℂ) * (X.data.point x).1.1) -
      ((X.data.point x₀).1.2 - (c₀ : ℂ) * (X.data.point x₀).1.1) =
      ((X.data.point x).1.2 - (X.data.point x₀).1.2) -
        (c₀ : ℂ) * ((X.data.point x).1.1 - (X.data.point x₀).1.1) := by ring
  rw [heq]
  calc
    _ ≤ ‖(X.data.point x).1.2 - (X.data.point x₀).1.2‖ +
        ‖(c₀ : ℂ) * ((X.data.point x).1.1 - (X.data.point x₀).1.1)‖ := norm_sub_le _ _
    _ ≤ clockMotionMass A 1 * ε + |c₀| * (clockMotionMass A 0 * ε) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact add_le_add hW (mul_le_mul_of_nonneg_left hL (abs_nonneg _))
    _ = _ := by dsimp only [detuningMotionMass]; ring

end Hilbert16.MixedLayers.ChargeLeadTransition
