import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Order.Fin.Basic
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.JoinEnvelope
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.LateralGluing
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RateDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RootLogarithms
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.CutoffFringe
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.CutoffLeading
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.SourceGeometry
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Cutoff Log

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction

section

/-- A signed dependent equation with a uniformly small real-part tail
retains half its leading polynomial buffer and a bounded background. -/
theorem dependent_log_ge_half_buffer_of_tail
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b}
    {ι : Type} (A : ControlledPacketTests F b R ι)
    {i : ι} {sign : Bool} {j r child : Fin m} {z : ℂ} {δ : ℝ}
    (hz : z ∈ ((A.test i).geometry.room sign j).domain) (him : |z.im| ≤ 1)
    (hr : r ∉ Set.range F.freeNode) (hjchild : j ≤ child)
    (hpositive : 0 < F.coefficient r child)
    (hbefore : ∀ l, l < child → F.coefficient r l = 0) (hδ : 0 ≤ δ)
    (hsmall : δ * (∑ l, |F.coefficient r l|) ≤ F.coefficient r child / 2)
    (htail : ∀ l, child < l →
      (((A.test i).geometry.determination sign j).scale l z).re ≤
        δ * (((A.test i).geometry.determination sign j).scale child z).re) :
    F.coefficient r child / 2 *
        ((A.test i).path.scale child z.re /
          (1 + (A.test i).path.referenceLog child z.re) ^ (A.test i).geometry.bufferPower) -
      (R.taylorOrder + 2 : ℝ) * A.commonBound ≤
      (((A.test i).geometry.determination sign j).logarithm r z).re := by
  let geometry := (A.test i).geometry
  let x : Fin m → ℝ := fun l => ((geometry.determination sign j).scale l z).re
  have hx (l : Fin m) (hjl : j ≤ l) : 0 ≤ x l := by
    have hbuf := geometry.retained_buffer sign j l z hjl hz
    have hf := geometry.reference_positive sign j l z.re hz.1
    have hnonneg : 0 ≤ (A.test i).path.scale l z.re /
        (1 + (A.test i).path.referenceLog l z.re) ^ geometry.bufferPower :=
      div_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _)
    exact hnonneg.trans hbuf
  have hsum := affine_sum_ge_half_leading (F.coefficient r) x child hδ hbefore
    (fun l hl => hx l (hjchild.trans hl)) htail hsmall
  have hbuffer := mul_le_mul_of_nonneg_left (geometry.retained_buffer sign j child z hjchild hz)
    (by positivity : 0 ≤ F.coefficient r child / 2)
  have hbackground := controlled_background_norm_le A (r := r) hz him
  have hbound : -((R.taylorOrder + 2 : ℝ) * A.commonBound) ≤
      ((geometry.determination sign j).background z r).re :=
    (neg_le_neg hbackground).trans (neg_le_of_abs_le (Complex.abs_re_le_norm _))
  rw [dependent_real_equation (A.test i).geometry hz hr]
  change _ ≤ ∑ l, F.coefficient r l * x l + ((geometry.determination sign j).background z r).re
  linarith

end

section

/-- The inward-side buffer dominates one common polynomial denominator. -/
theorem common_buffer_le_owning {a f C D K : ℝ} (N : ℕ)
    (ha : 0 ≤ a) (hf : 1 ≤ f) (hC : 0 < C) (hD : 0 < D) (hCD : C ≤ D) (hK : K ≤ 4) :
    (a * Real.exp f) / (2 * (D + 1) * (1 + f) ^ (N + 5)) ≤
      a * (Real.exp f / (C * Real.rpow f (K + 1))) := by
  have hf0 : 0 < f := zero_lt_one.trans_le hf
  have hpower : Real.rpow f (K + 1) ≤ (1 + f) ^ (N + 5) := by
    calc
      _ ≤ Real.rpow f (5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hf (by linarith)
      _ = f ^ 5 := by norm_num
      _ ≤ (1 + f) ^ 5 := pow_le_pow_left₀ hf0.le (by linarith) _
      _ ≤ (1 + f) ^ (N + 5) := pow_le_pow_right₀ (by linarith) (by omega)
  have hden : C * Real.rpow f (K + 1) ≤ 2 * (D + 1) * (1 + f) ^ (N + 5) :=
    mul_le_mul (by linarith) hpower (Real.rpow_pos_of_pos hf0 _).le (by linarith)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_left (mul_nonneg ha (Real.exp_pos _).le)
    (mul_pos hC (Real.rpow_pos_of_pos hf0 _)) hden

end

section

/-- The later-child buffer dominates the same common denominator. -/
theorem common_buffer_le_later {a f D : ℝ} {B N : ℕ}
    (ha : 0 ≤ a) (hf : 0 ≤ f) (hD : 0 < D) (hB : B ≤ N) :
    (a * Real.exp f) / (2 * (D + 1) * (1 + f) ^ (N + 5)) ≤
      a / 2 * (Real.exp f / (1 + f) ^ B) := by
  have hpow : (1 + f) ^ B ≤ (1 + f) ^ (N + 5) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have hden : 2 * (1 + f) ^ B ≤ 2 * (D + 1) * (1 + f) ^ (N + 5) :=
    mul_le_mul (by linarith) hpow (pow_nonneg (by linarith) _) (by linarith)
  rw [div_mul_div_comm]
  exact div_le_div_of_nonneg_left (mul_nonneg ha (Real.exp_pos _).le)
    (mul_pos (by norm_num) (pow_pos (by linarith) _)) hden

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
