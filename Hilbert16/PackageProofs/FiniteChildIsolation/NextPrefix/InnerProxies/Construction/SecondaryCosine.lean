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
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.JoinEnvelope
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.LateralGluing
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RateDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RootLogarithms
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.CutoffLeading
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Secondary Cosine

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction

section

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}

/-- The root zeroth-jet bound controls the actual real reference background. -/
theorem controlled_referenceBackground_abs_le (A : ControlledPacketTests F b R ι)
    (i : ι) (sign : Bool) (j r : Fin m) {u : ℝ}
    (hu : (A.test i).geometry.commonStart < u) :
    |(A.test i).path.referenceBackground u r| ≤ A.commonBound := by
  have h := controlled_background_reference_jet_bound A i sign j r
    (a := 0) (Nat.zero_le _) hu
  simpa only [realJet, Function.iterate_zero, id_eq, A.background_reference,
    Complex.norm_real, Real.norm_eq_abs] using h

end

section

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}

/-- A real dependent logarithm is bounded above by the absolute coefficient
sum times its leading exponential, plus the common reference background. -/
theorem dependent_referenceLog_le_exp_leading (A : ControlledPacketTests F b R ι)
    {i : ι} {sign : Bool} {j r child : Fin m} {u : ℝ}
    (hu : (A.test i).geometry.commonStart < u)
    (hr : r ∉ Set.range F.freeNode)
    (hbefore : ∀ l, l < child → F.coefficient r l = 0)
    (horder : Antitone (fun l => (A.test i).path.referenceLog l u)) :
    (A.test i).path.referenceLog r u ≤
      (∑ l, |F.coefficient r l|) * Real.exp ((A.test i).path.referenceLog child u) +
        A.commonBound := by
  have hstart := (A.test i).geometry.path_start.trans_lt hu
  have hbackground := controlled_referenceBackground_abs_le A i sign j r hu
  have hsum : (∑ l, F.coefficient r l * Real.exp ((A.test i).path.referenceLog l u)) ≤
      (∑ l, |F.coefficient r l|) * Real.exp ((A.test i).path.referenceLog child u) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro l _
    by_cases hl : l < child
    · rw [hbefore l hl]
      simp
    · calc
        _ ≤ |F.coefficient r l| * Real.exp ((A.test i).path.referenceLog l u) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
        _ ≤ |F.coefficient r l| * Real.exp ((A.test i).path.referenceLog child u) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (horder (le_of_not_gt hl)))
            (abs_nonneg _)
  rw [(A.test i).path.dependent_agreement r u hstart hr]
  exact add_le_add hsum ((le_abs_self _).trans hbackground)

end

section

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}

/-- One constant from the fixed coefficient array and background bound pays
for every later reference logarithm, even before the leading child. -/
theorem exists_secondary_reference_log_bound (A : ControlledPacketTests F b R ι) :
    ∃ K : ℝ, 1 < K ∧ ∀ (i : ι) (r child l : Fin m) (u : ℝ),
      (A.test i).geometry.commonStart < u → r ∉ Set.range F.freeNode → r ≤ l →
      (∀ t, t < child → F.coefficient r t = 0) →
      Antitone (fun t => (A.test i).path.referenceLog t u) →
      Real.log (1 + (A.test i).path.referenceLog l u) ≤
        (A.test i).path.referenceLog child u + Real.log K := by
  let S : ℝ := ∑ r, ∑ t, |F.coefficient r t|
  have hS : 0 ≤ S := Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun t _ => abs_nonneg _
  let K := 1 + S + A.commonBound
  have hK : 1 < K := by dsimp only [K]; linarith [A.commonBound_positive]
  refine ⟨K, hK, ?_⟩
  intro i r child l u hu hr hrl hbefore horder
  have hroom : ((A.test i).geometry.room true l).start < u := by
    rwa [(A.test i).geometry.common_start]
  have hchild := (A.test i).geometry.reference_positive true l child u hroom
  have hl := (A.test i).geometry.reference_positive true l l u hroom
  have hexp : 1 ≤ Real.exp ((A.test i).path.referenceLog child u) :=
    Real.one_le_exp (by linarith)
  have hrow : (∑ t, |F.coefficient r t|) ≤ S :=
    Finset.single_le_sum (fun s _ => Finset.sum_nonneg fun t _ =>
      abs_nonneg (F.coefficient s t)) (Finset.mem_univ r)
  have hreference := dependent_referenceLog_le_exp_leading A (j := l) (sign := true)
    hu hr hbefore horder
  have hupper : 1 + (A.test i).path.referenceLog l u ≤
      K * Real.exp ((A.test i).path.referenceLog child u) := by
    have hcoeff := mul_le_mul_of_nonneg_right hrow (Real.exp_pos
      ((A.test i).path.referenceLog child u)).le
    have hconstant := mul_le_mul_of_nonneg_left hexp
      (show 0 ≤ 1 + A.commonBound by linarith [A.commonBound_positive])
    have hlr := horder hrl
    dsimp only [K]
    nlinarith
  calc
    _ ≤ Real.log (K * Real.exp ((A.test i).path.referenceLog child u)) :=
      Real.log_le_log (by linarith) hupper
    _ = (A.test i).path.referenceLog child u + Real.log K := by
      rw [Real.log_mul (by linarith : K ≠ 0) (Real.exp_ne_zero _), Real.log_exp]
      ring

end

section

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}

variable {Tag : Type} {C : PacketCore Tag F n b} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Nonnegative thresholds on the existing gap comparisons order all real
reference logarithms in their original index order. -/
theorem referenceLog_antitone_of_enlarged_ready (base : CoupledFarThreshold G)
    {level : ℝ} (hlevel : 0 ≤ level) {i : ι} {u : ℝ}
    (hready : (enlargeCoupledFarThreshold base level).threshold.Ready (A.test i).path u) :
    Antitone (fun l => (A.test i).path.referenceLog l u) := by
  intro r l hrl
  rcases lt_or_eq_of_le hrl with hrl | rfl
  · obtain ⟨e, he, hexpr⟩ := A.gap_comparisons r l hrl
    have hgap := raiseComparisonThreshold_level hready he
    rw [hexpr] at hgap
    dsimp only [RateExpression.eval] at hgap
    linarith
  · exact le_rfl

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
