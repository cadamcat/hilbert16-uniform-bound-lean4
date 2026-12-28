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
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.JoinEnvelope
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.LateralGluing
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RateDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RootLogarithms
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Forward Domains

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction

section

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Smooth reference logarithms extend the smallest-log clock identity
to the left endpoint of the real path ray. -/
theorem smallest_log_of_start_le (P : FreePath F) {u : ℝ} (hu : P.start ≤ u) :
    P.referenceLog P.smallestNode u = Real.exp u := by
  have h : EqOn (P.referenceLog P.smallestNode) Real.exp (Ioi P.start) :=
    fun v hv => P.smallest_log v hv
  apply h.closure (P.referenceLog_smooth P.smallestNode).continuous Real.continuous_exp
  simpa only [closure_Ioi, mem_Ici] using hu

end

section

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

variable {Tag : Type} {n : ℕ} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
  {G : CoupledFamily A E p ell}

/-- Every prescribed numerical floor can be imposed by the existing
smallest-log comparison, uniformly even at a path's left endpoint. -/
theorem exists_coupled_threshold_real_floor (base : CoupledFarThreshold G) (U : ℝ) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i u, (A.test i).path.start ≤ u →
        far.threshold.Ready (A.test i).path u → U < u := by
  let far := enlargeCoupledFarThreshold base (Real.exp (U + 1))
  refine ⟨far, fun _ _ h => raiseComparisonThreshold_ready_base h, ?_⟩
  intro i u hstart hready
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons (A.test i).path.smallestNode
  have hclock := raiseComparisonThreshold_level hready he
  rw [hexpr] at hclock
  change Real.exp (U + 1) ≤ (A.test i).path.referenceLog (A.test i).path.smallestNode u at hclock
  rw [smallest_log_of_start_le (A.test i).path hstart] at hclock
  have hu := Real.exp_le_exp.mp hclock
  linarith

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
