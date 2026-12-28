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
# Coupled Cover

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction

section

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Every actual coupled-domain point is either in a closed pure piece or
in an open interpolation collar, including both collar endpoints.
Source: 03-separation.tex:270–294. -/
theorem coupled_domain_closed_cover (G : AngularGeometry P) (sign : Bool) (p : Fin m)
    (z : ℂ) (hz : z ∈ coupledDomain G sign p) :
    (∃ j : Fin m, j ≤ p ∧ z ∈ coupledClosedInterior G sign j p) ∨
      ∃ j : Fin m, j < p ∧ z ∈ (G.room sign j).collar := by
  classical
  by_cases hcollar : ∃ j : Fin m, j < p ∧ z ∈ (G.room sign j).collar
  · exact Or.inr hcollar
  apply Or.inl
  obtain ⟨j, hj, hroom, hstop⟩ := hz
  have hcommon : G.commonStart < z.re := by
    simpa only [G.common_start] using hroom.1
  refine ⟨j, hj, hroom, ?_, ?_⟩
  · intro hpositive
    let previous : Fin m := ⟨j.val - 1, by omega⟩
    have hprevious : previous < j := by change previous.val < j.val; dsimp [previous]; omega
    have hstart : (G.room sign previous).start < z.re := by
      simpa only [G.common_start] using hcommon
    have hlower : (G.room sign previous).good z.re -
        (G.room sign previous).collarWidth z.re < signedHeight sign z := by
      simpa only [G.entering_boundary sign j hpositive z.re hcommon] using hroom.2.1
    by_contra hupper
    have hheight : signedHeight sign z < (G.room sign previous).good z.re +
        (G.room sign previous).collarWidth z.re := lt_of_not_ge hupper
    have hordered := (G.room sign previous).ordered z.re hstart
    have hside := (G.room sign previous).side_positive z.re hstart
    have hprevroom : z ∈ (G.room sign previous).domain :=
      ⟨hstart, hordered.1.trans hlower, by linarith [hordered.2.1, hordered.2.2]⟩
    apply hcollar
    refine ⟨previous, hprevious.trans_le hj, hprevroom, ?_⟩
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · intro hstrict
    have htop : signedHeight sign z < (G.room sign j).good z.re +
        (G.room sign j).collarWidth z.re := by simpa only [if_pos hstrict] using hstop
    by_contra hbottom
    have hheight : (G.room sign j).good z.re - (G.room sign j).collarWidth z.re <
        signedHeight sign z := lt_of_not_ge hbottom
    exact hcollar ⟨j, hstrict, hroom, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
