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
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.SourceGeometry
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Coupled Regions

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction

section

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- An inner collar width is the difference between its good boundary and
the next band's continuous entering boundary. -/
theorem inner_collarWidth_eq (geometry : AngularGeometry P) (sign : Bool)
    (j : Fin m) (hj : j.val + 1 < m) {u : ℝ} (hu : geometry.commonStart < u) :
    (geometry.room sign j).collarWidth u = (geometry.room sign j).good u -
      (geometry.room sign ⟨j.val + 1, hj⟩).lower u := by
  let next : Fin m := ⟨j.val + 1, hj⟩
  have hnext : 0 < next.val := by dsimp only [next]; omega
  have heq := geometry.entering_boundary sign next hnext u hu
  have hprev : (⟨next.val - 1, by omega⟩ : Fin m) = j := by
    apply Fin.ext
    dsimp only [next]
    omega
  rw [hprev] at heq
  change (geometry.room sign ⟨j.val + 1, hj⟩).lower u = _ at heq
  linarith

end

section

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Every collar width used by an actual join is continuous along the
common open forward ray, without an additional regularity assumption. -/
theorem inner_collarWidth_continuousAt (geometry : AngularGeometry P) (sign : Bool)
    (j : Fin m) (hj : j.val + 1 < m) {u : ℝ} (hu : geometry.commonStart < u) :
    ContinuousAt (geometry.room sign j).collarWidth u := by
  have heq : (geometry.room sign j).collarWidth =ᶠ[𝓝 u]
      (fun v => (geometry.room sign j).good v - (geometry.room sign ⟨j.val + 1, hj⟩).lower v) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    exact inner_collarWidth_eq geometry sign j hj hv
  exact ((geometry.room sign j).continuous_good.sub
    (geometry.room sign ⟨j.val + 1, hj⟩).continuous_lower).continuousAt.congr_of_eventuallyEq heq

end

section

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Every named collar used by an actual join is open. -/
theorem inner_collar_isOpen (geometry : AngularGeometry P) (sign : Bool)
    (j : Fin m) (hj : j.val + 1 < m) : IsOpen (geometry.room sign j).collar := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hstart : geometry.commonStart < z.re := by
    simpa only [geometry.common_start] using hz.1.1
  have hheight : Continuous (signedHeight sign) := continuous_const.mul Complex.continuous_im
  have hleft : Continuous (fun w : ℂ => |signedHeight sign w - (geometry.room sign j).good w.re|) :=
    (hheight.sub ((geometry.room sign j).continuous_good.comp Complex.continuous_re)).abs
  have hwidth := (inner_collarWidth_continuousAt geometry sign j hj hstart).comp
    Complex.continuous_re.continuousAt
  filter_upwards [(bandRoom_domain_isOpen (geometry.room sign j)).mem_nhds hz.1,
    hleft.continuousAt.eventually_lt hwidth hz.2] with w hw hcollar
  exact ⟨hw, hcollar⟩

end

section

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Endpoint-complete pure pieces still stay strictly below their own side. -/
theorem coupledClosedInterior_below_own_side (geometry : AngularGeometry P)
    {sign : Bool} {j p : Fin m} {z : ℂ} (hjp : j ≤ p)
    (hz : z ∈ coupledClosedInterior geometry sign j p)
    (hd : z ∈ coupledDomain geometry sign p) :
    signedHeight sign z < (geometry.room sign j).side z.re := by
  by_cases hinner : j < p
  · have hstop := hz.2.2 hinner
    have hcollar := (geometry.room sign j).collar_positive z.re hz.1.1
    have hside := (geometry.room sign j).side_positive z.re hz.1.1
    have horder := ((geometry.room sign j).ordered z.re hz.1.1).2.1
    linarith
  · have heq : j = p := le_antisymm hjp (le_of_not_gt hinner)
    rw [heq]
    exact coupledDomain_below_outer_side geometry hd

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
