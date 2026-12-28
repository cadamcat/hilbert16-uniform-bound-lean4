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
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.RootNarrowing1
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.RootNarrowing2
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Raw Log Gluing

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction

section

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Clipping a coupled domain imposes exactly one additional scalar lower
bound, because all its nonroot rooms already satisfy that bound. -/
theorem rootClipped_coupledDomain_eq_inter (geometry : AngularGeometry P)
    {root : Fin m} (hroot : root.val = 0) (sign : Bool) (p : Fin m) :
    coupledDomain (rootClippedGeometry geometry) sign p =
      coupledDomain geometry sign p ∩
        {z | -(geometry.room (!sign) root).good z.re / 4 < signedHeight sign z} := by
  ext z
  constructor
  · intro hz
    exact ⟨(rootClippedNarrowing geometry p).coupled_subset sign hz,
      rootClipped_coupled_height_lower geometry hroot hz⟩
  · rintro ⟨⟨j, hjp, hband, hstop⟩, hheight⟩
    refine ⟨j, hjp, ?_, hstop⟩
    refine ⟨hband.1, ?_, hband.2.2⟩
    change (if j.val = 0 then max ((geometry.room sign j).lower z.re)
      (-(geometry.room (!sign) j).good z.re / 4) else
        (geometry.room sign j).lower z.re) < signedHeight sign z
    split_ifs with hj
    · have heq : j = root := Fin.ext (hj.trans hroot.symm)
      subst j
      exact max_lt hband.2.1 hheight
    · exact hband.2.1

end

section

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Every strict pure piece is also a closed pure piece. -/
theorem coupledInterior_subset_closedInterior (geometry : AngularGeometry P)
    (sign : Bool) (j p : Fin m) :
    coupledInterior geometry sign j p ⊆ coupledClosedInterior geometry sign j p := by
  rintro z ⟨hband, hprevious, hfollowing⟩
  exact ⟨hband, fun h => (hprevious h).le, fun h => (hfollowing h).le⟩

end

section

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Root clipping preserves openness of either coupled lateral domain. -/
theorem rootClipped_coupledDomain_isOpen (geometry : AngularGeometry P)
    {root : Fin m} (hroot : root.val = 0) (sign : Bool) (p : Fin m)
    (hopen : IsOpen (coupledDomain geometry sign p)) :
    IsOpen (coupledDomain (rootClippedGeometry geometry) sign p) := by
  rw [rootClipped_coupledDomain_eq_inter geometry hroot sign p]
  exact hopen.inter (isOpen_lt
    (((geometry.room (!sign) root).continuous_good.comp Complex.continuous_re).neg.div_const 4)
    (continuous_const.mul Complex.continuous_im))

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
