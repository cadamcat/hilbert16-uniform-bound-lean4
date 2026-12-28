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
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.RetainedContours.Construction.Rooms
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Root Narrowing2

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction

section

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Every point of a clipped coupled lateral domain is above the negative
quarter of the opposite root good contour. -/
theorem rootClipped_coupled_height_lower (geometry : AngularGeometry P)
    {sign : Bool} {root p : Fin m} (hroot : root.val = 0) {z : ℂ}
    (hz : z ∈ coupledDomain (rootClippedGeometry geometry) sign p) :
    -(geometry.room (!sign) root).good z.re / 4 < signedHeight sign z := by
  obtain ⟨j, _, hband, _⟩ := hz
  by_cases heq : j = root
  · subst j
    have hlower : max ((geometry.room sign root).lower z.re)
        (-(geometry.room (!sign) root).good z.re / 4) < signedHeight sign z := by
      simpa only [rootClippedGeometry, rootClippedRoom, hroot, ite_true] using hband.2.1
    exact (le_max_right _ _).trans_lt hlower
  · have hval : j.val ≠ root.val := fun h => heq (Fin.ext h)
    have hj : 0 < j.val := by omega
    have horiginal := rootClippedRoom_domain_subset geometry sign j hband
    have hu : geometry.commonStart < z.re := by
      simpa only [geometry.common_start] using horiginal.1
    have hlower := root_quarter_lt_nonroot_lower geometry sign hroot hj hu
    have hs : (geometry.room sign root).start < z.re := by rwa [geometry.common_start]
    have hs' : (geometry.room (!sign) root).start < z.re := by rwa [geometry.common_start]
    have hgood := ((geometry.room sign root).collar_small z.re hs).1
    have hopgood := ((geometry.room (!sign) root).collar_small z.re hs').1
    linarith [horiginal.2.1]

end

section

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- A coupled-domain point below a quarter of its root good height lies
in the original pure root piece. -/
theorem mem_root_interior_of_height_lt_quarter (geometry : AngularGeometry P)
    {sign : Bool} {root p : Fin m} (hroot : root.val = 0) {z : ℂ}
    (hz : z ∈ coupledDomain geometry sign p)
    (hheight : signedHeight sign z < (geometry.room sign root).good z.re / 4) :
    z ∈ coupledInterior geometry sign root p := by
  obtain ⟨j, _, hband, _⟩ := hz
  have hu : geometry.commonStart < z.re := by
    simpa only [geometry.common_start] using hband.1
  have heq : j = root := by
    by_contra hne
    have hj : 0 < j.val := by
      have hval : j.val ≠ root.val := fun h => hne (Fin.ext h)
      omega
    have hlower := root_quarter_lt_nonroot_lower geometry sign hroot hj hu
    linarith [hband.2.1]
  subst j
  refine ⟨hband, ?_, ?_⟩
  · intro h
    omega
  · intro _
    obtain ⟨hgood, hsmall⟩ := (geometry.room sign root).collar_small z.re hband.1
    linarith

end

section

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The full overlap of the clipped lateral domains lies in both original
pure root pieces. In particular no selected collar meets this overlap. -/
theorem rootClipped_overlap_in_root_interiors (geometry : AngularGeometry P)
    {root p : Fin m} (hroot : root.val = 0) {z : ℂ}
    (hz : z ∈ coupledDomain (rootClippedGeometry geometry) true p ∩
      coupledDomain (rootClippedGeometry geometry) false p) :
    z ∈ coupledInterior geometry true root p ∩ coupledInterior geometry false root p := by
  have hleft : -(geometry.room false root).good z.re / 4 < z.im := by
    have h := rootClipped_coupled_height_lower geometry hroot hz.1
    have hgood : (geometry.room (!true) root).good z.re =
        (geometry.room false root).good z.re :=
      congrArg (fun s : Bool => (geometry.room s root).good z.re) Bool.not_true
    rw [hgood] at h
    simpa only [signedHeight, lateralSign, ite_true, one_mul] using h
  have hright : -(geometry.room true root).good z.re / 4 < -z.im := by
    have h := rootClipped_coupled_height_lower geometry hroot hz.2
    have hgood : (geometry.room (!false) root).good z.re =
        (geometry.room true root).good z.re :=
      congrArg (fun s : Bool => (geometry.room s root).good z.re) Bool.not_false
    rw [hgood] at h
    simpa only [signedHeight, lateralSign, Bool.false_eq_true, ite_false, neg_one_mul] using h
  have htrue : signedHeight true z < (geometry.room true root).good z.re / 4 := by
    simp only [signedHeight, lateralSign, ite_true, one_mul]
    linarith
  have hfalse : signedHeight false z < (geometry.room false root).good z.re / 4 := by
    simp only [signedHeight, lateralSign, Bool.false_eq_true, ite_false, neg_one_mul]
    linarith
  exact ⟨mem_root_interior_of_height_lt_quarter geometry hroot
      ((rootClippedNarrowing geometry p).coupled_subset true hz.1) htrue,
    mem_root_interior_of_height_lt_quarter geometry hroot
      ((rootClippedNarrowing geometry p).coupled_subset false hz.2) hfalse⟩

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
