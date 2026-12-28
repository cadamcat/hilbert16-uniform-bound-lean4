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
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.RawLogGluing
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.RootNarrowing1
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.SourceGeometry
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Inner Coverage

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction

section

/-- Every point of the level-`q` proxy domain lies in the root-clipped
level-`l` coupled domain of the side of the real ray it lies on, for every
`l ≥ q`: it is in the room of the first band whose collar top is above it,
or in room `l` below its own side. -/
theorem innerProxyDomain_subset_rootClipped {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) (q l : Fin m) (hql : q ≤ l) (hlq : l.val ≤ q.val + 1) :
    innerProxyDomain geometry q ⊆ fullCoupledDomain (rootClippedGeometry geometry) l := by
  classical
  intro z hz
  obtain ⟨hstart, hside⟩ := hz
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) q.isLt
  let root : Fin m := ⟨0, hm⟩
  let sign : Bool := decide (0 ≤ z.im)
  have hh : 0 ≤ signedHeight sign z := by
    by_cases him : 0 ≤ z.im
    · simp [sign, him, signedHeight, lateralSign]
    · simp [sign, him, signedHeight, lateralSign]
      linarith [lt_of_not_ge him]
  have hroomStart (s : Bool) (j : Fin m) : (geometry.room s j).start < z.re := by
    rw [geometry.common_start]
    exact hstart
  have hrootLower : (geometry.room sign root).lower z.re < 0 := by
    have h := (geometry.root_ray root rfl sign z.re (hroomStart sign root)).2.1
    simpa [signedHeight] using h
  have hmem (j : Fin m) (hlow : (geometry.room sign j).lower z.re < signedHeight sign z)
      (hup : signedHeight sign z < (geometry.room sign j).side z.re) :
      z ∈ (geometry.room sign j).domain := by
    have hord := (geometry.room sign j).ordered z.re (hroomStart sign j)
    have hsw := (geometry.room sign j).side_positive z.re (hroomStart sign j)
    exact ⟨hroomStart sign j, hlow, by linarith [hord.2.2]⟩
  have hlowOf (j : Fin m) (hprev : ∀ h0 : 0 < j.val,
      (geometry.room sign ⟨j.val - 1, by omega⟩).good z.re +
        (geometry.room sign ⟨j.val - 1, by omega⟩).collarWidth z.re ≤ signedHeight sign z) :
      (geometry.room sign j).lower z.re < signedHeight sign z := by
    by_cases hj0 : j.val = 0
    · have hjr : j = root := Fin.ext hj0
      rw [hjr]
      linarith
    · have h0 : 0 < j.val := Nat.pos_of_ne_zero hj0
      rw [geometry.entering_boundary sign j h0 z.re hstart]
      have hw := (geometry.room sign ⟨j.val - 1, by omega⟩).collar_positive z.re
        (hroomStart sign _)
      linarith [hprev h0]
  have hcoupled : z ∈ coupledDomain geometry sign l := by
    by_cases hex : ∃ t : ℕ, ∃ ht : t < l.val, signedHeight sign z <
        (geometry.room sign ⟨t, ht.trans l.isLt⟩).good z.re +
          (geometry.room sign ⟨t, ht.trans l.isLt⟩).collarWidth z.re
    · obtain ⟨ht, hgood⟩ := Nat.find_spec hex
      let j : Fin m := ⟨Nat.find hex, ht.trans l.isLt⟩
      have hjl : j < l := ht
      have hprev : ∀ h0 : 0 < j.val,
          (geometry.room sign ⟨j.val - 1, by omega⟩).good z.re +
            (geometry.room sign ⟨j.val - 1, by omega⟩).collarWidth z.re ≤
              signedHeight sign z := by
        intro h0
        have h0' : 0 < Nat.find hex := h0
        have hnot := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
        simp only [not_exists, not_lt] at hnot
        exact hnot (lt_of_le_of_lt (Nat.sub_le _ 1) ht)
      have hord := (geometry.room sign j).ordered z.re (hroomStart sign j)
      have hsw := (geometry.room sign j).side_positive z.re (hroomStart sign j)
      refine ⟨j, hjl.le, hmem j (hlowOf j hprev) (by linarith [hord.2.1]), ?_⟩
      simp only [hjl, ↓reduceIte]
      exact hgood
    · simp only [not_exists, not_lt] at hex
      have hsideql : (geometry.room sign q).side z.re ≤ (geometry.room sign l).side z.re :=
        (side_height_strictMono geometry sign hstart).monotone hql
      have hhl : signedHeight sign z < (geometry.room sign l).side z.re :=
        (hside sign).trans_le hsideql
      have hprev : ∀ h0 : 0 < l.val,
          (geometry.room sign ⟨l.val - 1, by omega⟩).good z.re +
            (geometry.room sign ⟨l.val - 1, by omega⟩).collarWidth z.re ≤
              signedHeight sign z :=
        fun h0 => hex (l.val - 1) (by omega)
      refine ⟨l, le_rfl, hmem l (hlowOf l hprev) hhl, ?_⟩
      simp only [lt_irrefl, ↓reduceIte]
      exact hhl
  have hclip : -(geometry.room (!sign) root).good z.re / 4 < signedHeight sign z := by
    have hgood := ((geometry.room (!sign) root).collar_small z.re (hroomStart _ root)).1
    linarith
  refine ⟨sign, ?_⟩
  rw [rootClipped_coupledDomain_eq_inter geometry (root := root) rfl sign l]
  exact ⟨hcoupled, hclip⟩

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
