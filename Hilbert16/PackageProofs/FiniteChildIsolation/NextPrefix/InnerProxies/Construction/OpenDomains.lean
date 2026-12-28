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
# Open Domains

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction

section

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Every band room domain is open in `ℂ`. -/
theorem BandRoom_isOpen_domain {sign : Bool} (B : BandRoom sign) :
    IsOpen B.domain := by
  have hheight : Continuous (signedHeight sign) :=
    continuous_const.mul Complex.continuous_im
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt (B.continuous_lower.comp Complex.continuous_re) hheight).inter
      (isOpen_lt hheight (B.continuous_upper.comp Complex.continuous_re)))

end

section

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- For any non-last band `j` (`hj : j.val + 1 < m`), `(geometry.room sign j).collarWidth u`
equals `(geometry.room sign j).good u - (geometry.room sign ⟨j.val + 1, hj⟩).lower u`
beyond `geometry.commonStart`. -/
theorem AngularGeometry_collarWidth_eq_good_sub_next_lower
    (geometry : AngularGeometry P) (sign : Bool) (j : Fin m) (hj : j.val + 1 < m)
    {u : ℝ} (hu : geometry.commonStart < u) :
    (geometry.room sign j).collarWidth u =
      (geometry.room sign j).good u - (geometry.room sign ⟨j.val + 1, hj⟩).lower u := by
  have hpos : 0 < (⟨j.val + 1, hj⟩ : Fin m).val := Nat.succ_pos _
  have henter := geometry.entering_boundary sign ⟨j.val + 1, hj⟩ hpos u hu
  have hprev : (⟨(⟨j.val + 1, hj⟩ : Fin m).val - 1, by omega⟩ : Fin m) = j := by
    ext
    simp
  rw [hprev] at henter
  linarith

end

section

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Every `coupledDomain geometry sign p` is open in `ℂ`, without any extra
continuity assumption on `collarWidth`. -/
theorem isOpen_coupledDomain (geometry : AngularGeometry P) (sign : Bool) (p : Fin m) :
    IsOpen (coupledDomain geometry sign p) := by
  have hheight : Continuous (signedHeight sign) :=
    continuous_const.mul Complex.continuous_im
  have hU : coupledDomain geometry sign p =
      ⋃ j ∈ Finset.univ.filter (fun j : Fin m => j ≤ p),
        {z : ℂ | z ∈ (geometry.room sign j).domain ∧
          (if j < p then signedHeight sign z <
            (geometry.room sign j).good z.re + (geometry.room sign j).collarWidth z.re
          else signedHeight sign z < (geometry.room sign p).side z.re)} := by
    ext z
    simp only [coupledDomain, Set.mem_ofPred_eq, Set.mem_iUnion,
      Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
  rw [hU]
  apply isOpen_biUnion
  intro j _
  by_cases hjp : j < p
  · have hj : j.val + 1 < m := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hjp) p.isLt
    have h_eq : {z : ℂ | z ∈ (geometry.room sign j).domain ∧
        (if j < p then signedHeight sign z <
          (geometry.room sign j).good z.re + (geometry.room sign j).collarWidth z.re
        else signedHeight sign z < (geometry.room sign p).side z.re)} =
      {z : ℂ | z ∈ (geometry.room sign j).domain ∧
        signedHeight sign z <
          2 * (geometry.room sign j).good z.re -
            (geometry.room sign ⟨j.val + 1, hj⟩).lower z.re} := by
      ext z
      simp only [Set.mem_ofPred_eq, ite_eq_left hjp]
      refine and_congr_right fun hz => ?_
      have hu : geometry.commonStart < z.re := by
        simpa [geometry.common_start sign j] using hz.1
      have hcw := (AngularGeometry_collarWidth_eq_good_sub_next_lower geometry) sign j hj hu
      constructor <;> intro h <;> linarith
    rw [h_eq]
    exact (BandRoom_isOpen_domain (geometry.room sign j)).inter
      (isOpen_lt hheight
        (((continuous_const.mul (geometry.room sign j).continuous_good).sub
          (geometry.room sign ⟨j.val + 1, hj⟩).continuous_lower).comp Complex.continuous_re))
  · have h_eq : {z : ℂ | z ∈ (geometry.room sign j).domain ∧
        (if j < p then signedHeight sign z <
          (geometry.room sign j).good z.re + (geometry.room sign j).collarWidth z.re
        else signedHeight sign z < (geometry.room sign p).side z.re)} =
      {z : ℂ | z ∈ (geometry.room sign j).domain ∧
        signedHeight sign z < (geometry.room sign p).side z.re} := by
      ext z
      simp only [Set.mem_ofPred_eq, ite_eq_right hjp]
    rw [h_eq]
    exact (BandRoom_isOpen_domain (geometry.room sign j)).inter
      (isOpen_lt hheight ((geometry.room sign p).continuous_side.comp Complex.continuous_re))

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
