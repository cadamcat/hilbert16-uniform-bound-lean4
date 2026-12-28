import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.Pending.FlagConstantZero
import Hilbert16.OneRateLayers.Pending.PrimaryFormalUnit
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-!
# The support of a rational power of a primary clock
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology Pointwise

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

private theorem pow_support_subset_closure (x : FlagArray m n b) (j : ℕ) :
    Function.support (x ^ j).coeff ⊆
      (AddSubmonoid.closure (Function.support x.coeff) : Set (FlagExponent m)) := by
  induction j with
  | zero =>
      intro ν hν
      have hzero : ν = 0 := by
        by_contra hne
        have hcoeff : (1 : FlagArray m n b).coeff ν = 0 := by
          simp [CoefficientArray.coeff_one, hne]
        exact hν hcoeff
      rw [hzero]
      exact AddSubmonoid.zero_mem _
  | succ j ih =>
      intro ν hν
      rw [pow_succ] at hν
      obtain ⟨a, ha, b, hb, hsum⟩ :=
        CoefficientArray.support_mul_subset (x ^ j) x hν
      rw [← hsum]
      exact AddSubmonoid.add_mem _ (ih ha) (AddSubmonoid.subset_closure hb)

private theorem constantSeries_support_subset_closure (c : ℕ → ℂ) (x : FlagArray m n b) :
    Function.support (constantSeries c x).coeff ⊆
      (AddSubmonoid.closure (Function.support x.coeff) : Set (FlagExponent m)) := by
  classical
  intro ν hν
  unfold constantSeries germSum at hν
  change (arrayOfCoeff (fun μ =>
    ∑ᶠ j, ordinaryGermAt b (fun _ => c j) * (x ^ j).coeff μ)).coeff ν ≠ 0 at hν
  by_cases hleft : PrefixLeftFinite (Function.support (fun μ =>
      ∑ᶠ j, ordinaryGermAt b (fun _ => c j) * (x ^ j).coeff μ))
  · have hcoeff :
        (∑ᶠ j, ordinaryGermAt b (fun _ => c j) * (x ^ j).coeff ν) ≠ 0 := by
      simpa [arrayOfCoeff, hleft] using hν
    have hexists : ∃ j, (x ^ j).coeff ν ≠ 0 := by
      by_contra hnone
      have hzero : ∀ j, (x ^ j).coeff ν = 0 := by
        intro j
        by_contra hne
        exact hnone ⟨j, hne⟩
      have hsum :
          (∑ᶠ j, ordinaryGermAt b (fun _ => c j) * (x ^ j).coeff ν) = 0 :=
        finsum_eq_zero_of_forall_eq_zero (fun j => by simp [hzero j])
      exact hcoeff hsum
    obtain ⟨j, hj⟩ := hexists
    exact pow_support_subset_closure x j hj
  · simp [arrayOfCoeff, hleft] at hν

/- Proof sketch. `formalClockPower D α (.primary i) = flagMonomial v * flagConstant g * constantSeries c Θ`.
`Retest.CoefficientArray.support_mul_subset` twice; `flagMonomial v` is supported on
`exponentOfCoordinates m v` (`single _ 1`), `flagConstant g` on `0` (`coeff_constantHom`), and
`constantSeries c Θ = germSum _ (Θ ^ ·)` on the union of the supports of the powers (a nonzero finsum has a
nonzero summand; junk branch `0`), each inside `AddSubmonoid.closure (support Θ.coeff)` (induction with
`support_mul_subset`; `1` is supported on `0`). -/
/-- A rational power of a primary clock is supported on its leading shift plus the
additive closure of the support of its unit part. -/
theorem formalClockPower_support {r : ℕ} {primary : Fin r → PrimaryCombination D} (α : ℝ) (i : Fin r) :
    Function.support (formalClockPower D α (ClockExpression.primary (primary := primary) i)).coeff ⊆
      {exponentOfCoordinates m (-(α • F.coefficient (primaryLead (primary i))))} +
        (AddSubmonoid.closure (Function.support (primaryUnitPart D (primary i)).coeff) :
          Set (FlagExponent m)) := by
  intro ν hν
  let shift := exponentOfCoordinates m (-(α • F.coefficient (primaryLead (primary i))))
  let Θ := primaryUnitPart D (primary i)
  let g : Space n → ℂ := fun t =>
    ((Real.exp (α * (Real.log ((primary i).coefficient (primaryLead (primary i))) +
      D.background t (primaryLead (primary i)))) : ℝ) : ℂ)
  let M : FlagArray m n b :=
    flagMonomial m (-(α • F.coefficient (primaryLead (primary i))))
  let C : FlagArray m n b := flagConstant m g
  let S : FlagArray m n b := constantSeries (binomialCoefficient α) Θ
  have hmonomial : Function.support M.coeff ⊆ {shift} := by
    simpa [M, shift, OneRateLayers.flagMonomial, CoefficientArray.monomial] using
      (CoefficientArray.support_single_subset
        (exponentOfCoordinates m (-(α • F.coefficient (primaryLead (primary i)))))
        (1 : ComplexOrdinaryGerm b))
  have hconstant : Function.support C.coeff ⊆ {0} := by
    simpa [C, OneRateLayers.flagConstant] using
      (CoefficientArray.support_constantHom_subset (ordinaryGermAt b g))
  have hseries :
      Function.support S.coeff ⊆
        (AddSubmonoid.closure (Function.support Θ.coeff) : Set (FlagExponent m)) := by
    simpa [S] using constantSeries_support_subset_closure (binomialCoefficient α) Θ
  obtain ⟨u, hu, d, hd, hsum⟩ :=
    CoefficientArray.support_mul_subset (M * C) S hν
  obtain ⟨a, ha, c, hc, hsum'⟩ :=
    CoefficientArray.support_mul_subset M C hu
  have ha' : a = shift := Set.mem_singleton_iff.mp (hmonomial ha)
  have hc' : c = 0 := Set.mem_singleton_iff.mp (hconstant hc)
  have hd' : d ∈ (AddSubmonoid.closure (Function.support Θ.coeff) : Set (FlagExponent m)) :=
    hseries hd
  have hsum'' : a + c = u := by simpa using hsum'
  refine ⟨shift, ?_, d, hd', ?_⟩
  · simpa [shift]
  calc
    shift + d = (a + c) + d := by rw [ha', hc']; simp
    _ = u + d := by rw [hsum'']
    _ = ν := hsum

end Hilbert16.AdditiveA
