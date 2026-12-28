import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-!
# The support of the logarithm of a primary clock
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology Pointwise

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/- Proof sketch. `formalClockLog D (.primary i) = flagConstant _ + ∑ j, flagConstant (F_{i₀ j}) * formalScale D j +
constantSeries _ Θ`. The constant is supported on `0`; a term with `F_{i₀ j} = 0` is `0`
(`flagConstant_zero`); otherwise `flagConstant _ * (flagMonomial (-F_j) * flagConstant _)` is supported on
`exponentOfCoordinates m (-F_j)` (`support_mul_subset`, `0 + μ = μ`); the series is supported in the closure
(as in `formalClockPower_support`). Supports of sums lie in unions (`Function.support_add`,
`Function.support_finset_sum` for coefficients). -/
private theorem flagConstant_zero_proof :
    flagConstant m (b := b) (fun _ : Space n => (0 : ℂ)) = (0 : FlagArray m n b) := by
  unfold flagConstant ordinaryGermAt
  have hzero : AnalyticAt ℝ (fun _ : Space n => (0 : ℂ)) b := analyticAt_const
  rw [dif_pos hzero]
  have hgerm :
      (ComplexOrdinaryGerm.ofFun (fun _ : Space n => (0 : ℂ)) hzero :
        ComplexOrdinaryGerm b) = 0 := by
    apply Subtype.ext
    change ((fun _ : Space n => (0 : ℂ)) : Germ (𝓝 b) ℂ) = 0
    rw [← Filter.Germ.coe_zero, Filter.Germ.coe_eq]
    exact Filter.Eventually.of_forall (fun _ => rfl)
  rw [hgerm, map_zero]

private theorem support_flagConstant_subset (g : Space n → ℂ) :
    Function.support (flagConstant m (b := b) g).coeff ⊆ {0} := by
  unfold flagConstant
  exact CoefficientArray.support_constantHom_subset _

private theorem support_flagMonomial_subset (v : Space m) :
    Function.support (flagMonomial m (b := b) v).coeff ⊆ {exponentOfCoordinates m v} := by
  unfold flagMonomial CoefficientArray.monomial
  change Function.support
    (CoefficientArray.single (exponentOfCoordinates m v) (1 : ComplexOrdinaryGerm b)).coeff ⊆ _
  exact CoefficientArray.support_single_subset _ _

private theorem support_mul_singleton {x y : FlagExponent m}
    (a c : FlagArray m n b)
    (ha : Function.support a.coeff ⊆ {x})
    (hc : Function.support c.coeff ⊆ {y}) :
    Function.support (a * c).coeff ⊆ {x + y} := by
  intro ν hν
  obtain ⟨u, hu, v, hv, huv⟩ := CoefficientArray.support_mul_subset a c hν
  have hu' : u = x := Set.mem_singleton_iff.mp (ha hu)
  have hv' : v = y := Set.mem_singleton_iff.mp (hc hv)
  exact Set.mem_singleton_iff.mpr (by simpa [hu', hv'] using huv.symm)

private theorem support_formalScale_subset (j : Fin m) :
    Function.support (formalScale D j).coeff ⊆
      {exponentOfCoordinates m (-F.coefficient j)} := by
  unfold formalScale
  have h := support_mul_singleton (flagMonomial m (b := b) (-F.coefficient j))
    (flagConstant m (b := b) (fun t => (Real.exp (D.background t j) : ℂ)))
    (support_flagMonomial_subset _) (support_flagConstant_subset _)
  simpa using h

private theorem support_power_subset_closure (x : FlagArray m n b) (q : ℕ) :
    Function.support (x ^ q).coeff ⊆
      (AddSubmonoid.closure (Function.support x.coeff) : Set (FlagExponent m)) := by
  induction q with
  | zero =>
      intro ν hν
      rw [pow_zero] at hν
      have hν0 : ν = 0 := by
        by_contra hν0
        apply hν
        rw [CoefficientArray.coeff_one, if_neg hν0]
      rw [hν0]
      exact (AddSubmonoid.closure (Function.support x.coeff)).zero_mem
  | succ q ih =>
      intro ν hν
      rw [pow_succ] at hν
      obtain ⟨u, hu, v, hv, huv⟩ :=
        CoefficientArray.support_mul_subset (x ^ q) x hν
      rw [← huv]
      exact (AddSubmonoid.closure (Function.support x.coeff)).add_mem
        (ih hu) (AddSubmonoid.subset_closure hv)

private theorem support_germSum_subset {ι : Type*}
    (c : ι → ComplexOrdinaryGerm b) (M : ι → FlagArray m n b) {S : Set (FlagExponent m)}
    (hM : ∀ j, Function.support (M j).coeff ⊆ S) :
    Function.support (germSum c M).coeff ⊆ S := by
  classical
  intro ν hν
  by_cases hlf : PrefixLeftFinite (Function.support (fun ν => ∑ᶠ j, c j * (M j).coeff ν))
  · simp only [germSum, arrayOfCoeff, dif_pos hlf, Function.mem_support] at hν
    have hex : ∃ j, c j * (M j).coeff ν ≠ 0 := by
      by_contra hnone
      push_neg at hnone
      apply hν
      exact finsum_eq_zero_of_forall_eq_zero hnone
    obtain ⟨j, hj⟩ := hex
    apply hM j
    change (M j).coeff ν ≠ 0
    intro hzero
    apply hj
    simp [hzero]
  · simp [germSum, arrayOfCoeff, hlf, Function.mem_support] at hν

private theorem support_constantSeries_subset (c : ℕ → ℂ) (x : FlagArray m n b) :
    Function.support (constantSeries c x).coeff ⊆
      (AddSubmonoid.closure (Function.support x.coeff) : Set (FlagExponent m)) := by
  unfold constantSeries
  apply support_germSum_subset
  intro j
  exact support_power_subset_closure x j

private theorem coeff_sum_local {ι : Type*} (s : Finset ι) (A : ι → FlagArray m n b)
    (ν : FlagExponent m) :
    (∑ j ∈ s, A j).coeff ν = ∑ j ∈ s, (A j).coeff ν := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert j s hj ih =>
      simp only [Finset.sum_insert hj, CoefficientArray.coeff_add, Pi.add_apply, ih]

/-- The logarithm of a primary clock is supported on `0`, on the shifts `-F_j` of the
nodes of the leading log formula, and on the additive closure of the unit part. -/
theorem formalClockLog_support {r : ℕ} {primary : Fin r → PrimaryCombination D} (i : Fin r) :
    Function.support (formalClockLog D (ClockExpression.primary (primary := primary) i)).coeff ⊆
      {0} ∪ {ν | ∃ j, F.coefficient (primaryLead (primary i)) j ≠ 0 ∧
          ν = exponentOfCoordinates m (-F.coefficient j)} ∪
        (AddSubmonoid.closure (Function.support (primaryUnitPart D (primary i)).coeff) :
          Set (FlagExponent m)) := by
  classical
  intro ν hν
  simp only [formalClockLog] at hν
  rcases Function.support_add _ _ hν with hleft | hseries
  · rcases Function.support_add _ _ hleft with hconstant | hsum
    · have hzero := support_flagConstant_subset _ hconstant
      exact Or.inl (Or.inl (Set.mem_singleton_iff.mp hzero))
    · have hsumcoeff :
          (∑ j : Fin m,
            flagConstant m (fun _ => (F.coefficient (primaryLead (primary i)) j : ℂ)) *
              formalScale D j).coeff ν ≠ 0 := Function.mem_support.mp hsum
      have hsumcoeff' :
          (∑ j : Fin m,
            (flagConstant m (fun _ => (F.coefficient (primaryLead (primary i)) j : ℂ)) *
              formalScale D j).coeff ν) ≠ 0 := by
        simpa only [coeff_sum_local] using hsumcoeff
      have hterm : ∃ j : Fin m,
          (flagConstant m (fun _ => (F.coefficient (primaryLead (primary i)) j : ℂ)) *
            formalScale D j).coeff ν ≠ 0 := by
        by_contra hnone
        push_neg at hnone
        apply hsumcoeff'
        exact Finset.sum_eq_zero (fun j _ => hnone j)
      obtain ⟨j, hj⟩ := hterm
      by_cases hcoef : F.coefficient (primaryLead (primary i)) j = 0
      · have hconstant_zero :
          flagConstant m (b := b)
            (fun _ => (F.coefficient (primaryLead (primary i)) j : ℂ)) =
              (0 : FlagArray m n b) := by
          have hfun :
              (fun _ : Space n => (F.coefficient (primaryLead (primary i)) j : ℂ)) =
                fun _ => (0 : ℂ) := by
            funext t
            simp [hcoef]
          rw [hfun, flagConstant_zero_proof]
        have hvanish :
            (flagConstant m (fun _ => (F.coefficient (primaryLead (primary i)) j : ℂ)) *
              formalScale D j).coeff ν = 0 := by
          rw [hconstant_zero, zero_mul]
          simp
        exact (hj hvanish).elim
      · have hsingleton :
            Function.support
                (flagConstant m (b := b)
                  (fun _ => (F.coefficient (primaryLead (primary i)) j : ℂ)) *
                  formalScale D j).coeff ⊆
              ({exponentOfCoordinates m (-F.coefficient j)} : Set (FlagExponent m)) := by
          have hs := support_mul_singleton (x := (0 : FlagExponent m))
            (y := exponentOfCoordinates m (-F.coefficient j))
            (flagConstant m (b := b)
              (fun _ => (F.coefficient (primaryLead (primary i)) j : ℂ)))
            (formalScale D j) (support_flagConstant_subset _) (support_formalScale_subset j)
          simpa using hs
        have hνsingleton :
            ν ∈ ({exponentOfCoordinates m (-F.coefficient j)} : Set (FlagExponent m)) :=
          hsingleton (Function.mem_support.mpr hj)
        exact Or.inl (Or.inr ⟨j, hcoef, Set.mem_singleton_iff.mp hνsingleton⟩)
  · exact Or.inr (support_constantSeries_subset logCoefficient
      (primaryUnitPart D (primary i)) hseries)

end Hilbert16.AdditiveA
