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
# The support of the logarithm ratio of two primary clocks
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology Pointwise

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

private theorem coeff_sub (a b : FlagArray m n b) (ν : FlagExponent m) :
    (a - b).coeff ν = a.coeff ν - b.coeff ν := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  change (a + -b).coeff ν = a.coeff ν + (-b.coeff ν)
  rw [Retest.CoefficientArray.coeff_add, Retest.CoefficientArray.coeff_neg]
  rfl

private theorem coeff_add (a b : FlagArray m n b) (ν : FlagExponent m) :
    (a + b).coeff ν = a.coeff ν + b.coeff ν := rfl

private theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → FlagArray m n b) (ν : FlagExponent m) :
    (∑ j ∈ s, f j).coeff ν = ∑ j ∈ s, (f j).coeff ν := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      change (0 : FlagArray m n b).coeff ν = 0
      rw [Retest.CoefficientArray.coeff_zero]
      rfl
  | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has]
      change (f a + ∑ j ∈ s, f j).coeff ν = (f a).coeff ν + ∑ j ∈ s, (f j).coeff ν
      rw [coeff_add, ih]

private theorem support_flagConstant_subset (g : Space n → ℂ) :
    Function.support (flagConstant m (b := b) g).coeff ⊆ {0} :=
  CoefficientArray.support_constantHom_subset (ordinaryGermAt b g)

private theorem support_flagMonomial_subset (ν : Space m) :
    Function.support (flagMonomial m (b := b) ν).coeff ⊆ {exponentOfCoordinates m ν} :=
  CoefficientArray.support_single_subset (exponentOfCoordinates m ν) 1

private theorem support_formalScale_subset (j : Fin m) :
    Function.support (formalScale D j).coeff ⊆ {exponentOfCoordinates m (-F.coefficient j)} := by
  intro ν hν
  obtain ⟨α, hα, β, hβ, rfl⟩ := Retest.CoefficientArray.support_mul_subset _ _ hν
  have hα' : α = exponentOfCoordinates m (-F.coefficient j) := support_flagMonomial_subset (-F.coefficient j) hα
  have hβ' : β = 0 := support_flagConstant_subset _ hβ
  subst hα'
  subst hβ'
  simp

private theorem support_flagConstant_mul_formalScale_subset (g : Space n → ℂ) (j : Fin m) :
    Function.support (flagConstant m (b := b) g * formalScale D j).coeff ⊆
      {exponentOfCoordinates m (-F.coefficient j)} := by
  intro ν hν
  obtain ⟨α, hα, β, hβ, rfl⟩ := Retest.CoefficientArray.support_mul_subset _ _ hν
  have hα' : α = 0 := support_flagConstant_subset g hα
  have hβ' : β = exponentOfCoordinates m (-F.coefficient j) := support_formalScale_subset j hβ
  subst hα'
  subst hβ'
  simp

private theorem support_pow_subset_closure (x : FlagArray m n b) (k : ℕ) :
    Function.support (x ^ k).coeff ⊆
      (AddSubmonoid.closure (Function.support x.coeff) : Set (FlagExponent m)) := by
  induction k with
  | zero =>
      intro ν hν
      have h1 : (x ^ 0).coeff = (1 : FlagArray m n b).coeff := rfl
      change (1 : FlagArray m n b).coeff ν ≠ 0 at hν
      rw [Retest.CoefficientArray.coeff_one] at hν
      have hz : ν = 0 := by
        by_contra hne
        simp only [hne, ite_false] at hν
        exact hν rfl
      subst hz
      exact AddSubmonoid.zero_mem _
  | succ k ih =>
      intro ν hν
      have hpow : (x ^ (k + 1)).coeff = (x ^ k * x).coeff := by rw [pow_succ]
      rw [hpow] at hν
      obtain ⟨α, hα, β, hβ, rfl⟩ := Retest.CoefficientArray.support_mul_subset (x ^ k) x hν
      exact AddSubmonoid.add_mem _ (ih hα) (AddSubmonoid.subset_closure hβ)

private theorem support_germSum_subset {ι : Type*} (c : ι → ComplexOrdinaryGerm b)
    (M : ι → FlagArray m n b) :
    Function.support (germSum c M).coeff ⊆ ⋃ i, Function.support (M i).coeff := by
  intro ν hν
  unfold germSum arrayOfCoeff at hν
  split_ifs at hν with h
  · obtain ⟨i, hi⟩ : ∃ i, (M i).coeff ν ≠ 0 := by
      by_contra! hall
      have hzero : (∑ᶠ i, c i * (M i).coeff ν) = 0 :=
        finsum_eq_zero_of_forall_eq_zero fun i => by simp [hall i]
      exact hν hzero
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  · exact False.elim (hν rfl)

private theorem support_constantSeries_subset (c : ℕ → ℂ) (x : FlagArray m n b) :
    Function.support (constantSeries c x).coeff ⊆
      (AddSubmonoid.closure (Function.support x.coeff) : Set (FlagExponent m)) := by
  intro ν hν
  have hsub := support_germSum_subset (fun j => ordinaryGermAt b fun _ => c j) (fun j => x ^ j) hν
  rcases Set.mem_iUnion.1 hsub with ⟨j, hj⟩
  exact support_pow_subset_closure x j hj

/-- The difference of the logarithms of two primary clocks is supported on `0`, on the
shifts `-F_j` of the nodes where their leading log formulas differ, and on the additive
closures of their unit parts. -/
theorem formalClockLog_sub_support {r : ℕ} {primary : Fin r → PrimaryCombination D} (i i' : Fin r) :
    Function.support (formalClockLog D (ClockExpression.primary (primary := primary) i) -
        formalClockLog D (ClockExpression.primary (primary := primary) i')).coeff ⊆
      {0} ∪ {ν | ∃ j, F.coefficient (primaryLead (primary i)) j ≠
          F.coefficient (primaryLead (primary i')) j ∧ ν = exponentOfCoordinates m (-F.coefficient j)} ∪
        ((AddSubmonoid.closure (Function.support (primaryUnitPart D (primary i)).coeff) :
          Set (FlagExponent m)) ∪
         (AddSubmonoid.closure (Function.support (primaryUnitPart D (primary i')).coeff) :
          Set (FlagExponent m))) := by
  intro ν hν
  let C1 := flagConstant m (b := b) (fun t => ((Real.log ((primary i).coefficient (primaryLead (primary i))) +
      D.background t (primaryLead (primary i)) : ℝ) : ℂ))
  let S1 := ∑ j, flagConstant m (b := b) (fun _ => (F.coefficient (primaryLead (primary i)) j : ℂ)) * formalScale D j
  let U1 := constantSeries logCoefficient (primaryUnitPart D (primary i))
  let C2 := flagConstant m (b := b) (fun t => ((Real.log ((primary i').coefficient (primaryLead (primary i'))) +
      D.background t (primaryLead (primary i')) : ℝ) : ℂ))
  let S2 := ∑ j, flagConstant m (b := b) (fun _ => (F.coefficient (primaryLead (primary i')) j : ℂ)) * formalScale D j
  let U2 := constantSeries logCoefficient (primaryUnitPart D (primary i'))
  have h_eq : (formalClockLog D (ClockExpression.primary (primary := primary) i) -
      formalClockLog D (ClockExpression.primary (primary := primary) i')).coeff ν =
      ((C1.coeff ν + S1.coeff ν) + U1.coeff ν) - ((C2.coeff ν + S2.coeff ν) + U2.coeff ν) := by
    change (((C1 + S1) + U1) - ((C2 + S2) + U2)).coeff ν = _
    rw [coeff_sub, coeff_add, coeff_add, coeff_add, coeff_add]
  change (formalClockLog D (ClockExpression.primary (primary := primary) i) -
      formalClockLog D (ClockExpression.primary (primary := primary) i')).coeff ν ≠ 0 at hν
  rw [h_eq] at hν
  by_cases hU1 : U1.coeff ν ≠ 0
  · right
    left
    exact support_constantSeries_subset logCoefficient (primaryUnitPart D (primary i)) hU1
  by_cases hU2 : U2.coeff ν ≠ 0
  · right
    right
    exact support_constantSeries_subset logCoefficient (primaryUnitPart D (primary i')) hU2
  by_cases hC1 : C1.coeff ν ≠ 0
  · left
    left
    exact support_flagConstant_subset _ hC1
  by_cases hC2 : C2.coeff ν ≠ 0
  · left
    left
    exact support_flagConstant_subset _ hC2
  push Not at hU1 hU2 hC1 hC2
  have hS : S1.coeff ν ≠ S2.coeff ν := by
    intro hS_eq
    rw [hC1, hC2, hU1, hU2, hS_eq] at hν
    simp at hν
  rw [coeff_finset_sum, coeff_finset_sum] at hS
  obtain ⟨j, _, hj⟩ : ∃ j ∈ Finset.univ,
      (flagConstant m (b := b) (fun _ => (F.coefficient (primaryLead (primary i)) j : ℂ)) * formalScale D j).coeff ν ≠
      (flagConstant m (b := b) (fun _ => (F.coefficient (primaryLead (primary i')) j : ℂ)) * formalScale D j).coeff ν := by
    by_contra! hall
    exact hS (Finset.sum_congr rfl hall)
  have hj_coeff_ne : F.coefficient (primaryLead (primary i)) j ≠ F.coefficient (primaryLead (primary i')) j := by
    intro heq
    have : (fun _ : Space n => (F.coefficient (primaryLead (primary i)) j : ℂ)) =
        (fun _ => (F.coefficient (primaryLead (primary i')) j : ℂ)) := by
      funext _
      rw [heq]
    rw [this] at hj
    exact hj rfl
  have hj_supp : ν = exponentOfCoordinates m (-F.coefficient j) := by
    by_cases hX : (flagConstant m (b := b) (fun _ => (F.coefficient (primaryLead (primary i)) j : ℂ)) * formalScale D j).coeff ν ≠ 0
    · exact support_flagConstant_mul_formalScale_subset _ j hX
    · push Not at hX
      have hY : (flagConstant m (b := b) (fun _ => (F.coefficient (primaryLead (primary i')) j : ℂ)) * formalScale D j).coeff ν ≠ 0 := by
        intro hY_zero
        rw [hX, hY_zero] at hj
        exact hj rfl
      exact support_flagConstant_mul_formalScale_subset _ j hY
  left
  right
  exact ⟨j, hj_coeff_ne, hj_supp⟩

end Hilbert16.AdditiveA
