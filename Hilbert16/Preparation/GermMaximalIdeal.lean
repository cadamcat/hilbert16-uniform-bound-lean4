import Mathlib.RingTheory.Finiteness.Defs
import Hilbert16.Preparation.GermLocalRing
import Hilbert16.Preparation.Germs
import Hilbert16.Preparation.Hadamard
import Hilbert16.Preparation.Statements
/-!
# Coordinate generators of the analytic germ maximal ideal

Analytic Hadamard factorization expresses every germ vanishing at the origin
as a sum of coordinate germs multiplied by analytic germs. Hence these finitely
many coordinates generate the maximal ideal.
-/

namespace Hilbert16.Preparation

open Set Filter
open scoped Topology BigOperators

/-- The germ of a coordinate function. -/
def coordinateGerm {n : ℕ} (i : Fin n) : AnalyticGerm n :=
  analyticGermOf (fun x => x i) ((ContinuousLinearMap.proj i : Space n →L[ℝ] ℝ).analyticAt 0)

@[simp]
theorem analyticGermValue_coordinate {n : ℕ} (i : Fin n) :
    analyticGermValue n (coordinateGerm i) = 0 := rfl

/-- The coordinate germs generate the maximal ideal of the analytic germ ring. -/
theorem analyticGerm_maximalIdeal_eq_span (n : ℕ) :
    IsLocalRing.maximalIdeal (AnalyticGerm n) =
      Ideal.span (Set.range (coordinateGerm (n := n))) := by
  classical
  apply le_antisymm
  · rintro ⟨a, f, hf, rfl⟩ ha
    have hf0 : f 0 = 0 := (analyticGerm_mem_maximalIdeal_iff _).mp ha
    obtain ⟨g, hg, hfactor⟩ := AnalyticAt.exists_coordinateFactors hf hf0
    have hfun : (∑ i : Fin n, fun x : Space n => x i * g i x) =
        (fun x : Space n => ∑ i : Fin n, x i * g i x) := by
      funext x
      simp only [Finset.sum_apply]
    have heq : analyticGermOf f hf =
        ∑ i : Fin n, coordinateGerm i * analyticGermOf (g i) (hg i) := by
      apply Subtype.ext
      calc
        _ = ((fun x : Space n => ∑ i : Fin n, x i * g i x) : Germ (𝓝 (0 : Space n)) ℝ) :=
          Germ.coe_eq.mpr hfactor
        _ = ∑ i : Fin n, ((fun x : Space n => x i * g i x) : Germ (𝓝 (0 : Space n)) ℝ) := by
          rw [← hfun]
          exact map_sum (Germ.coeRingHom (R := ℝ) (𝓝 (0 : Space n))) _ _
        _ = _ := by
          change _ = (analyticGermRing n).subtype
            (∑ i : Fin n, coordinateGerm i * analyticGermOf (g i) (hg i))
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro i _
          rfl
    change analyticGermOf f hf ∈ Ideal.span (Set.range (coordinateGerm (n := n)))
    rw [heq]
    apply Submodule.sum_mem
    intro i _
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_range_self (x := i))
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (analyticGerm_mem_maximalIdeal_iff _).mpr (analyticGermValue_coordinate i)

/-- The maximal ideal of real analytic germs is finitely generated. -/
theorem analyticGerm_maximalIdeal_fg (n : ℕ) :
    (IsLocalRing.maximalIdeal (AnalyticGerm n)).FG := by
  apply Submodule.fg_def.mpr
  exact ⟨Set.range (coordinateGerm (n := n)), Set.finite_range _,
    (analyticGerm_maximalIdeal_eq_span n).symm⟩

end Hilbert16.Preparation
