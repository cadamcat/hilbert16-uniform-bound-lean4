import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Tactic.Ring
import Hilbert16.Preparation.GermMaximalIdeal
import Hilbert16.Preparation.GermMonomialDivision
import Hilbert16.Preparation.GermWeierstrassDivision
import Hilbert16.Preparation.Germs
import Hilbert16.Preparation.Statements
/-!
# Finite generation of regular analytic germ quotients

The quotient by a germ of finite last-axis order is a finite module over
the ring of parameter germs. Lower powers of the last coordinate generate
the quotient by Weierstrass division.
-/

namespace Hilbert16.Preparation

open scoped BigOperators

/-- A regular principal quotient is finite over the parameter-germ ring. -/
theorem analyticGerm_regularQuotient_finite {n d : ℕ}
    {f : Space (n + 1) → ℝ} (hf : AnalyticAt ℝ f 0)
    (horder : analyticOrderAt (fun t : ℝ => f (Fin.snoc (0 : Space n) t)) 0 =
      (d : ℕ∞)) :
    let I : Ideal (AnalyticGerm (n + 1)) := Ideal.span {analyticGermOf f hf}
    letI : Algebra (AnalyticGerm n) (AnalyticGerm (n + 1) ⧸ I) :=
      ((Ideal.Quotient.mk I).comp (analyticGermExtendLast n)).toAlgebra
    Module.Finite (AnalyticGerm n) (AnalyticGerm (n + 1) ⧸ I) := by
  classical
  let I : Ideal (AnalyticGerm (n + 1)) := Ideal.span {analyticGermOf f hf}
  letI : Algebra (AnalyticGerm n) (AnalyticGerm (n + 1) ⧸ I) :=
    ((Ideal.Quotient.mk I).comp (analyticGermExtendLast n)).toAlgebra
  let v : Fin d → AnalyticGerm (n + 1) ⧸ I := fun k =>
    Ideal.Quotient.mk I (coordinateGerm (Fin.last n) ^ (k : ℕ))
  let L := Fintype.linearCombination (AnalyticGerm n) v
  have hL (c : Fin d → AnalyticGerm n) :
      L c = Ideal.Quotient.mk I
        (∑ k : Fin d, analyticGermExtendLast n (c k) *
          coordinateGerm (Fin.last n) ^ (k : ℕ)) := by
    change (∑ k : Fin d, c k • v k) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    change Ideal.Quotient.mk I (analyticGermExtendLast n (c k)) *
        Ideal.Quotient.mk I (coordinateGerm (Fin.last n) ^ (k : ℕ)) = _
    rw [map_mul]
  have hsurj : Function.Surjective L := by
    intro a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) a
    obtain ⟨q, c, hdiv⟩ := analyticGerm_weierstrassDivision hf horder b
    have hclass : Ideal.Quotient.mk I
        (∑ k : Fin d, analyticGermExtendLast n (c k) *
          coordinateGerm (Fin.last n) ^ (k : ℕ)) = Ideal.Quotient.mk I b := by
      apply Ideal.Quotient.eq.mpr
      apply Ideal.mem_span_singleton.mpr
      refine ⟨-q, ?_⟩
      rw [hdiv]
      ring
    exact ⟨c, (hL c).trans hclass⟩
  exact Module.Finite.of_surjective L hsurj

end Hilbert16.Preparation
