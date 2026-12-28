import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Hilbert16.Preparation.GermCoordinateEquiv
import Hilbert16.Preparation.GermLocalRing
import Hilbert16.Preparation.GermMonomialDivision
import Hilbert16.Preparation.GermRegularQuotient
import Hilbert16.Preparation.Germs
import Hilbert16.Preparation.RegularLastCoordinate
import Hilbert16.Preparation.Statements
/-!
# Noetherianity of real analytic germ rings

In dimension zero every function is constant. In higher dimensions,
Weierstrass division makes a regular principal quotient finite over the
parameter-germ ring. An invertible linear change of coordinates makes any
nonzero germ regular, allowing induction on the dimension.
-/

namespace Hilbert16.Preparation

open Filter
open scoped Topology

/-- The ring of zero-dimensional real analytic germs is Noetherian. -/
theorem analyticGerm_zero_isNoetherian : IsNoetherianRing (AnalyticGerm 0) := by
  apply isNoetherianRing_of_surjective ℝ (AnalyticGerm 0) (analyticGermConst 0)
  intro a
  rcases a with ⟨a, g, hg, rfl⟩
  refine ⟨g 0, ?_⟩
  apply Subtype.ext
  change ((fun _ : Space 0 => g 0) : Germ (𝓝 (0 : Space 0)) ℝ) =
    (g : Germ (𝓝 (0 : Space 0)) ℝ)
  exact Germ.coe_eq.mpr (Filter.Eventually.of_forall fun x =>
    congrArg g (Subsingleton.elim (0 : Space 0) x))

/-- The ring of real analytic germs in finitely many variables is Noetherian. -/
theorem analyticGerm_isNoetherian (n : ℕ) : IsNoetherianRing (AnalyticGerm n) := by
  classical
  induction n with
  | zero => exact analyticGerm_zero_isNoetherian
  | succ n ih =>
    let : IsNoetherianRing (AnalyticGerm n) := ih
    apply (isNoetherianRing_iff_ideal_fg _).mpr
    intro I
    by_cases hI : I = ⊥
    · exact hI ▸ Submodule.fg_bot
    obtain ⟨a, ha, hane⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨f, hf, hfa⟩ := a.property
    have hrep : analyticGermOf f hf = a := Subtype.ext hfa
    have hfne : ¬ f =ᶠ[𝓝 (0 : Space (n + 1))] 0 := by
      intro hzero
      apply hane
      rw [← hrep]
      apply Subtype.ext
      exact Germ.coe_eq.mpr hzero
    obtain ⟨L, d, hfL, horder⟩ := AnalyticAt.exists_regularLastCoordinates hf hfne
    let e : AnalyticGerm (n + 1) ≃+* AnalyticGerm (n + 1) :=
      analyticGermCoordinateEquiv L
    have he : e a = analyticGermOf (fun z => f (L z)) hfL := by
      rw [← hrep]
      apply Subtype.ext
      rfl
    let J : Ideal (AnalyticGerm (n + 1)) := I.map e.toRingHom
    let P : Ideal (AnalyticGerm (n + 1)) :=
      Ideal.span {analyticGermOf (fun z => f (L z)) hfL}
    have hP : P ≤ J := by
      apply (Ideal.span_singleton_le_iff_mem J).mpr
      rw [← he]
      exact Ideal.mem_map_of_mem e.toRingHom ha
    let : Algebra (AnalyticGerm n) (AnalyticGerm (n + 1) ⧸ P) :=
      ((Ideal.Quotient.mk P).comp (analyticGermExtendLast n)).toAlgebra
    let : Module.Finite (AnalyticGerm n) (AnalyticGerm (n + 1) ⧸ P) :=
      analyticGerm_regularQuotient_finite hfL horder
    let : IsNoetherianRing (AnalyticGerm (n + 1) ⧸ P) :=
      IsNoetherianRing.of_finite (AnalyticGerm n) (AnalyticGerm (n + 1) ⧸ P)
    have hJ : J.FG := by
      apply Ideal.fg_of_fg_map_of_fg_inf_ker_of_surjective
        (f := Ideal.Quotient.mk P)
      · exact Ideal.fg_of_isNoetherianRing _
      · rw [Ideal.mk_ker, inf_eq_right.mpr hP]
        exact Submodule.fg_span_singleton _
      · exact Ideal.Quotient.mk_surjective
    simpa only [J, RingEquiv.toRingHom_eq_coe, Ideal.map_of_equiv]
      using hJ.map e.symm.toRingHom

end Hilbert16.Preparation
