import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.SupportAlgebra
/-! # The flag evaluation of a sum -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {E : FlagChartExtension C}

namespace FlagPresentation

/-- Lexicographic exponent vectors add coordinatewise. -/
private theorem flagAdd_exponentOfCoordinates_add : ∀ (m : ℕ) (x y : Space m),
    exponentOfCoordinates m (x + y) = exponentOfCoordinates m x + exponentOfCoordinates m y
  | 0, _, _ => rfl
  | m + 1, x, y => by
    have h := flagAdd_exponentOfCoordinates_add m (Fin.tail x) (Fin.tail y)
    change toLex (x 0 + y 0, exponentOfCoordinates m (Fin.tail x + Fin.tail y)) =
      toLex (x 0, exponentOfCoordinates m (Fin.tail x)) +
        toLex (y 0, exponentOfCoordinates m (Fin.tail y))
    rw [h]
    rfl

/-- The exponent map on coordinate vectors, as an additive homomorphism. -/
private def flagAdd_expHom (m : ℕ) : Space m →+ FlagExponent m where
  toFun := exponentOfCoordinates m
  map_zero' := exponentOfCoordinates_zero m
  map_add' := flagAdd_exponentOfCoordinates_add m

/-- The product exponent is the sum of the exponents with multiplicities. -/
private theorem flagAdd_productExponent_eq (P : FlagPresentation E) (β : Fin P.count → ℕ) :
    P.productExponent β = ∑ t, β t • exponentOfCoordinates m (P.exponent t) := by
  have h : P.productExponent β = flagAdd_expHom m (∑ t, (β t : ℝ) • P.exponent t) := rfl
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Nat.cast_smul_eq_nsmul ℝ (β t) (P.exponent t), map_nsmul]
  rfl

/-- The product exponent lies in the additive closure of the exponents. -/
private theorem flagAdd_productExponent_mem (P : FlagPresentation E) (β : Fin P.count → ℕ) :
    P.productExponent β ∈ AddSubmonoid.closure
      (Set.range fun t => exponentOfCoordinates m (P.exponent t)) := by
  rw [flagAdd_productExponent_eq P β]
  refine AddSubmonoid.sum_mem _ fun t _ => AddSubmonoid.nsmul_mem _ ?_ _
  exact AddSubmonoid.subset_closure (Set.mem_range_self t)

/-- Every small argument's first index lies before the top index. -/
private theorem flagAdd_early (P : FlagPresentation E) (t : Fin P.count) : P.Early m t := by
  classical
  unfold FlagPresentation.Early
  by_contra hlt
  have hall : ∀ l : Fin m, P.exponent t l = 0 := by
    intro l
    by_contra hne
    apply hlt
    unfold flagFirstIndex
    have hex : ∃ l' : ℕ, ∃ hl : l' < m, P.exponent t ⟨l', hl⟩ ≠ 0 :=
      ⟨l.val, l.isLt, hne⟩
    rw [dif_pos hex]
    exact lt_of_le_of_lt (Nat.find_min' hex (m := l.val) ⟨l.isLt, hne⟩) l.isLt
  have hzero : P.exponent t = 0 := funext hall
  have hpos := P.exponent_positive t
  rw [hzero, exponentOfCoordinates_zero] at hpos
  exact lt_irrefl _ hpos

/-- The multi-indices of a fixed product exponent form a finite set. -/
private theorem flagAdd_fiber_finite (P : FlagPresentation E) (ν : FlagExponent m) :
    {β : Fin P.count → ℕ | P.productExponent β = ν}.Finite := by
  refine (P.matches_finite m le_rfl (exponentCoordinates m ν)).subset ?_
  intro β hβ
  have hβ' : P.productExponent β = ν := hβ
  show P.Matches m le_rfl (exponentCoordinates m ν) β
  unfold FlagPresentation.Matches
  refine ⟨fun t ht => absurd (flagAdd_early P t) ht, fun l => ?_⟩
  unfold FlagPresentation.productExponent at hβ'
  have hx := congrArg (exponentCoordinates m) hβ'
  rw [exponentCoordinates_ofCoordinates] at hx
  have hl := congrFun hx l
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hl
  exact hl

/-- The coefficient function of the flag evaluation, before the array is formed. -/
private def flagCoeff (P : FlagPresentation E) (f : (Fin P.count → ℂ) × ComplexSpace n → ℂ) :
    FlagExponent m → ComplexOrdinaryGerm b := by
  classical
  exact fun ν => ∑ᶠ β : Fin P.count → ℕ,
    if P.productExponent β = ν then P.smallCoeffGerm f β * ∏ t, P.factorGerm t ^ β t else 0

/-- The flag evaluation is the array of its coefficient function. -/
private theorem flagEvaluation_eq_flagCoeff (P : FlagPresentation E)
    (f : (Fin P.count → ℂ) × ComplexSpace n → ℂ) :
    P.flagEvaluation f = arrayOfCoeff (flagCoeff P f) := rfl

/-- Only finitely many multi-indices contribute to a fixed coefficient. -/
private theorem flagAdd_support_finite (P : FlagPresentation E) (ν : FlagExponent m)
    (X : (Fin P.count → ℕ) → ComplexOrdinaryGerm b) :
    (Function.support fun β => if P.productExponent β = ν then X β else 0).Finite := by
  apply (flagAdd_fiber_finite P ν).subset
  intro β hβ
  rw [Function.mem_support] at hβ
  by_contra h
  apply hβ
  simp only [Set.mem_setOf_eq] at h
  simp [h]

/-- The support of the coefficient function lies in the additive closure of the exponents,
hence is prefix-left finite. -/
private theorem flagCoeff_prefixLeftFinite (P : FlagPresentation E)
    (f : (Fin P.count → ℂ) × ComplexSpace n → ℂ) :
    PrefixLeftFinite (Function.support (flagCoeff P f)) := by
  refine (Hilbert16.Retest.PrefixLeftFinite.addSubmonoid_closure
    (Hilbert16.Retest.PrefixLeftFinite.of_finite
      (Set.finite_range fun t => exponentOfCoordinates m (P.exponent t))) ?_).mono ?_
  · rintro _ ⟨t, rfl⟩
    exact P.exponent_positive t
  · intro ν hν
    rw [Function.mem_support] at hν
    by_contra hcon
    apply hν
    unfold flagCoeff
    apply finsum_eq_zero_of_forall_eq_zero
    intro β
    by_cases h : P.productExponent β = ν
    · exact (hcon (by rw [← h]; exact flagAdd_productExponent_mem P β)).elim
    · exact if_neg h

/-- A Taylor coefficient of a small-analytic function is real-analytic in the ordinary
variables at the base point. -/
private theorem flagAdd_taylor_analytic (P : FlagPresentation E)
    {f : (Fin P.count → ℂ) × ComplexSpace n → ℂ} (hf : P.SmallAnalytic f)
    (β : Fin P.count → ℕ) :
    AnalyticAt ℝ (fun t : Space n => smallTaylorCoeff f (0, complexify t) β) b := by
  obtain ⟨ρ, V, hρ, _, hbV, hfa⟩ := hf
  have hD : AnalyticAt ℂ (iteratedFDeriv ℂ (multiIndexList β).length f) (0, complexify b) :=
    (hfa.iteratedFDeriv (multiIndexList β).length) (0, complexify b)
      ⟨Metric.mem_ball_self hρ, hbV⟩
  have hL : AnalyticAt ℂ (fun z => smallTaylorCoeff f z β) (0, complexify b) :=
    (((ContinuousMultilinearMap.apply ℂ (fun _ : Fin (multiIndexList β).length =>
        (Fin P.count → ℂ) × ComplexSpace n) ℂ
        (fun r => ((Pi.single ((multiIndexList β).get r) 1 : Fin P.count → ℂ),
          (0 : ComplexSpace n)))).analyticAt _).comp hD).div_const
  let cx : Space n →L[ℝ] ComplexSpace n :=
    ContinuousLinearMap.pi fun j => Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)
  let Φ : Space n →L[ℝ] (Fin P.count → ℂ) × ComplexSpace n :=
    (ContinuousLinearMap.inr ℝ (Fin P.count → ℂ) (ComplexSpace n)).comp cx
  have hΦ : ∀ t : Space n, Φ t = (0, complexify t) := by
    intro t
    refine Prod.ext rfl (funext fun j => ?_)
    simp [Φ, cx, complexify]
  have hΦb : AnalyticAt ℝ (fun z => smallTaylorCoeff f z β) (Φ b) := by
    rw [hΦ b]
    exact hL.restrictScalars
  have key : (fun t : Space n => smallTaylorCoeff f (0, complexify t) β) =
      (fun z => smallTaylorCoeff f z β) ∘ Φ := by
    funext t
    rw [Function.comp_apply, hΦ t]
  rw [key]
  exact hΦb.comp (Φ.analyticAt b)

/-- Taylor coefficients of a sum, at a point where both summands are analytic. -/
private theorem flagAdd_smallTaylorCoeff_add {p : ℕ} (f g : (Fin p → ℂ) × ComplexSpace n → ℂ)
    (y : (Fin p → ℂ) × ComplexSpace n) (β : Fin p → ℕ)
    (hf : AnalyticAt ℂ f y) (hg : AnalyticAt ℂ g y) :
    smallTaylorCoeff (fun z => f z + g z) y β = smallTaylorCoeff f y β + smallTaylorCoeff g y β := by
  unfold smallTaylorCoeff
  rw [show (fun z => f z + g z) = f + g from rfl,
    iteratedFDeriv_add_apply (i := (multiIndexList β).length) hf.contDiffAt hg.contDiffAt,
    ← add_div]
  rfl

/-- An ordinary germ of a function analytic at the base point is the germ of its representative. -/
private theorem ordinaryGermAt_eq_ofFun_of_analytic {g : Space n → ℂ} (h : AnalyticAt ℝ g b) :
    ordinaryGermAt b g = ComplexOrdinaryGerm.ofFun g h := by
  unfold ordinaryGermAt
  rw [dif_pos h]

/-- The coefficient germs of a sum are the sums of the coefficient germs. -/
private theorem flagAdd_smallCoeffGerm (P : FlagPresentation E)
    {f g : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : P.SmallAnalytic f) (hg : P.SmallAnalytic g) (β : Fin P.count → ℕ) :
    P.smallCoeffGerm (fun y => f y + g y) β = P.smallCoeffGerm f β + P.smallCoeffGerm g β := by
  have hA := flagAdd_taylor_analytic P hf β
  have hB := flagAdd_taylor_analytic P hg β
  obtain ⟨ρ, Vf, hρ, hVf, hbf, hfa⟩ := hf
  obtain ⟨σ, Vg, hσ, hVg, hbg, hga⟩ := hg
  have hcont : Continuous fun t : Space n => complexify t := by
    unfold complexify
    exact continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
  have hopen : IsOpen ((fun t : Space n => complexify t) ⁻¹' (Vf ∩ Vg)) :=
    (hVf.inter hVg).preimage hcont
  have hmem : b ∈ (fun t : Space n => complexify t) ⁻¹' (Vf ∩ Vg) :=
    (⟨hbf, hbg⟩ : complexify b ∈ Vf ∩ Vg)
  have hEq : (fun t : Space n => smallTaylorCoeff (fun y => f y + g y) (0, complexify t) β) =ᶠ[nhds b]
      (fun t : Space n => smallTaylorCoeff f (0, complexify t) β +
        smallTaylorCoeff g (0, complexify t) β) := by
    filter_upwards [hopen.mem_nhds hmem] with t ht
    obtain ⟨ht1, ht2⟩ : complexify t ∈ Vf ∧ complexify t ∈ Vg := ht
    exact flagAdd_smallTaylorCoeff_add f g (0, complexify t) β
      (hfa (0, complexify t) ⟨Metric.mem_ball_self hρ, ht1⟩)
      (hga (0, complexify t) ⟨Metric.mem_ball_self hσ, ht2⟩)
  have hsum : AnalyticAt ℝ
      (fun t : Space n => smallTaylorCoeff (fun y => f y + g y) (0, complexify t) β) b :=
    (hA.add hB).congr hEq.symm
  unfold FlagPresentation.smallCoeffGerm
  rw [ordinaryGermAt_eq_ofFun_of_analytic hsum, ordinaryGermAt_eq_ofFun_of_analytic hA,
    ordinaryGermAt_eq_ofFun_of_analytic hB]
  apply Subtype.ext
  exact (Germ.coe_eq.mpr hEq).trans (Germ.coe_add
    (fun t : Space n => smallTaylorCoeff f (0, complexify t) β)
    (fun t : Space n => smallTaylorCoeff g (0, complexify t) β))

/-- `arrayOfCoeff` is additive on prefix-left-finite coefficient functions. -/
private theorem flagAdd_arrayOfCoeff_add {R : Type*} [Ring R] {a c : FlagExponent m → R}
    (ha : PrefixLeftFinite (Function.support a))
    (hc : PrefixLeftFinite (Function.support c)) :
    arrayOfCoeff (fun ν => a ν + c ν) = arrayOfCoeff a + arrayOfCoeff c := by
  have hac : PrefixLeftFinite (Function.support fun ν => a ν + c ν) :=
    (ha.union hc).mono (Function.support_add a c)
  unfold arrayOfCoeff
  rw [dif_pos hac, dif_pos ha, dif_pos hc]
  apply CoefficientArray.ext
  rw [CoefficientArray.coeff_add]
  rfl

/-- The coefficient function is additive on small-analytic functions. -/
private theorem flagCoeff_add (P : FlagPresentation E)
    {f g : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : P.SmallAnalytic f) (hg : P.SmallAnalytic g) (ν : FlagExponent m) :
    flagCoeff P (fun y => f y + g y) ν = flagCoeff P f ν + flagCoeff P g ν := by
  unfold flagCoeff
  rw [← finsum_add_distrib
    (flagAdd_support_finite P ν fun β => P.smallCoeffGerm f β * ∏ t, P.factorGerm t ^ β t)
    (flagAdd_support_finite P ν fun β => P.smallCoeffGerm g β * ∏ t, P.factorGerm t ^ β t)]
  apply finsum_congr
  intro β
  by_cases h : P.productExponent β = ν
  · rw [if_pos h, if_pos h, if_pos h, flagAdd_smallCoeffGerm P hf hg β, add_mul]
  · rw [if_neg h, if_neg h, if_neg h, add_zero]

/- Proof sketch. Taylor coefficients are additive (`iteratedFDeriv_add`), germs too; `arrayOfCoeff` of a sum of
prefix-left-finite coefficient functions. -/
/-- The flag evaluation is additive on small-analytic functions. -/
theorem flagEvaluation_add (P : FlagPresentation E) {f g : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : P.SmallAnalytic f) (hg : P.SmallAnalytic g) :
    P.flagEvaluation (fun y => f y + g y) = P.flagEvaluation f + P.flagEvaluation g := by
  rw [flagEvaluation_eq_flagCoeff, flagEvaluation_eq_flagCoeff, flagEvaluation_eq_flagCoeff,
    ← flagAdd_arrayOfCoeff_add (flagCoeff_prefixLeftFinite P f) (flagCoeff_prefixLeftFinite P g)]
  exact congrArg arrayOfCoeff (funext fun ν => flagCoeff_add P hf hg ν)

end FlagPresentation

end Hilbert16.OneRateLayers
