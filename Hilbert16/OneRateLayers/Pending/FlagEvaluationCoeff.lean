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
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.SupportAlgebra
/-! # The coefficients of the flag evaluation -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {E : FlagChartExtension C}

namespace FlagPresentation

/-! ### Complexification as a real-linear map -/

private def complexifyCLM (n : ℕ) : Space n →L[ℝ] ComplexSpace n where
  toFun := complexify
  map_add' := by intro x y; ext j; simp [complexify]
  map_smul' := by intro c x; ext j; simp [complexify]
  cont := by
    rw [continuous_pi_iff]
    intro j
    exact Complex.continuous_ofReal.comp (continuous_apply j)

private lemma analyticAt_complexify : AnalyticAt ℝ (fun t : Space n => complexify t) b :=
  (complexifyCLM n).analyticAt b

private lemma ordinaryGermAt_eq_ofFun {g : Space n → ℂ} (h : AnalyticAt ℝ g b) :
    ordinaryGermAt b g = ComplexOrdinaryGerm.ofFun g h := by
  unfold ordinaryGermAt
  rw [dif_pos h]

/-! ### Analyticity of the summands -/

private lemma analyticAt_smallTay (P : FlagPresentation E)
    {f : (Fin P.count → ℂ) × ComplexSpace n → ℂ} (hf : P.SmallAnalytic f)
    (β : Fin P.count → ℕ) :
    AnalyticAt ℝ (fun t : Space n => smallTaylorCoeff f (0, complexify t) β) b := by
  obtain ⟨ρ, V, hρ, hV, hbV, hfan⟩ := hf
  have hmem : ((0 : Fin P.count → ℂ), complexify b) ∈
      Metric.ball (0 : Fin P.count → ℂ) ρ ×ˢ V := ⟨by simpa using hρ, hbV⟩
  have hiter : AnalyticAt ℂ (iteratedFDeriv ℂ (multiIndexList β).length f)
      ((0 : Fin P.count → ℂ), complexify b) :=
    hfan.iteratedFDeriv (multiIndexList β).length _ hmem
  have hw : AnalyticAt ℂ
      (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
        iteratedFDeriv ℂ (multiIndexList β).length f y
          (fun r => (Pi.single ((multiIndexList β).get r) 1, 0)))
      ((0 : Fin P.count → ℂ), complexify b) :=
    (ContinuousMultilinearMap.apply ℂ
      (fun _ : Fin (multiIndexList β).length => (Fin P.count → ℂ) × ComplexSpace n) ℂ
      (fun r => (Pi.single ((multiIndexList β).get r) 1, 0))).analyticAt
      (iteratedFDeriv ℂ (multiIndexList β).length f ((0 : Fin P.count → ℂ), complexify b))
      |>.comp hiter
  have hreal : AnalyticAt ℝ
      (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
        iteratedFDeriv ℂ (multiIndexList β).length f y
          (fun r => (Pi.single ((multiIndexList β).get r) 1, 0)))
      ((0 : Fin P.count → ℂ), complexify b) := hw.restrictScalars
  have hcc : AnalyticAt ℝ (fun t : Space n => ((0 : Fin P.count → ℂ), complexify t)) b :=
    (analyticAt_const (v := (0 : Fin P.count → ℂ))).prod analyticAt_complexify
  have hcomp : AnalyticAt ℝ
      (fun t : Space n => iteratedFDeriv ℂ (multiIndexList β).length f
        ((0 : Fin P.count → ℂ), complexify t)
        (fun r => (Pi.single ((multiIndexList β).get r) 1, 0))) b :=
    AnalyticAt.comp (x := b)
      (f := fun t : Space n => ((0 : Fin P.count → ℂ), complexify t))
      (g := fun y : (Fin P.count → ℂ) × ComplexSpace n =>
        iteratedFDeriv ℂ (multiIndexList β).length f y
          (fun r => (Pi.single ((multiIndexList β).get r) 1, 0))) hreal hcc
  have hdiv := hcomp.div_const (c := ∏ t, ((β t).factorial : ℂ))
  simpa only [smallTaylorCoeff] using hdiv

private lemma analyticAt_factor (P : FlagPresentation E)
    (hb : complexify b ∈ P.ordinaryDomain) (s : Fin P.count) :
    AnalyticAt ℝ (fun t : Space n => P.factor s (complexify t)) b :=
  ((P.factor_analytic s) (complexify b) hb).restrictScalars.comp analyticAt_complexify

private lemma analyticAt_factorProd (P : FlagPresentation E)
    (hb : complexify b ∈ P.ordinaryDomain) (β : Fin P.count → ℕ) :
    AnalyticAt ℝ (fun t : Space n => ∏ s, P.factor s (complexify t) ^ β s) b := by
  have hfun : (∏ s, (fun t : Space n => P.factor s (complexify t)) ^ β s) =
      (fun t => ∏ s, P.factor s (complexify t) ^ β s) := by
    funext t
    rw [Finset.prod_apply]
    simp
  rw [← hfun]
  exact Finset.analyticAt_prod Finset.univ (fun s _ => (analyticAt_factor P hb s).pow (β s))

private lemma analyticAt_summand (P : FlagPresentation E)
    {f : (Fin P.count → ℂ) × ComplexSpace n → ℂ} (hf : P.SmallAnalytic f)
    (hb : complexify b ∈ P.ordinaryDomain) (β : Fin P.count → ℕ) :
    AnalyticAt ℝ (fun t : Space n => smallTaylorCoeff f (0, complexify t) β *
      ∏ s, P.factor s (complexify t) ^ β s) b :=
  (analyticAt_smallTay P hf β).mul (analyticAt_factorProd P hb β)

/-! ### The germs of the summands -/

private lemma coe_smallCoeffGerm (P : FlagPresentation E)
    {f : (Fin P.count → ℂ) × ComplexSpace n → ℂ} (hf : P.SmallAnalytic f)
    (β : Fin P.count → ℕ) :
    ((P.smallCoeffGerm f β : ComplexOrdinaryGerm b) : Germ (nhds b) ℂ) =
      ((fun t : Space n => smallTaylorCoeff f (0, complexify t) β) : Germ (nhds b) ℂ) := by
  show ((ordinaryGermAt b (fun t : Space n => smallTaylorCoeff f (0, complexify t) β) :
      ComplexOrdinaryGerm b) : Germ (nhds b) ℂ) = _
  rw [ordinaryGermAt_eq_ofFun (analyticAt_smallTay P hf β)]
  rfl

private lemma coe_factorGerm (P : FlagPresentation E)
    (hb : complexify b ∈ P.ordinaryDomain) (s : Fin P.count) :
    ((P.factorGerm s : ComplexOrdinaryGerm b) : Germ (nhds b) ℂ) =
      ((fun t : Space n => P.factor s (complexify t)) : Germ (nhds b) ℂ) := by
  show ((ordinaryGermAt b (fun t : Space n => P.factor s (complexify t)) :
      ComplexOrdinaryGerm b) : Germ (nhds b) ℂ) = _
  rw [ordinaryGermAt_eq_ofFun (analyticAt_factor P hb s)]
  rfl

private lemma coe_summand (P : FlagPresentation E)
    {f : (Fin P.count → ℂ) × ComplexSpace n → ℂ} (hf : P.SmallAnalytic f)
    (hb : complexify b ∈ P.ordinaryDomain) (β : Fin P.count → ℕ) :
    (((P.smallCoeffGerm f β * ∏ s, P.factorGerm s ^ β s : ComplexOrdinaryGerm b)) :
        Germ (nhds b) ℂ) =
      ((fun t : Space n => smallTaylorCoeff f (0, complexify t) β *
        ∏ s, P.factor s (complexify t) ^ β s) : Germ (nhds b) ℂ) := by
  calc (((P.smallCoeffGerm f β * ∏ s, P.factorGerm s ^ β s : ComplexOrdinaryGerm b)) :
        Germ (nhds b) ℂ)
      = ((P.smallCoeffGerm f β : ComplexOrdinaryGerm b) : Germ (nhds b) ℂ) *
          ∏ s, ((P.factorGerm s : ComplexOrdinaryGerm b) : Germ (nhds b) ℂ) ^ β s := by
        simp
    _ = ((fun t : Space n => smallTaylorCoeff f (0, complexify t) β) : Germ (nhds b) ℂ) *
          ∏ s, ((fun t : Space n => P.factor s (complexify t)) : Germ (nhds b) ℂ) ^ β s := by
        rw [coe_smallCoeffGerm P hf β,
          Finset.prod_congr rfl (fun s _ => by rw [coe_factorGerm P hb s])]
    _ = ((fun t : Space n => smallTaylorCoeff f (0, complexify t) β) : Germ (nhds b) ℂ) *
          ((fun t : Space n => ∏ s, P.factor s (complexify t) ^ β s) : Germ (nhds b) ℂ) := by
        congr 1
        rw [← show ((∏ s, (fun t : Space n => P.factor s (complexify t)) ^ β s) :
            Space n → ℂ) = (fun t => ∏ s, P.factor s (complexify t) ^ β s) from by
          funext t; rw [Finset.prod_apply]; simp]
        simp
    _ = ((fun t : Space n => smallTaylorCoeff f (0, complexify t) β *
          ∏ s, P.factor s (complexify t) ^ β s) : Space n → ℂ) := by
        rw [← show (((fun t : Space n => smallTaylorCoeff f (0, complexify t) β) *
              (fun t : Space n => ∏ s, P.factor s (complexify t) ^ β s)) : Space n → ℂ) =
            (fun t => smallTaylorCoeff f (0, complexify t) β *
              ∏ s, P.factor s (complexify t) ^ β s) from by
          funext t; rw [Pi.mul_apply]]
        simp


/-! ### Exponent coordinates are additive -/

private lemma exponentOfCoordinates_add (m : ℕ) (x y : Space m) :
    exponentOfCoordinates m (x + y)
      = exponentOfCoordinates m x + exponentOfCoordinates m y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show toLex ((x + y) 0, exponentOfCoordinates m (Fin.tail (x + y)))
      = toLex (x 0, exponentOfCoordinates m (Fin.tail x))
        + toLex (y 0, exponentOfCoordinates m (Fin.tail y))
    rw [show Fin.tail (x + y) = Fin.tail x + Fin.tail y from rfl, ih]
    rfl

private lemma exponentOfCoordinates_nsmul (m : ℕ) (r : ℕ) (x : Space m) :
    exponentOfCoordinates m (r • x) = r • exponentOfCoordinates m x := by
  induction r with
  | zero => rw [zero_nsmul, zero_nsmul, exponentOfCoordinates_zero]
  | succ r ih => rw [succ_nsmul, succ_nsmul, exponentOfCoordinates_add, ih]

private lemma exponentOfCoordinates_sum_smul {ι : Type*} (s : Finset ι) (β : ι → ℕ)
    (v : ι → Space m) :
    exponentOfCoordinates m (∑ i ∈ s, (β i : ℝ) • v i)
      = ∑ i ∈ s, β i • exponentOfCoordinates m (v i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, exponentOfCoordinates_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, exponentOfCoordinates_add, ih,
      Nat.cast_smul_eq_nsmul, exponentOfCoordinates_nsmul]

/-! ### The first index at the last band -/

private lemma flagFirstIndex_le (ν : Space m) : flagFirstIndex ν ≤ m := by
  unfold flagFirstIndex
  split_ifs with h
  · exact le_of_lt (Nat.find_spec h).1
  · exact le_rfl

private lemma eq_zero_of_flagFirstIndex_eq {ν : Space m} (h : flagFirstIndex ν = m) : ν = 0 := by
  funext j
  by_contra hj
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := ⟨j.val, j.isLt, by simpa using hj⟩
  have h1 : flagFirstIndex ν = Nat.find hex := by simp only [flagFirstIndex, dif_pos hex]
  have h2 : Nat.find hex < m := (Nat.find_spec hex).1
  omega

private lemma early_band (P : FlagPresentation E) (t : Fin P.count) : P.Early m t := by
  have hle := flagFirstIndex_le (P.exponent t)
  by_contra h
  have heq : flagFirstIndex (P.exponent t) = m := le_antisymm hle (not_lt.mp h)
  have hzero : P.exponent t = 0 := eq_zero_of_flagFirstIndex_eq heq
  have hpos := P.exponent_positive t
  rw [hzero, exponentOfCoordinates_zero] at hpos
  exact lt_irrefl 0 hpos

/-! ### Matching multi-indices and the product exponent -/

private lemma matches_iff_productExponent (P : FlagPresentation E) (ν : Space m)
    (β : Fin P.count → ℕ) :
    P.productExponent β = exponentOfCoordinates m ν ↔ P.Matches m le_rfl ν β := by
  constructor
  · intro h
    have hcoord : exponentCoordinates m (P.productExponent β) = ν := by
      rw [h, exponentCoordinates_ofCoordinates]
    rw [FlagPresentation.productExponent, exponentCoordinates_ofCoordinates] at hcoord
    refine ⟨fun t ht => absurd (P.early_band t) ht, fun l => ?_⟩
    have := congrFun hcoord l
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  · rintro ⟨-, h2⟩
    have hcoord : (∑ t, (β t : ℝ) • P.exponent t) = ν := by
      funext l
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h2 l
    rw [FlagPresentation.productExponent, hcoord]

private lemma productExponent_mem_closure (P : FlagPresentation E) (β : Fin P.count → ℕ) :
    P.productExponent β ∈ AddSubmonoid.closure
      (Set.range fun t : Fin P.count => exponentOfCoordinates m (P.exponent t)) := by
  rw [FlagPresentation.productExponent,
    exponentOfCoordinates_sum_smul Finset.univ β P.exponent]
  refine AddSubmonoid.sum_mem
    (AddSubmonoid.closure (Set.range fun t : Fin P.count => exponentOfCoordinates m (P.exponent t)))
    (fun i _ => AddSubmonoid.nsmul_mem
      (AddSubmonoid.closure (Set.range fun t : Fin P.count => exponentOfCoordinates m (P.exponent t)))
      (AddSubmonoid.subset_closure ⟨i, rfl⟩) (β i))


/-! ### The support of the coefficient function -/

open Classical in
private lemma support_coefficient_subset (P : FlagPresentation E)
    (f : (Fin P.count → ℂ) × ComplexSpace n → ℂ) :
    Function.support (fun ν' : FlagExponent m => ∑ᶠ β : Fin P.count → ℕ,
      if P.productExponent β = ν' then
        P.smallCoeffGerm f β * ∏ t, P.factorGerm t ^ β t else 0)
      ⊆ (AddSubmonoid.closure
          (Set.range fun t : Fin P.count => exponentOfCoordinates m (P.exponent t)) :
            Set (FlagExponent m)) := by
  intro ν' hν'
  by_contra hmem
  apply hν'
  apply finsum_eq_zero_of_forall_eq_zero
  intro β
  refine if_neg (fun h => hmem ?_)
  exact h ▸ productExponent_mem_closure P β

open Classical in
private lemma prefixLeftFinite_coefficient (P : FlagPresentation E)
    (f : (Fin P.count → ℂ) × ComplexSpace n → ℂ) :
    PrefixLeftFinite (Function.support (fun ν' : FlagExponent m => ∑ᶠ β : Fin P.count → ℕ,
      if P.productExponent β = ν' then
        P.smallCoeffGerm f β * ∏ t, P.factorGerm t ^ β t else 0)) :=
  (PrefixLeftFinite.addSubmonoid_closure
    (PrefixLeftFinite.of_finite (Set.finite_range _))
    (fun a ha => by
      obtain ⟨t, rfl⟩ := ha
      exact P.exponent_positive t)).mono (support_coefficient_subset P f)

/-! ### Finite sums over the matching multi-indices -/

open Classical in
private lemma finsum_ite_eq_sum {ι : Type*} {M : Type*} [AddCommMonoid M]
    (s : Set ι) (hfin : s.Finite) (p : ι → Prop) (hp : ∀ i, p i ↔ i ∈ s) (g : ι → M) :
    (∑ᶠ i, if p i then g i else 0) = ∑ i ∈ hfin.toFinset, g i := by
  classical
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset)]
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    exact if_pos ((hp i).mpr ((Set.Finite.mem_toFinset hfin).mp hi))
  · intro i hi
    by_contra hmem
    have hp' : p i := by
      by_contra h
      rw [Function.mem_support] at hi
      simp only [if_neg h] at hi
      exact hi rfl
    exact hmem ((Set.Finite.mem_toFinset hfin).mpr ((hp i).mp hp'))

open Classical in
private lemma finsum_matches_eq_sum (P : FlagPresentation E)
    (f : (Fin P.count → ℂ) × ComplexSpace n → ℂ) (ν : Space m) (t : Space n) :
    (∑ᶠ β : Fin P.count → ℕ, if P.Matches m le_rfl ν β then
        smallTaylorCoeff f (0, complexify t) β * ∏ s, P.factor s (complexify t) ^ β s else 0)
      = ∑ β ∈ (P.matches_finite m le_rfl ν).toFinset,
          smallTaylorCoeff f (0, complexify t) β *
            ∏ s, P.factor s (complexify t) ^ β s :=
  finsum_ite_eq_sum {β | P.Matches m le_rfl ν β} (P.matches_finite m le_rfl ν)
    (fun β => P.Matches m le_rfl ν β) (fun _ => Iff.rfl) _

open Classical in
private lemma sum_matches_eq_finsum (P : FlagPresentation E)
    (f : (Fin P.count → ℂ) × ComplexSpace n → ℂ) (ν : Space m) :
    (∑ β ∈ (P.matches_finite m le_rfl ν).toFinset,
        P.smallCoeffGerm f β * ∏ s, P.factorGerm s ^ β s)
      = ∑ᶠ β : Fin P.count → ℕ, if P.Matches m le_rfl ν β then
          P.smallCoeffGerm f β * ∏ s, P.factorGerm s ^ β s else 0 :=
  (finsum_ite_eq_sum {β | P.Matches m le_rfl ν β} (P.matches_finite m le_rfl ν)
    (fun β => P.Matches m le_rfl ν β) (fun _ => Iff.rfl)
    (fun β => P.smallCoeffGerm f β * ∏ s, P.factorGerm s ^ β s)).symm

/-! ### The germ of a finite sum of products -/

private lemma analyticAt_finset_sum_lambda {ι : Type*} (s : Finset ι)
    (u : ι → Space n → ℂ) (hu : ∀ i, AnalyticAt ℝ (u i) b) :
    AnalyticAt ℝ (fun t : Space n => ∑ i ∈ s, u i t) b := by
  have h := Finset.analyticAt_sum s (fun i _ => hu i)
  rwa [show ((∑ i ∈ s, u i) : Space n → ℂ) = (fun t => ∑ i ∈ s, u i t) from by
    funext t; rw [Finset.sum_apply]] at h

private lemma ordinaryGermAt_finset_sum_eq {ι : Type*} (s : Finset ι)
    {u : ι → Space n → ℂ} (hu : ∀ i, AnalyticAt ℝ (u i) b)
    {g : ι → ComplexOrdinaryGerm b}
    (hg : ∀ i, ((g i : ComplexOrdinaryGerm b) : Germ (nhds b) ℂ) =
      ((u i : Space n → ℂ) : Germ (nhds b) ℂ)) :
    ((ordinaryGermAt b (fun t => ∑ i ∈ s, u i t) : ComplexOrdinaryGerm b) :
        Germ (nhds b) ℂ) =
      ((∑ i ∈ s, g i : ComplexOrdinaryGerm b) : Germ (nhds b) ℂ) := by
  have h1 : ((ordinaryGermAt b (fun t => ∑ i ∈ s, u i t) : ComplexOrdinaryGerm b) :
        Germ (nhds b) ℂ) =
      (((∑ i ∈ s, u i) : Space n → ℂ) : Germ (nhds b) ℂ) := by
    have hfun : ((fun t : Space n => ∑ i ∈ s, u i t) : Space n → ℂ) = (∑ i ∈ s, u i) := by
      funext t; rw [Finset.sum_apply]
    rw [ordinaryGermAt_eq_ofFun (g := fun t : Space n => ∑ i ∈ s, u i t)
      (analyticAt_finset_sum_lambda s u hu)]
    show ((fun t : Space n => ∑ i ∈ s, u i t) : Germ (nhds b) ℂ)
      = (((∑ i ∈ s, u i) : Space n → ℂ) : Germ (nhds b) ℂ)
    rw [hfun]
  rw [h1, Germ.coe_sum]
  rw [show ((∑ i ∈ s, g i : ComplexOrdinaryGerm b) : Germ (nhds b) ℂ)
      = ∑ i ∈ s, ((g i : ComplexOrdinaryGerm b) : Germ (nhds b) ℂ) from by simp]
  rw [Finset.sum_congr rfl (fun i _ => hg i)]
/-! ### The coefficients of the flag evaluation

The statement below is the one proved here: it asks in addition that the base point of the
ordinary variables lie in the ordinary domain of the presentation, so that the ordinary factors
are analytic there and the germ of the extracted finite sum is the sum of the germs of its
terms. -/

open Classical in
/-- The coefficients of the flag evaluation are the germs of the terminal extraction, for a
presentation whose ordinary factors are analytic at the base point. -/
private theorem flagEvaluation_coeff_of_mem (P : FlagPresentation E)
    {f : (Fin P.count → ℂ) × ComplexSpace n → ℂ} (hf : P.SmallAnalytic f)
    (hb : complexify b ∈ P.ordinaryDomain) (ν : Space m) :
    (P.flagEvaluation f).coeff (exponentOfCoordinates m ν) =
      ordinaryGermAt b fun t => (∑ᶠ β : Fin P.count → ℕ, if P.Matches m le_rfl ν β then
        smallTaylorCoeff f (0, complexify t) β * ∏ s, P.factor s (complexify t) ^ β s else 0) := by
  classical
  have hcoeff : (P.flagEvaluation f).coeff (exponentOfCoordinates m ν) =
      ∑ᶠ β : Fin P.count → ℕ, if P.productExponent β = exponentOfCoordinates m ν then
        P.smallCoeffGerm f β * ∏ t, P.factorGerm t ^ β t else 0 := by
    show (arrayOfCoeff (fun ν' : FlagExponent m => ∑ᶠ β : Fin P.count → ℕ,
      if P.productExponent β = ν' then
        P.smallCoeffGerm f β * ∏ t, P.factorGerm t ^ β t else 0)).coeff
        (exponentOfCoordinates m ν) = _
    rw [arrayOfCoeff, dif_pos (prefixLeftFinite_coefficient P f)]
  have hG : (∑ᶠ β : Fin P.count → ℕ, if P.productExponent β = exponentOfCoordinates m ν then
        P.smallCoeffGerm f β * ∏ t, P.factorGerm t ^ β t else 0)
      = ∑ᶠ β : Fin P.count → ℕ, if P.Matches m le_rfl ν β then
        P.smallCoeffGerm f β * ∏ t, P.factorGerm t ^ β t else 0 := by
    apply finsum_congr
    intro β
    by_cases h : P.Matches m le_rfl ν β
    · rw [if_pos h, if_pos ((matches_iff_productExponent P ν β).mpr h)]
    · rw [if_neg h, if_neg (fun h' => h ((matches_iff_productExponent P ν β).mp h'))]
  have hgerm : ordinaryGermAt b (fun t => ∑ᶠ β : Fin P.count → ℕ, if P.Matches m le_rfl ν β then
        smallTaylorCoeff f (0, complexify t) β * ∏ s, P.factor s (complexify t) ^ β s else 0)
      = ∑ᶠ β : Fin P.count → ℕ, if P.Matches m le_rfl ν β then
        P.smallCoeffGerm f β * ∏ t, P.factorGerm t ^ β t else 0 := by
    have hFINS : (fun t : Space n => ∑ᶠ β : Fin P.count → ℕ, if P.Matches m le_rfl ν β then
        smallTaylorCoeff f (0, complexify t) β * ∏ s, P.factor s (complexify t) ^ β s else 0)
        = (fun t => ∑ β ∈ (P.matches_finite m le_rfl ν).toFinset,
            smallTaylorCoeff f (0, complexify t) β *
              ∏ s, P.factor s (complexify t) ^ β s) := by
      funext t
      exact finsum_matches_eq_sum P f ν t
    rw [hFINS]
    apply Subtype.ext
    rw [ordinaryGermAt_finset_sum_eq (P.matches_finite m le_rfl ν).toFinset
      (u := fun β t => smallTaylorCoeff f (0, complexify t) β *
        ∏ s, P.factor s (complexify t) ^ β s)
      (fun β => analyticAt_summand P hf hb β)
      (g := fun β => P.smallCoeffGerm f β * ∏ s, P.factorGerm s ^ β s)
      (fun β => coe_summand P hf hb β)]
    rw [sum_matches_eq_finsum P f ν]
  rw [hcoeff, hG, hgerm]


section FlagEvaluationCoeffCounterexample

open Classical
open scoped Topology

private lemma exponentOne_pos :
    0 < exponentOfCoordinates 1 (fun _ : Fin 1 => (1 : ℝ)) := by
  have h0 : (0 : FlagExponent 1) = toLex ((0 : ℝ), (0 : FlagExponent 0)) := by
    rw [← exponentOfCoordinates_zero 1]
    rfl
  rw [h0]
  have h1 : exponentOfCoordinates 1 (fun _ : Fin 1 => (1 : ℝ)) =
      toLex ((1 : ℝ), (0 : FlagExponent 0)) := rfl
  rw [h1]
  exact (Prod.Lex.toLex_lt_toLex).mpr (Or.inl zero_lt_one)

private lemma iteratedFDeriv_eq_of_length
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : E → F) (y : E) {n m : ℕ} (h : n = m) (v : Fin n → E) :
    iteratedFDeriv ℂ n f y v =
      iteratedFDeriv ℂ m f y (fun j => v (Fin.cast h.symm j)) := by
  subst h
  rfl

/-- The first Taylor coefficient of a coordinate projection, at every point. -/
private lemma smallTaylor_coord (i : Fin 2) (y : (Fin 2 → ℂ) × ComplexSpace 1) :
    smallTaylorCoeff (fun z : (Fin 2 → ℂ) × ComplexSpace 1 => z.1 0 + z.1 1) y
      (fun j => if j = i then 1 else 0) = 1 := by
  classical
  let β : Fin 2 → ℕ := fun j => if j = i then 1 else 0
  let f : (Fin 2 → ℂ) × ComplexSpace 1 → ℂ := fun z => z.1 0 + z.1 1
  let L : (Fin 2 → ℂ) × ComplexSpace 1 →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (0 : Fin 2)).comp
        (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (ComplexSpace 1)) +
      (ContinuousLinearMap.proj (1 : Fin 2)).comp
        (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (ComplexSpace 1))
  have hlist : multiIndexList β = [i] := by
    have hi : i.val = 0 ∨ i.val = 1 := by omega
    rcases hi with hi | hi
    · have hi0 : i = 0 := Fin.ext hi
      subst hi0
      simp only [multiIndexList, β]
      rw [show List.finRange 2 = List.ofFn (id : Fin 2 → Fin 2) from (List.ofFn_id 2).symm]
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      simp [List.flatMap_cons, List.flatMap_nil, List.replicate_succ, List.replicate_zero,
        Fin.succ_zero_eq_one]
    · have hi1 : i = 1 := Fin.ext hi
      subst hi1
      simp only [multiIndexList, β]
      rw [show List.finRange 2 = List.ofFn (id : Fin 2 → Fin 2) from (List.ofFn_id 2).symm]
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      simp [List.flatMap_cons, List.flatMap_nil, List.replicate_succ, List.replicate_zero,
        Fin.succ_zero_eq_one]
  have hfL : f = L := by
    ext z
    simp [f, L, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.proj_apply]
  have hfac : (∏ t : Fin 2, ((β t).factorial : ℂ)) = 1 := by
    rw [Fin.prod_univ_two]
    have hi : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by omega
    rcases hi with hi | hi
    · have hi0 : i = 0 := Fin.ext hi
      simp [β, hi0, Nat.factorial_zero, Nat.factorial_one]
    · have hi1 : i = 1 := Fin.ext hi
      simp [β, hi1, Nat.factorial_zero, Nat.factorial_one]
  have hL : L ((Pi.single i (1 : ℂ) : Fin 2 → ℂ), (0 : ComplexSpace 1)) = 1 := by
    have hi : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by omega
    rcases hi with hi | hi
    · have hi0 : i = 0 := Fin.ext hi
      simp [L, hi0, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.proj_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    · have hi1 : i = 1 := Fin.ext hi
      simp [L, hi1, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.proj_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  unfold smallTaylorCoeff
  have key : ∀ l : List (Fin 2), l = [i] →
      iteratedFDeriv ℂ l.length f y
        (fun r => ((Pi.single (l.get r) (1 : ℂ) : Fin 2 → ℂ), (0 : ComplexSpace 1))) /
      ∏ t, ((β t).factorial : ℂ) = 1 := by
    intro l hl
    subst hl
    have hlen : [i].length = 1 := List.length_singleton (a := i)
    rw [iteratedFDeriv_eq_of_length f y hlen]
    rw [iteratedFDeriv_one_apply]
    have hget : [i].get (Fin.cast hlen.symm (0 : Fin 1)) = i := by
      have hidx : Fin.cast hlen.symm (0 : Fin 1) = ⟨0, by simpa [hlen] using Nat.zero_lt_one⟩ := by
        apply Fin.ext
        rfl
      rw [hidx]
      rfl
    rw [hget]
    rw [show fderiv ℂ f y = L from by rw [hfL]; exact L.fderiv]
    rw [hL, hfac, div_one]
  exact key _ hlist

private lemma one_lt_two_real : (1 : ℝ) < 2 := by
  have h : (1 : ℝ) < 1 + 1 := lt_add_of_pos_right (1 : ℝ) (zero_lt_one : (0 : ℝ) < 1)
  simpa [one_add_one_eq_two] using h

private lemma spike_not_analytic (g : Space 1 → ℂ)
    (h0 : g 0 = 0) (hnear : ∀ n : ℕ, g (fun _ => 1 / ((n : ℝ) + 1)) = 1) :
    ¬ AnalyticAt ℝ g 0 := by
  intro hg
  have hnear' : ∀ n : ℕ, g (fun _ => ((n : ℝ) + 1)⁻¹) = 1 := by
    intro n
    simpa [one_div] using hnear n
  have hseq : Tendsto (fun n : ℕ => (fun _ : Fin 1 => ((n : ℝ) + 1)⁻¹)) atTop
      (𝓝 (0 : Space 1)) := by
    rw [tendsto_pi_nhds]
    intro j
    have hdiv : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro c
      refine ⟨Nat.ceil (max c 0), fun n hn => ?_⟩
      have hceil : c ≤ Nat.ceil (max c 0) := le_trans (le_max_left c 0) (Nat.le_ceil _)
      have hn' : ((Nat.ceil (max c 0) : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      have hcn : c ≤ (n : ℝ) := le_trans hceil hn'
      exact le_trans hcn (le_of_lt (lt_add_of_pos_right (n : ℝ) (zero_lt_one : (0 : ℝ) < 1)))
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hdiv
    simpa [Subsingleton.elim j 0] using hinv
  have hlim : Tendsto (fun n : ℕ => g (fun _ => ((n : ℝ) + 1)⁻¹)) atTop (𝓝 (g 0)) :=
    hg.continuousAt.tendsto.comp hseq
  rw [h0] at hlim
  have hge : (fun n : ℕ => g (fun _ => ((n : ℝ) + 1)⁻¹)) = fun _ => (1 : ℂ) := funext hnear'
  have hconst : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    rw [← hge]
    exact hlim
  have hradius : (0 : ℝ) < 1 / 2 :=
    div_pos (zero_lt_one : (0 : ℝ) < 1) (lt_trans (zero_lt_one : (0 : ℝ) < 1) one_lt_two_real)
  have hball : Metric.ball (0 : ℂ) (1 / 2) ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds _ hradius
  have hev := hconst.eventually hball
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hlt : ‖(1 : ℂ) - 0‖ < 1 / 2 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hN N le_rfl
  rw [sub_zero, norm_one] at hlt
  have htwo : (0 : ℝ) < 2 := lt_trans (zero_lt_one : (0 : ℝ) < 1) one_lt_two_real
  have hmul : (2 : ℝ) * 1 < 2 * (1 / 2) := mul_lt_mul_of_pos_left hlt htwo
  rw [mul_one, mul_div_cancel₀ (1 : ℝ) (ne_of_gt htwo)] at hmul
  exact lt_asymm one_lt_two_real hmul

/-- The coefficient identity does not hold for every flag presentation. -/
theorem flagEvaluation_coeff_counterexample :
    ∃ (F : FlagSignature 1 1) (b : Space 1) (C : RealFlagCoordinates F 1 b)
      (E : FlagChartExtension C) (P : FlagPresentation E)
      (f : (Fin P.count → ℂ) × ComplexSpace 1 → ℂ) (_hf : P.SmallAnalytic f),
      (P.flagEvaluation f).coeff (exponentOfCoordinates 1 (fun _ => (1 : ℝ))) ≠
        ordinaryGermAt b fun t =>
          ∑ᶠ β : Fin P.count → ℕ, if P.Matches 1 le_rfl (fun _ => (1 : ℝ)) β then
            smallTaylorCoeff f (0, complexify t) β *
              ∏ s, P.factor s (complexify t) ^ β s else 0 := by
  classical
  let F : FlagSignature 1 1 :=
    { freeNode := RelEmbedding.refl (· ≤ ·)
      coefficient := fun _ _ => 0
      triangular := fun _ _ _ => rfl
      leading := fun i hi => (hi ⟨i, rfl⟩).elim }
  let b : Space 1 := 0
  let freeDomain : Set (Space 1) := (fun S => S 0) ⁻¹' Ioi 0
  let scaleCLM : Space 2 →L[ℝ] Space 1 :=
    ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.proj (1 : Fin 2)
  let C : RealFlagCoordinates F 1 b :=
    { ordinaryDomain := univ
      ordinary_open := isOpen_univ
      ordinary_contains := mem_univ _
      freeDomain := freeDomain
      free_open := isOpen_Ioi.preimage (continuous_apply 0)
      scale := scaleCLM
      scale_analytic := fun x _ => scaleCLM.analyticAt x
      background := fun _ => 0
      background_analytic := analyticOnNhd_const
      backgroundBound := 1
      backgroundBound_positive := zero_lt_one
      background_bounded := fun _ _ => by simp [norm_zero]
      positive := by
        intro t _ S hS i
        have hS0 : 0 < S 0 := by
          simpa [freeDomain, mem_preimage, mem_Ioi] using hS
        have hidx : Fin.natAdd 1 (0 : Fin 1) = (1 : Fin 2) := by
          apply Fin.ext
          simp [Fin.natAdd]
        have happ : scaleCLM (Fin.append t S) i = (Fin.append t S) 1 := by
          simp [scaleCLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]
        rw [happ, ← hidx, Fin.append_right]
        simpa [Subsingleton.elim i 0] using hS0
      free_identity := by
        intro t _ S _ j
        have hidx : Fin.natAdd 1 (0 : Fin 1) = (1 : Fin 2) := Fin.ext (by simp [Fin.natAdd])
        have hj : j = 0 := Subsingleton.elim j 0
        have hfree : F.freeNode j = 0 := by
          rw [hj]
          simpa [F] using (RelEmbedding.refl_apply (· ≤ ·) (0 : Fin 1))
        rw [hfree]
        have happ : scaleCLM (Fin.append t S) (0 : Fin 1) = (Fin.append t S) (1 : Fin 2) := by
          simp [scaleCLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]
        rw [happ, ← hidx, Fin.append_right, hj]
      dependency := fun _ _ _ _ i hi => (hi ⟨i, rfl⟩).elim
      reference := fun q j => if j.val = 0 then 0 else (q : ℝ) + 1
      reference_ordinary := fun _ => mem_univ _
      reference_free := by
        intro q
        change (fun j => if (Fin.natAdd 1 j).val = 0 then (0 : ℝ) else (q : ℝ) + 1) ∈ freeDomain
        rw [mem_preimage, mem_Ioi]
        have hne : (Fin.natAdd 1 (0 : Fin 1)).val ≠ 0 := by simp [Fin.natAdd]
        change 0 < (if (Fin.natAdd 1 (0 : Fin 1)).val = 0 then (0 : ℝ) else (q : ℝ) + 1)
        rw [if_neg hne]
        exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg q) zero_lt_one
      ordinary_limit := by
        have hfun : ∀ q : ℕ, (fun j : Fin 1 =>
            if (Fin.castAdd 1 j).val = 0 then (0 : ℝ) else (q : ℝ) + 1) = (0 : Space 1) := by
          intro q
          funext j
          have hval : (Fin.castAdd 1 j).val = 0 := by simp [Fin.castAdd]
          change (if (Fin.castAdd 1 j).val = 0 then (0 : ℝ) else (q : ℝ) + 1) = 0
          rw [if_pos hval]
        have hEq : (fun q : ℕ => fun j : Fin 1 =>
            if (Fin.castAdd 1 j).val = 0 then (0 : ℝ) else (q : ℝ) + 1) =
            fun _ : ℕ => (0 : Space 1) := funext hfun
        rw [hEq]
        exact tendsto_const_nhds
      flag :=
        { scale := fun q _ => (q : ℝ) + 1
          positive := fun q _ => add_pos_of_nonneg_of_pos (Nat.cast_nonneg q) zero_lt_one
          diverges := by
            intro _
            rw [Filter.tendsto_atTop_atTop]
            intro c
            refine ⟨Nat.ceil (max c 0), fun n hn => ?_⟩
            have hceil : c ≤ (Nat.ceil (max c 0) : ℝ) :=
              le_trans (le_max_left c 0) (Nat.le_ceil _)
            have hn' : ((Nat.ceil (max c 0) : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
            have hcn : c ≤ (n : ℝ) := le_trans hceil hn'
            exact le_trans hcn (le_of_lt (lt_add_of_pos_right _ zero_lt_one))
          hierarchy := fun i j hij => by
            have heq : i = j := Subsingleton.elim i j
            subst heq
            exact (lt_irrefl i hij).elim
          background := fun _ => 0
          backgroundLimit := 0
          background_converges := tendsto_const_nhds
          exact_dependency := fun _ i hi => (hi ⟨i, rfl⟩).elim }
      flag_saturated :=
        ⟨fun i j hij => by
            have heq : i = j := Subsingleton.elim i j
            subst heq
            exact (lt_irrefl i hij).elim,
          fun i _ hi _ _ => (hi ⟨i, rfl⟩).elim⟩
      reference_scale := by
        intro q
        funext i
        have happ : scaleCLM (fun j : Fin 2 => if j.val = 0 then (0 : ℝ) else (q : ℝ) + 1) i =
            (fun j : Fin 2 => if j.val = 0 then (0 : ℝ) else (q : ℝ) + 1) (1 : Fin 2) := by
          simp [scaleCLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]
        rw [happ]
        change (if ((1 : Fin 2) : ℕ) = 0 then (0 : ℝ) else (q : ℝ) + 1) = (q : ℝ) + 1
        rw [if_neg (by decide : ((1 : Fin 2) : ℕ) ≠ 0)]
      reference_background := by
        intro q
        funext i
        simp }
  let E : FlagChartExtension C :=
    { radius := 1
      radius_positive := zero_lt_one
      ball_inside := subset_univ _
      domain := univ
      domain_open := isOpen_univ
      ball_domain := fun _ _ => mem_univ _
      background := fun _ _ => 0
      background_analytic := fun _ => analyticOnNhd_const
      real_agreement := fun _ _ _ => rfl }
  let fCLM : (Fin 2 → ℂ) × ComplexSpace 1 →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (0 : Fin 2)).comp
        (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (ComplexSpace 1)) +
      (ContinuousLinearMap.proj (1 : Fin 2)).comp
        (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (ComplexSpace 1))
  let ν : Space 1 := fun _ => 1
  let P : FlagPresentation E :=
    { count := 2
      exponent := fun _ => fun _ => 1
      exponent_positive := fun _ => exponentOne_pos
      ordinaryDomain := ∅
      ordinaryDomain_open := isOpen_empty
      ordinaryDomain_chart := empty_subset _
      factor := fun s w =>
        if s = 0 then (if w 0 = 0 then 0 else 1) else (if w 0 = 0 then 1 else 0)
      factor_analytic := fun _ _ hz => hz.elim
      room := univ
      room_open := isOpen_univ
      value := fCLM
      analytic := fun y _ => fCLM.analyticAt y }
  let f : (Fin P.count → ℂ) × ComplexSpace 1 → ℂ := fCLM
  have hf : P.SmallAnalytic f :=
    ⟨1, univ, zero_lt_one, isOpen_univ, mem_univ _, fun y _ => fCLM.analyticAt y⟩
  let β0 : Fin 2 → ℕ := fun j => if j = 0 then 1 else 0
  let β1 : Fin 2 → ℕ := fun j => if j = 0 then 0 else 1
  have hβne : β0 ≠ β1 := by
    intro h
    have := congrFun h 0
    simp [β0, β1] at this
  have hfactor (w : ComplexSpace 1) : P.factor 0 w + P.factor 1 w = 1 := by
    by_cases hw : w 0 = 0
    · simp [P, hw]
    · simp [P, hw]
  have hEarly (t : Fin 2) : P.Early 1 t := by
    have hex : ∃ l : ℕ, ∃ hl : l < 1, P.exponent t ⟨l, hl⟩ ≠ 0 :=
      ⟨0, zero_lt_one, by simp [P]⟩
    unfold FlagPresentation.Early flagFirstIndex
    rw [dif_pos hex]
    have hfind : Nat.find hex = 0 := by
      apply le_antisymm
      · exact Nat.find_le ⟨zero_lt_one, by simp [P]⟩
      · exact Nat.zero_le _
    rw [hfind]
    exact zero_lt_one
  have hMatch (β : Fin 2 → ℕ) :
      P.Matches 1 le_rfl ν β ↔ β 0 + β 1 = 1 := by
    constructor
    · intro hM
      rcases hM with ⟨-, hcoord⟩
      have h0 := hcoord ⟨0, zero_lt_one⟩
      simp [P, ν, Fin.sum_univ_two] at h0
      have hcast : ((β 0 + β 1 : ℕ) : ℝ) = (β 0 : ℝ) + (β 1 : ℝ) := by
        simp [Nat.cast_add]
      have hsum : ((β 0 + β 1 : ℕ) : ℝ) = 1 := by
        rw [hcast]
        simpa using h0
      rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) from Nat.cast_one.symm] at hsum
      exact Nat.cast_inj.mp hsum
    · intro hsum
      refine ⟨fun t ht => (ht (hEarly t)).elim, fun l => ?_⟩
      rw [Fin.sum_univ_two]
      simp only [P, ν]
      rw [mul_one, mul_one, ← Nat.cast_add, hsum, Nat.cast_one]
  have hprodExp (β : Fin 2 → ℕ) :
      P.productExponent β = exponentOfCoordinates 1 ν ↔ β 0 + β 1 = 1 := by
    constructor
    · intro h
      have hvec : (∑ t, (β t : ℝ) • P.exponent t) = ν := by
        have hinj := congrArg (exponentCoordinates 1) h
        simp only [FlagPresentation.productExponent, exponentCoordinates_ofCoordinates] at hinj
        exact hinj
      have hsumv : (∑ t, (β t : ℝ) • P.exponent t) =
          (((β 0 + β 1 : ℕ) : ℝ)) • (fun _ : Fin 1 => (1 : ℝ)) := by
        rw [Fin.sum_univ_two]
        ext j
        simp [P, add_smul, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Subsingleton.elim j 0]
      have hcoord := congrFun (hsumv.symm.trans hvec) 0
      simp only [ν, Pi.smul_apply, smul_eq_mul, mul_one] at hcoord
      rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) from Nat.cast_one.symm] at hcoord
      exact Nat.cast_inj.mp hcoord
    · intro hsum
      have hvec : (∑ t, (β t : ℝ) • P.exponent t) = ν := by
        funext i
        rw [Fin.sum_univ_two, Pi.add_apply]
        have hi0 : i = 0 := Subsingleton.elim i 0
        simp only [hi0, P, ν, Pi.smul_apply, smul_eq_mul]
        rw [mul_one, mul_one, ← Nat.cast_add, hsum, Nat.cast_one]
      rw [FlagPresentation.productExponent, hvec]
  have hfg (s : Fin 2) : P.factorGerm s = 0 := by
    have hna : ¬ AnalyticAt ℝ (fun t : Space 1 => P.factor s (complexify t)) b := by
      have hi : s.val = 0 ∨ s.val = 1 := by omega
      rcases hi with hs | hs
      · have hs0 : s = 0 := Fin.ext hs
        subst hs0
        refine spike_not_analytic (fun t => P.factor 0 (complexify t)) ?_ ?_
        · simp [P, b, complexify]
        · intro n
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) :=
            div_pos zero_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)
          have hpt : complexify (fun _ : Fin 1 => 1 / ((n : ℝ) + 1)) 0 =
              ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) := by
            simp [complexify]
          have hne' : complexify (fun _ : Fin 1 => 1 / ((n : ℝ) + 1)) 0 ≠ 0 := by
            rw [hpt]
            intro hz
            exact ne_of_gt hpos (by exact_mod_cast hz)
          simp only [P]
          rw [if_true, if_neg hne']
      · have hs1 : s = 1 := Fin.ext hs
        subst hs1
        intro hg
        have hswap : ¬ AnalyticAt ℝ (fun t : Space 1 => 1 - P.factor 1 (complexify t)) b := by
          refine spike_not_analytic (fun t => 1 - P.factor 1 (complexify t)) ?_ ?_
          · simp [P, b, complexify]
          · intro n
            have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) :=
              div_pos zero_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)
            have hpt : complexify (fun _ : Fin 1 => 1 / ((n : ℝ) + 1)) 0 =
                ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) := by
              simp [complexify]
            have hne' : complexify (fun _ : Fin 1 => 1 / ((n : ℝ) + 1)) 0 ≠ 0 := by
              rw [hpt]
              intro hz
              exact ne_of_gt hpos (by exact_mod_cast hz)
            simp only [P]
            rw [if_neg (by decide : (1 : Fin 2) ≠ 0), if_neg hne']
            simp
        apply hswap
        exact (analyticAt_const.sub hg)
    unfold factorGerm ordinaryGermAt
    rw [dif_neg hna]
  have hcoeff : (P.flagEvaluation f).coeff (exponentOfCoordinates 1 ν) = 0 := by
    show (arrayOfCoeff (fun ν' : FlagExponent 1 => ∑ᶠ β : Fin 2 → ℕ,
        if P.productExponent β = ν' then
          P.smallCoeffGerm f β * ∏ t, P.factorGerm t ^ β t else 0)).coeff
        (exponentOfCoordinates 1 ν) = 0
    rw [arrayOfCoeff]
    split_ifs with _
    · apply finsum_eq_zero_of_forall_eq_zero
      intro β
      by_cases hβ : P.productExponent β = exponentOfCoordinates 1 ν
      · rw [if_pos hβ]
        have hsum : β 0 + β 1 = 1 := (hprodExp β).mp hβ
        have hposβ : 0 < β 0 ∨ 0 < β 1 := by omega
        have hprod : (∏ t, P.factorGerm t ^ β t) = 0 := by
          rcases hposβ with h0 | h1
          · exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 2))
              (by rw [hfg 0]; exact zero_pow (Nat.ne_of_gt h0))
          · exact Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 2))
              (by rw [hfg 1]; exact zero_pow (Nat.ne_of_gt h1))
        rw [hprod, mul_zero]
      · rw [if_neg hβ]
    · rfl
  have hrhs : ordinaryGermAt b (fun t => ∑ᶠ β : Fin 2 → ℕ,
      if P.Matches 1 le_rfl ν β then
        smallTaylorCoeff f (0, complexify t) β * ∏ s, P.factor s (complexify t) ^ β s else 0) =
      ComplexOrdinaryGerm.ofFun (fun _ : Space 1 => (1 : ℂ)) analyticAt_const := by
    have hfun : (fun t : Space 1 => ∑ᶠ β : Fin 2 → ℕ,
        if P.Matches 1 le_rfl ν β then
          smallTaylorCoeff f (0, complexify t) β * ∏ s, P.factor s (complexify t) ^ β s else 0) =
        fun _ => (1 : ℂ) := by
      funext t
      let φ : (Fin 2 → ℕ) → ℂ := fun β =>
        if P.Matches 1 le_rfl ν β then
          smallTaylorCoeff f (0, complexify t) β * ∏ s, P.factor s (complexify t) ^ β s else 0
      have hsub : Function.support φ ⊆ ({β0, β1} : Finset (Fin 2 → ℕ)) := by
        intro β hβ
        have hM : P.Matches 1 le_rfl ν β := by
          by_contra h
          exact hβ (by simp [φ, h])
        have hsum : β 0 + β 1 = 1 := (hMatch β).mp hM
        have hdisj : (β 0 = 1 ∧ β 1 = 0) ∨ (β 0 = 0 ∧ β 1 = 1) := by omega
        rcases hdisj with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · have : β = β0 := by
            ext j
            rcases show (j : ℕ) = 0 ∨ (j : ℕ) = 1 by omega with hj | hj
            · rw [show j = 0 from Fin.ext hj, h0]
              simp [β0]
            · rw [show j = 1 from Fin.ext hj, h1]
              simp [β0]
          simp [this]
        · have : β = β1 := by
            ext j
            rcases show (j : ℕ) = 0 ∨ (j : ℕ) = 1 by omega with hj | hj
            · rw [show j = 0 from Fin.ext hj, h0]
              simp [β1]
            · rw [show j = 1 from Fin.ext hj, h1]
              simp [β1]
          simp [this]
      rw [show (∑ᶠ β, if P.Matches 1 le_rfl ν β then
          smallTaylorCoeff f (0, complexify t) β * ∏ s, P.factor s (complexify t) ^ β s else 0) =
          ∑ᶠ β, φ β from rfl]
      rw [finsum_eq_finsetSum_of_support_subset φ hsub]
      rw [Finset.sum_pair hβne]
      have hφ0 : φ β0 = P.factor 0 (complexify t) := by
        have hM : P.Matches 1 le_rfl ν β0 := (hMatch β0).mpr (by simp [β0])
        simp only [φ, if_pos hM]
        have hco : smallTaylorCoeff f (0, complexify t) β0 = 1 := by
          have hfun : (f : (Fin 2 → ℂ) × ComplexSpace 1 → ℂ) =
              fun z => z.1 0 + z.1 1 := by
            ext z
            simp [f, fCLM, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.coe_fst', ContinuousLinearMap.proj_apply]
          rw [hfun]
          exact smallTaylor_coord (0 : Fin 2) (0, complexify t)
        have hpr : (∏ s, P.factor s (complexify t) ^ β0 s) = P.factor 0 (complexify t) := by
          rw [Fin.prod_univ_two]
          simp [β0, pow_one, pow_zero, mul_one]
        rw [hco, hpr, one_mul]
      have hφ1 : φ β1 = P.factor 1 (complexify t) := by
        have hM : P.Matches 1 le_rfl ν β1 := (hMatch β1).mpr (by simp [β1])
        simp only [φ, if_pos hM]
        have hco : smallTaylorCoeff f (0, complexify t) β1 = 1 := by
          have hfun : (f : (Fin 2 → ℂ) × ComplexSpace 1 → ℂ) =
              fun z => z.1 0 + z.1 1 := by
            ext z
            simp [f, fCLM, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.coe_fst', ContinuousLinearMap.proj_apply]
          have hβ : β1 = fun j => if j = (1 : Fin 2) then 1 else 0 := by
            ext j
            rcases show (j : ℕ) = 0 ∨ (j : ℕ) = 1 by omega with hj | hj
            · rw [show j = 0 from Fin.ext hj]
              simp [β1]
            · rw [show j = 1 from Fin.ext hj]
              simp [β1]
          rw [hfun, hβ]
          exact smallTaylor_coord (1 : Fin 2) (0, complexify t)
        have hpr : (∏ s, P.factor s (complexify t) ^ β1 s) = P.factor 1 (complexify t) := by
          rw [Fin.prod_univ_two]
          simp [β1, pow_one, pow_zero, one_mul]
        rw [hco, hpr, one_mul]
      rw [hφ0, hφ1, hfactor]
    rw [hfun]
    unfold ordinaryGermAt
    rw [dif_pos (analyticAt_const : AnalyticAt ℝ (fun _ : Space 1 => (1 : ℂ)) b)]
  have hne : ComplexOrdinaryGerm.ofFun (fun _ : Space 1 => (1 : ℂ)) (analyticAt_const (x := b)) ≠
      (0 : ComplexOrdinaryGerm b) := by
    intro h
    have hzero : ComplexOrdinaryGerm.ofFun (fun _ : Space 1 => (0 : ℂ)) (analyticAt_const (x := b)) =
        (0 : ComplexOrdinaryGerm b) := by
      apply Subtype.ext
      rfl
    have hev : (fun _ : Space 1 => (1 : ℂ)) =ᶠ[𝓝 b] fun _ => 0 :=
      (ComplexOrdinaryGerm.ofFun_eq_iff (analyticAt_const (x := b)) (analyticAt_const (x := b))).mp
        (h.trans hzero.symm)
    exact one_ne_zero (Filter.EventuallyEq.eq_of_nhds hev)
  refine ⟨F, b, C, E, P, f, hf, ?_⟩
  intro h
  exact hne (hrhs.symm.trans (h.symm.trans hcoeff))

end FlagEvaluationCoeffCounterexample

/- Proof sketch. Finiteness: `{β | productExponent β = exponentOfCoordinates m ν}` is finite (lexicographically positive
exponents, as `matches_finite` at band `m`; it is exactly the matching set at band `m` with prefix `ν`). The support of the
coefficient function lies in the additive closure of the exponents, prefix-left finite
(`PrefixLeftFinite.addSubmonoid_closure`), so `arrayOfCoeff` returns the function. At band `m` every argument is early,
`pointAt m x = (0, complexOrdinaryPart x)` and `shifted m t x = P.factor t (complexOrdinaryPart x)` (`flagShiftFrom E m` is
`exp 0`), so `extract m ν (Fin.append w 0) = ∑_β c_β(0, w) ∏ factor_t(w)^β` (`extract_eq_sum`); `ordinaryGermAt` of a finite
sum of products of real-analytic functions is the sum of products of germs (`ComplexOrdinaryGerm.ofFun`, analyticity of
`t ↦ smallTaylorCoeff f (0, complexify t) β` from `hf`: iterated derivatives of an analytic function). -/
open Classical in
/-- The coefficients of the flag evaluation are the germs of the terminal extraction. -/
theorem flagEvaluation_coeff (P : FlagPresentation E) {f : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : P.SmallAnalytic f) (hb : complexify b ∈ P.ordinaryDomain) (ν : Space m) :
    (P.flagEvaluation f).coeff (exponentOfCoordinates m ν) =
      ordinaryGermAt b fun t => (∑ᶠ β : Fin P.count → ℕ, if P.Matches m le_rfl ν β then
        smallTaylorCoeff f (0, complexify t) β * ∏ s, P.factor s (complexify t) ^ β s else 0) :=
  flagEvaluation_coeff_of_mem P hf hb ν

end FlagPresentation

end Hilbert16.OneRateLayers
