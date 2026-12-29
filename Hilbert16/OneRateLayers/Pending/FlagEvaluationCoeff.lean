import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.MatchesFinite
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
