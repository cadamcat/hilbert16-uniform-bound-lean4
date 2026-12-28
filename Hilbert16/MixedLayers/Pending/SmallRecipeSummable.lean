import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.Pending.SmallPoleDisk
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallCostGeometry
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.MixedLayers.UnbalancedGeometry
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.OneRateLayers.Pending.FlagBackgroundGerm
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorGerm
/-!
# Summability of the small-slope recipe jets
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {C : MixedCertificate K S}

private theorem small_exponentOfCoordinates_add (x y : Space m) :
    exponentOfCoordinates m (x + y) =
      exponentOfCoordinates m x + exponentOfCoordinates m y := by
  induction m with
  | zero =>
      change (PUnit.unit : PUnit) = PUnit.unit + PUnit.unit
      exact Subsingleton.elim _ _
  | succ m ih =>
      have htail : Fin.tail (x + y) = Fin.tail x + Fin.tail y := by
        funext i
        rfl
      change toLex (x 0 + y 0, exponentOfCoordinates m (Fin.tail (x + y))) =
        toLex (x 0, exponentOfCoordinates m (Fin.tail x)) +
          toLex (y 0, exponentOfCoordinates m (Fin.tail y))
      rw [← toLex_add]
      apply toLex.injective
      simp [htail, ih]

private theorem small_exponentOfCoordinates_neg (x : Space m) :
    exponentOfCoordinates m (-x) = -exponentOfCoordinates m x := by
  have hsum : exponentOfCoordinates m (-x) + exponentOfCoordinates m x = 0 := by
    rw [← small_exponentOfCoordinates_add]
    simp [exponentOfCoordinates_zero]
  exact (eq_neg_iff_add_eq_zero).2 hsum

private theorem small_exponentOfCoordinates_sub (x y : Space m) :
    exponentOfCoordinates m (x - y) =
      exponentOfCoordinates m x - exponentOfCoordinates m y := by
  rw [sub_eq_add_neg, small_exponentOfCoordinates_add, small_exponentOfCoordinates_neg,
    sub_eq_add_neg]

private theorem small_exponentOfCoordinates_nsmul (q : ℕ) (x : Space m) :
    exponentOfCoordinates m ((q : ℝ) • x) = q • exponentOfCoordinates m x := by
  induction q with
  | zero => simp [exponentOfCoordinates_zero]
  | succ q ih =>
      rw [Nat.cast_succ, add_smul, small_exponentOfCoordinates_add, ih]
      simp only [one_smul]
      rw [← succ_nsmul]

private theorem small_exponentOfCoordinates_pos_of_first_positive :
    ∀ {m : ℕ} (x : Space m) (i : Fin m), 0 < x i →
      (∀ j, j < i → x j = 0) → 0 < exponentOfCoordinates m x
  | 0, _, i, _, _ => Fin.elim0 i
  | m + 1, x, i, hi, hzero => by
      cases i using Fin.cases with
      | zero =>
          change 0 < toLex (x 0, exponentOfCoordinates m (Fin.tail x))
          exact Prod.Lex.lt_iff.mpr (Or.inl hi)
      | succ i =>
          have hx0 : x 0 = 0 := hzero 0 (by simp)
          have htail : 0 < exponentOfCoordinates m (Fin.tail x) :=
            small_exponentOfCoordinates_pos_of_first_positive (Fin.tail x) i
              (by change 0 < x i.succ; exact hi) (by
                intro j hj
                apply hzero j.succ
                exact Fin.succ_lt_succ_iff.mpr hj)
          change 0 < toLex (x 0, exponentOfCoordinates m (Fin.tail x))
          rw [hx0]
          exact Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, htail⟩)

private theorem small_exponentCoordinates_neg (ν : Hilbert16.Retest.FlagExponent m) :
    exponentCoordinates m (-ν) = -exponentCoordinates m ν := by
  have hleft := exponentOfCoordinates_coordinates m (-ν)
  have hright : exponentOfCoordinates m (-exponentCoordinates m ν) = -ν := by
    rw [small_exponentOfCoordinates_neg, exponentOfCoordinates_coordinates]
  have h := congrArg (fun x : Hilbert16.Retest.FlagExponent m => exponentCoordinates m x)
    (hleft.trans hright.symm)
  simpa only [exponentCoordinates_ofCoordinates] using h

private theorem small_exists_first_positive_of_exponent_pos :
    ∀ {m : ℕ} {ν : Hilbert16.Retest.FlagExponent m}, 0 < ν →
      ∃ i₀ : Fin m, 0 < exponentCoordinates m ν i₀ ∧
        ∀ j : Fin m, j < i₀ → exponentCoordinates m ν j = 0
  | 0, ν, hν => False.elim (lt_irrefl _ hν)
  | m + 1, ν, hν => by
      have hlex : (0 : ℝ ×ₗ Hilbert16.Retest.FlagExponent m) < ν := hν
      rcases Prod.Lex.lt_iff.mp hlex with hhead | ⟨hhead, htail⟩
      · refine ⟨0, ?_, fun j hj => False.elim (Nat.not_lt_zero j.val hj)⟩
        simpa [exponentCoordinates] using hhead
      · obtain ⟨i₀, hi₀, hzero⟩ := small_exists_first_positive_of_exponent_pos htail
        refine ⟨i₀.succ, ?_, ?_⟩
        · simpa [exponentCoordinates] using hi₀
        · refine Fin.cases ?_ ?_
          · intro _
            simpa [exponentCoordinates] using hhead.symm
          · intro j hj
            have hj' : j < i₀ := Fin.succ_lt_succ_iff.mp hj
            simpa [exponentCoordinates] using hzero j hj'

private theorem small_flagSequence_tendsto_exponent_sum
    (T : FlagSequence F) {ν : Hilbert16.Retest.FlagExponent m} (hν : 0 < ν) :
    Tendsto (fun q => ∑ i, exponentCoordinates m ν i * T.scale q i) atTop atTop := by
  obtain ⟨i₀, hi₀, hbefore⟩ := small_exists_first_positive_of_exponent_pos hν
  let g : ℕ → ℝ := fun q =>
    ∑ i : Fin m, exponentCoordinates m ν i * (T.scale q i / T.scale q i₀)
  have hterm : ∀ i : Fin m,
      Tendsto (fun q => exponentCoordinates m ν i * (T.scale q i / T.scale q i₀))
        atTop (𝓝 (if i = i₀ then exponentCoordinates m ν i₀ else 0)) := by
    intro i
    rcases lt_trichotomy i i₀ with hlt | rfl | hgt
    · rw [if_neg hlt.ne]
      simp [hbefore i hlt]
    · rw [if_pos rfl]
      have hdiv : (fun q => exponentCoordinates m ν i * (T.scale q i / T.scale q i)) =
          fun _ => exponentCoordinates m ν i := by
        ext q
        rw [div_self (T.positive q i).ne', mul_one]
      rw [hdiv]
      exact tendsto_const_nhds
    · rw [if_neg hgt.ne']
      simpa using (T.hierarchy i₀ i hgt).const_mul (exponentCoordinates m ν i)
  have hg : Tendsto g atTop (𝓝 (exponentCoordinates m ν i₀)) := by
    simpa [g] using tendsto_finset_sum Finset.univ (fun i _ => hterm i)
  have hmul : Tendsto (fun q => T.scale q i₀ * g q) atTop atTop :=
    (T.diverges i₀).atTop_mul_pos hi₀ hg
  refine hmul.congr fun q => ?_
  dsimp [g]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hne : T.scale q i₀ ≠ 0 := (T.positive q i₀).ne'
  calc
    T.scale q i₀ * (exponentCoordinates m ν i * (T.scale q i / T.scale q i₀))
        = exponentCoordinates m ν i *
            (T.scale q i₀ * (T.scale q i / T.scale q i₀)) := by ring
    _ = exponentCoordinates m ν i * T.scale q i := by rw [mul_div_cancel₀ _ hne]

private theorem small_reference_log_scale
    (D : RealFlagCoordinates F n b) (q : ℕ) (i : Fin m) (hi : i ∉ Set.range F.freeNode) :
    Real.log (D.flag.scale q i) =
      (∑ l, F.coefficient i l * D.flag.scale q l) + D.flag.background q i := by
  let t : Space n := fun l => D.reference q (Fin.castAdd k l)
  let T : Space k := fun l => D.reference q (Fin.natAdd n l)
  have happend : Fin.append t T = D.reference q := Fin.append_castAdd_natAdd
  have hscale (l : Fin m) : D.scale (Fin.append t T) l = D.flag.scale q l := by
    calc
      D.scale (Fin.append t T) l = D.scale (D.reference q) l := by rw [happend]
      _ = D.flag.scale q l := congrFun (D.reference_scale q).symm l
  have hbackground (l : Fin m) : D.background t l = D.flag.background q l := by
    exact congrFun (D.reference_background q).symm l
  calc
    Real.log (D.flag.scale q i) = Real.log (D.scale (Fin.append t T) i) := by rw [← hscale]
    _ = (∑ l, F.coefficient i l * D.scale (Fin.append t T) l) + D.background t i :=
      D.dependency t (D.reference_ordinary q) T (D.reference_free q) i hi
    _ = (∑ l, F.coefficient i l * D.flag.scale q l) + D.flag.background q i := by
      rw [hbackground]
      congr 1
      apply Finset.sum_congr rfl
      intro l _
      rw [hscale]

private theorem small_primary_scale_gap_positive
    (D : RealFlagCoordinates F n b) (i₀ j : Fin m) (hij : i₀ < j)
    (hi₀ : i₀ ∉ Set.range F.freeNode) (hj : j ∉ Set.range F.freeNode) :
    0 < exponentOfCoordinates m (F.coefficient i₀ - F.coefficient j) := by
  let ν := exponentOfCoordinates m (F.coefficient i₀ - F.coefficient j)
  let μ := -ν
  have hcoord : exponentCoordinates m ν = F.coefficient i₀ - F.coefficient j := by
    simp [ν]
  have hcoordNeg : exponentCoordinates m μ = F.coefficient j - F.coefficient i₀ := by
    dsimp [μ]
    rw [small_exponentCoordinates_neg, hcoord]
    funext l
    simp
  have hratio : Tendsto (fun q => D.flag.scale q j / D.flag.scale q i₀) atTop (𝓝 0) :=
    D.flag.hierarchy i₀ j hij
  have hratioEq (q : ℕ) : D.flag.scale q j / D.flag.scale q i₀ =
      Real.exp ((∑ l, exponentCoordinates m μ l * D.flag.scale q l) +
        (D.flag.background q j - D.flag.background q i₀)) := by
    calc
      D.flag.scale q j / D.flag.scale q i₀ =
          Real.exp (Real.log (D.flag.scale q j) - Real.log (D.flag.scale q i₀)) := by
            rw [Real.exp_sub, Real.exp_log (D.flag.positive q j),
              Real.exp_log (D.flag.positive q i₀)]
      _ = Real.exp ((∑ l, exponentCoordinates m μ l * D.flag.scale q l) +
          (D.flag.background q j - D.flag.background q i₀)) := by
            have hlogj := small_reference_log_scale D q j hj
            have hlogi := small_reference_log_scale D q i₀ hi₀
            rw [hlogj, hlogi]
            congr 1
            calc
              (∑ l, F.coefficient j l * D.flag.scale q l + D.flag.background q j) -
                  (∑ l, F.coefficient i₀ l * D.flag.scale q l + D.flag.background q i₀) =
                  ((∑ l, F.coefficient j l * D.flag.scale q l) -
                    (∑ l, F.coefficient i₀ l * D.flag.scale q l)) +
                    (D.flag.background q j - D.flag.background q i₀) := by ring
              _ = (∑ l, (F.coefficient j l * D.flag.scale q l -
                    F.coefficient i₀ l * D.flag.scale q l)) +
                    (D.flag.background q j - D.flag.background q i₀) := by
                  rw [← Finset.sum_sub_distrib]
              _ = (∑ l, exponentCoordinates m μ l * D.flag.scale q l) +
                    (D.flag.background q j - D.flag.background q i₀) := by
                  congr 1
                  apply Finset.sum_congr rfl
                  intro l _
                  rw [congrFun hcoordNeg l]
                  simp only [Pi.sub_apply]
                  ring
  by_contra hνpos
  have hνle : ν ≤ 0 := le_of_not_gt hνpos
  have hμ : 0 ≤ μ := by dsimp [μ]; exact neg_nonneg.mpr hνle
  have hsum_nonneg : ∀ᶠ q in atTop,
      0 ≤ ∑ l, exponentCoordinates m μ l * D.flag.scale q l := by
    by_cases hμ0 : μ = 0
    · have hcoordZero : exponentCoordinates m μ = 0 := by
        rw [hμ0]
        rw [← exponentOfCoordinates_zero m, exponentCoordinates_ofCoordinates]
      exact Eventually.of_forall fun q => by simp [hcoordZero]
    · have hμpos : 0 < μ := lt_of_le_of_ne hμ (Ne.symm hμ0)
      exact (small_flagSequence_tendsto_exponent_sum D.flag hμpos).eventually
        (eventually_ge_atTop 0)
  have hbackground_lower : ∀ q,
      -2 * D.backgroundBound ≤ D.flag.background q j - D.flag.background q i₀ := by
    intro q
    let t : Space n := fun l => D.reference q (Fin.castAdd k l)
    have hcoordBound (l : Fin m) : |D.flag.background q l| ≤ D.backgroundBound := by
      rw [D.reference_background q]
      calc
        |D.background t l| = ‖D.background t l‖ := by rw [Real.norm_eq_abs]
        _ ≤ ‖D.background t‖ := norm_le_pi_norm _ _
        _ ≤ D.backgroundBound := D.background_bounded t (D.reference_ordinary q)
    have hlower := (abs_le.mp (hcoordBound j)).1
    have hupper := (abs_le.mp (hcoordBound i₀)).2
    linarith
  have hratio_lower : ∀ᶠ q in atTop,
      Real.exp (-2 * D.backgroundBound) ≤ D.flag.scale q j / D.flag.scale q i₀ := by
    filter_upwards [hsum_nonneg] with q hq
    rw [hratioEq]
    exact Real.exp_le_exp.mpr (by linarith [hbackground_lower q])
  have hratio_upper : ∀ᶠ q in atTop,
      D.flag.scale q j / D.flag.scale q i₀ < Real.exp (-2 * D.backgroundBound) :=
    hratio.eventually (Iio_mem_nhds (Real.exp_pos _))
  obtain ⟨q, hq⟩ := hratio_lower.and hratio_upper |>.exists
  exact (not_lt_of_ge hq.1) hq.2

private def smallPrimaryLead (P : PrimaryCombination D) : Fin m :=
  Classical.choose P.positive_leading

private theorem smallPrimaryLead_spec (P : PrimaryCombination D) :
    0 < P.coefficient (smallPrimaryLead P) ∧
      ∀ j, j < smallPrimaryLead P → P.coefficient j = 0 :=
  Classical.choose_spec P.positive_leading

private theorem small_lead_unique (P : PrimaryCombination D) (i : Fin m)
    (hi : 0 < P.coefficient i) (hbefore : ∀ j, j < i → P.coefficient j = 0) :
    smallPrimaryLead P = i := by
  let i₀ := smallPrimaryLead P
  have hspec := smallPrimaryLead_spec P
  have hle : i₀ ≤ i := by
    by_contra hnot
    exact (ne_of_gt hi) (hspec.2 i (lt_of_not_ge hnot))
  have hge : i ≤ i₀ := by
    by_contra hnot
    exact (ne_of_gt hspec.1) (hbefore i₀ (lt_of_not_ge hnot))
  exact le_antisymm hle hge

private def smallPrimaryClockTermGerm (P : PrimaryCombination D) (i : Fin m) :
    ComplexOrdinaryGerm b :=
  ordinaryGermAt b (fun _ => ((P.coefficient i : ℝ) : ℂ)) *
    ordinaryGermAt b (fun t => (Real.exp (D.background t i) : ℂ))

private theorem small_primaryClockTerm_eq_single (P : PrimaryCombination D) (i : Fin m) :
    flagConstant m (fun _ => ((P.coefficient i : ℝ) : ℂ)) * formalScale D i =
      Hilbert16.Retest.CoefficientArray.single (exponentOfCoordinates m (-(F.coefficient i)))
        (smallPrimaryClockTermGerm P i) := by
  let cG : ComplexOrdinaryGerm b := ordinaryGermAt b (fun _ => ((P.coefficient i : ℝ) : ℂ))
  let bG : ComplexOrdinaryGerm b :=
    ordinaryGermAt b (fun t => (Real.exp (D.background t i) : ℂ))
  let g : Hilbert16.Retest.FlagExponent m := exponentOfCoordinates m (-(F.coefficient i))
  change Hilbert16.Retest.CoefficientArray.constantHom m _ cG *
      (Hilbert16.Retest.CoefficientArray.monomial g *
        Hilbert16.Retest.CoefficientArray.constantHom m _ bG) =
    Hilbert16.Retest.CoefficientArray.single g (cG * bG)
  calc
    Hilbert16.Retest.CoefficientArray.constantHom m _ cG *
        (Hilbert16.Retest.CoefficientArray.monomial g *
          Hilbert16.Retest.CoefficientArray.constantHom m _ bG) =
        Hilbert16.Retest.CoefficientArray.monomial g *
          (Hilbert16.Retest.CoefficientArray.constantHom m _ cG *
            Hilbert16.Retest.CoefficientArray.constantHom m _ bG) := by ring
    _ = Hilbert16.Retest.CoefficientArray.monomial g *
        Hilbert16.Retest.CoefficientArray.constantHom m _ (cG * bG) := by
      rw [← map_mul]
    _ = Hilbert16.Retest.CoefficientArray.single g (cG * bG) :=
      (Hilbert16.Retest.CoefficientArray.single_eq_monomial_mul_constant g (cG * bG)).symm

private def smallPrimaryClockTerm (P : PrimaryCombination D) (i : Fin m) :
    FlagArray m n b :=
  Hilbert16.Retest.CoefficientArray.single (exponentOfCoordinates m (-(F.coefficient i)))
    (smallPrimaryClockTermGerm P i)

private theorem small_primaryClock_eq_sum {r : ℕ}
    (primary : Fin r → PrimaryCombination D) (j : Fin r) :
    formalClock D (ClockExpression.primary (primary := primary) j) =
      (∑ i : Fin m, smallPrimaryClockTerm (primary j) i) +
        Hilbert16.Retest.CoefficientArray.single 0 (ordinaryGermAt b
          (fun t => (((primary j).ordinary.value t : ℝ) : ℂ))) := by
  change (∑ i : Fin m,
      flagConstant m (fun _ => (((primary j).coefficient i : ℝ) : ℂ)) * formalScale D i) +
        flagConstant m (fun t => (((primary j).ordinary.value t : ℝ) : ℂ)) =
      (∑ i : Fin m, smallPrimaryClockTerm (primary j) i) +
        Hilbert16.Retest.CoefficientArray.single 0 (ordinaryGermAt b
          (fun t => (((primary j).ordinary.value t : ℝ) : ℂ)))
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    exact small_primaryClockTerm_eq_single (primary j) i

private theorem small_coeff_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → FlagArray m n b) (e : Hilbert16.Retest.FlagExponent m) :
    (∑ i ∈ s, f i).coeff e = ∑ i ∈ s, (f i).coeff e := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha, Hilbert16.Retest.CoefficientArray.coeff_add,
        Pi.add_apply, ih]

private theorem small_support_finset_sum_subset {ι : Type*} [Fintype ι]
    (f : ι → FlagArray m n b) :
    Function.support (∑ i, f i).coeff ⊆ ⋃ i, Function.support (f i).coeff := by
  classical
  intro e he
  have hcoeff := small_coeff_finset_sum Finset.univ f e
  change (∑ i, f i).coeff e ≠ 0 at he
  rw [hcoeff] at he
  by_contra hnot
  simp only [Set.mem_iUnion, not_exists] at hnot
  have hzero : ∑ i, (f i).coeff e = 0 := Finset.sum_eq_zero fun i _ => by
    by_contra hne
    exact hnot i (by simpa [Function.mem_support] using hne)
  exact he hzero

private theorem small_single_support_spec {e g : Hilbert16.Retest.FlagExponent m}
    {c : ComplexOrdinaryGerm b}
    (he : e ∈ Function.support (Hilbert16.Retest.CoefficientArray.single g c).coeff) :
    e = g ∧ c ≠ 0 := by
  change (Hilbert16.Retest.CoefficientArray.single g c).coeff e ≠ 0 at he
  rw [Hilbert16.Retest.CoefficientArray.coeff_single] at he
  by_cases h : e = g
  · subst e
    simp at he
    exact ⟨rfl, he⟩
  · simp [h] at he

private theorem small_ordinaryGermAt_zero :
    ordinaryGermAt b (fun _ : Space n => (0 : ℂ)) = 0 := by
  classical
  dsimp [ordinaryGermAt]
  split_ifs with h
  · apply Subtype.ext
    exact Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => rfl)
  · rfl

private theorem small_primaryClock_support_lower {r : ℕ}
    (primary : Fin r → PrimaryCombination D) (j : Fin r) :
    ∀ e ∈ Function.support (formalClock D (ClockExpression.primary (primary := primary) j)).coeff,
      exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (primary j)))) ≤ e := by
  let P := primary j
  let i₀ := smallPrimaryLead P
  let g : Hilbert16.Retest.FlagExponent m := exponentOfCoordinates m (-(F.coefficient i₀))
  have hlead := smallPrimaryLead_spec P
  have hi₀free : i₀ ∉ Set.range F.freeNode := P.primary_logs i₀ (ne_of_gt hlead.1)
  obtain ⟨l, hl, hFpos, hFzero⟩ := F.leading i₀ hi₀free
  have hFlex : 0 < exponentOfCoordinates m (F.coefficient i₀) :=
    small_exponentOfCoordinates_pos_of_first_positive (F.coefficient i₀) l hFpos hFzero
  have hgneg : g < 0 := by
    dsimp [g]
    rw [small_exponentOfCoordinates_neg]
    exact neg_neg_of_pos hFlex
  have hdecomp := small_primaryClock_eq_sum primary j
  intro e he
  rw [hdecomp] at he
  have hparts : e ∈ Function.support (∑ i : Fin m, smallPrimaryClockTerm P i).coeff ∪
      Function.support (Hilbert16.Retest.CoefficientArray.single 0
        (ordinaryGermAt b (fun t => ((P.ordinary.value t : ℝ) : ℂ)))).coeff :=
    Function.support_add _ _ he
  rcases hparts with hsum | hord
  · have hsome : ∃ i : Fin m,
        e ∈ Function.support (smallPrimaryClockTerm P i).coeff := by
      exact Set.mem_iUnion.mp ((small_support_finset_sum_subset (smallPrimaryClockTerm P)) hsum)
    rcases hsome with ⟨i, hi⟩
    have hs := small_single_support_spec hi
    have hci : P.coefficient i ≠ 0 := by
      intro hzero
      have hc : ordinaryGermAt b (fun _ : Space n => ((P.coefficient i : ℝ) : ℂ)) = 0 := by
        have hf : (fun _ : Space n => ((P.coefficient i : ℝ) : ℂ)) = fun _ => (0 : ℂ) := by
          funext t
          simp [hzero]
        rw [hf, small_ordinaryGermAt_zero]
      have : smallPrimaryClockTermGerm P i = 0 := by
        simp [smallPrimaryClockTermGerm, hc]
      exact hs.2 this
    have hleadle : i₀ ≤ i := by
      by_contra hnot
      exact hci (hlead.2 i (lt_of_not_ge hnot))
    rcases lt_or_eq_of_le hleadle with hlt | heq
    · have hgap : 0 < exponentOfCoordinates m (F.coefficient i₀ - F.coefficient i) :=
        small_primary_scale_gap_positive D i₀ i hlt hi₀free (P.primary_logs i hci)
      have hdiff : exponentOfCoordinates m (-(F.coefficient i)) - g =
          exponentOfCoordinates m (F.coefficient i₀ - F.coefficient i) := by
        dsimp [g]
        rw [← small_exponentOfCoordinates_sub]
        congr 1
        ext t
        simp
        ring
      have hgt : g < exponentOfCoordinates m (-(F.coefficient i)) := by
        apply sub_pos.mp
        rw [hdiff]
        exact hgap
      rw [hs.1]
      exact hgt.le
    · subst i
      exact le_of_eq (by simpa [g, smallPrimaryClockTerm] using hs.1.symm)
  · have he0 : e = 0 := (small_single_support_spec hord).1
    subst e
    exact hgneg.le

private theorem small_vector_vanish_before {v : Space m} {i : Fin m}
    (hv : ∀ j, j ≤ i → v j = 0) :
    ∀ j, j ≤ i → exponentCoordinates m (exponentOfCoordinates m v) j = 0 := by
  intro j hj
  simpa using hv j hj

/-- A clock correction is a gap `F_i₀ - F_j` or the row `F_i₀`; both vanish through node `i₀`. -/
private theorem small_clockGap_vanish {i₀ j : Fin m} (hij : i₀ ≤ j) (t : Fin m) (ht : t ≤ i₀) :
    (F.coefficient i₀ - F.coefficient j) t = 0 := by
  have hi := F.triangular i₀ t ht
  have hj : F.coefficient j t = 0 := F.triangular j t (le_trans ht hij)
  simp [hi, hj]

private def smallClockCorrection (g : Hilbert16.Retest.FlagExponent m)
    (x : FlagArray m n b) : FlagArray m n b :=
  Hilbert16.Retest.CoefficientArray.monomial (-g) * x

private def smallCorrectionAlphabet (g : Hilbert16.Retest.FlagExponent m)
    (x : FlagArray m n b) : Set (Hilbert16.Retest.FlagExponent m) :=
  Function.support (smallClockCorrection g x).coeff \ {0}

private theorem small_shifted_support_nonneg {x : FlagArray m n b}
    {g : Hilbert16.Retest.FlagExponent m}
    (hfloor : ∀ e ∈ Function.support x.coeff, g ≤ e) :
    ∀ e ∈ Function.support (smallClockCorrection g x).coeff, 0 ≤ e := by
  intro e he
  obtain ⟨a, ha, e₂, he₂, hsum⟩ :=
    Hilbert16.Retest.CoefficientArray.support_mul_subset
      (Hilbert16.Retest.CoefficientArray.monomial (-g)) x he
  have ha' : a = -g := by
    have hsingle := Hilbert16.Retest.CoefficientArray.support_single_subset
      (-g) (1 : ComplexOrdinaryGerm b) ha
    exact Set.mem_singleton_iff.mp hsingle
  have hnonneg : 0 ≤ -g + e₂ := by
    calc
      0 ≤ e₂ - g := sub_nonneg.mpr (hfloor e₂ he₂)
      _ = -g + e₂ := by abel
  rw [← hsum, ha']
  exact hnonneg

private theorem small_clockCorrection_data (g : Hilbert16.Retest.FlagExponent m)
    (x : FlagArray m n b)
    (hfloor : ∀ e ∈ Function.support x.coeff, g ≤ e) :
    Hilbert16.Retest.PrefixLeftFinite (smallCorrectionAlphabet g x) ∧
      (∀ e ∈ smallCorrectionAlphabet g x, 0 < e) ∧
      Function.support (smallClockCorrection g x).coeff ⊆
        (AddSubmonoid.closure (smallCorrectionAlphabet g x) :
          Set (Hilbert16.Retest.FlagExponent m)) := by
  let E := smallCorrectionAlphabet g x
  have hPF : Hilbert16.Retest.PrefixLeftFinite E :=
    (smallClockCorrection g x).prefixLeftFinite.mono Set.diff_subset
  have hpos : ∀ e ∈ E, 0 < e := by
    intro e he
    have hn := small_shifted_support_nonneg hfloor e he.1
    exact lt_of_le_of_ne hn (Ne.symm he.2)
  have hclosure :
      Function.support (smallClockCorrection g x).coeff ⊆
        (AddSubmonoid.closure E : Set _) := by
    intro e he
    by_cases he0 : e = 0
    · subst e
      exact AddSubmonoid.zero_mem _
    · exact AddSubmonoid.subset_closure ⟨he, he0⟩
  exact ⟨hPF, hpos, hclosure⟩

private theorem small_monomial_shift_cancel (g : Hilbert16.Retest.FlagExponent m)
    (x : FlagArray m n b) :
    Hilbert16.Retest.CoefficientArray.monomial g *
        (Hilbert16.Retest.CoefficientArray.monomial (-g) * x) = x := by
  calc
    Hilbert16.Retest.CoefficientArray.monomial g *
        (Hilbert16.Retest.CoefficientArray.monomial (-g) * x) =
        (Hilbert16.Retest.CoefficientArray.monomial g *
          Hilbert16.Retest.CoefficientArray.monomial (-g)) * x := by ring
    _ = (1 : FlagArray m n b) * x := by
      rw [Hilbert16.Retest.CoefficientArray.monomial_mul, add_neg_cancel,
        Hilbert16.Retest.CoefficientArray.monomial_zero]
    _ = x := one_mul _

private theorem small_support_pow_subset_closure {x : FlagArray m n b}
    {E : Set (Hilbert16.Retest.FlagExponent m)}
    (hx : Function.support x.coeff ⊆
      (AddSubmonoid.closure E : Set (Hilbert16.Retest.FlagExponent m))) :
    ∀ q, Function.support (x ^ q).coeff ⊆
      (AddSubmonoid.closure E : Set (Hilbert16.Retest.FlagExponent m)) := by
  intro q
  induction q with
  | zero =>
      intro e he
      by_cases he0 : e = 0
      · subst e
        exact AddSubmonoid.zero_mem _
      · exact (he (by simp [he0])).elim
  | succ q ih =>
      intro e he
      rw [pow_succ] at he
      obtain ⟨e₁, he₁, e₂, he₂, hsum⟩ :=
        Hilbert16.Retest.CoefficientArray.support_mul_subset (x ^ q) x he
      change e₁ + e₂ = e at hsum
      rw [← hsum]
      exact AddSubmonoid.add_mem _ (ih he₁) (hx he₂)

private theorem small_monomial_pow (g : Hilbert16.Retest.FlagExponent m) (q : ℕ) :
    (Hilbert16.Retest.CoefficientArray.monomial g : FlagArray m n b) ^ q =
      Hilbert16.Retest.CoefficientArray.monomial (q • g) := by
  induction q with
  | zero => simp [Hilbert16.Retest.CoefficientArray.monomial_zero]
  | succ q ih =>
      rw [pow_succ, ih, Hilbert16.Retest.CoefficientArray.monomial_mul]
      simp [succ_nsmul, add_comm]

private theorem small_power_shifted_support {x y : FlagArray m n b}
    {E : Set (Hilbert16.Retest.FlagExponent m)}
    (g : Hilbert16.Retest.FlagExponent m)
    (hfactor : x = Hilbert16.Retest.CoefficientArray.monomial g * y)
    (hy : Function.support y.coeff ⊆
      (AddSubmonoid.closure E : Set (Hilbert16.Retest.FlagExponent m))) (q : ℕ) :
    Function.support (x ^ q).coeff ⊆
      ({q • g} : Set (Hilbert16.Retest.FlagExponent m)) +
        (AddSubmonoid.closure E : Set (Hilbert16.Retest.FlagExponent m)) := by
  intro e he
  rw [hfactor, mul_pow, small_monomial_pow] at he
  obtain ⟨e₁, he₁, e₂, he₂, hsum⟩ :=
    Hilbert16.Retest.CoefficientArray.support_mul_subset _ _ he
  have he₁' : e₁ = q • g := by
    have hsingle := Hilbert16.Retest.CoefficientArray.support_single_subset
      (q • g) (1 : ComplexOrdinaryGerm b) he₁
    exact Set.mem_singleton_iff.mp hsingle
  refine ⟨q • g, Set.mem_singleton _, e₂, small_support_pow_subset_closure hy q he₂, ?_⟩
  rw [← he₁']
  exact hsum

private theorem small_formalDecayRate_support {r : ℕ}
    {primary : Fin r → PrimaryCombination D} (i : Fin r) (rho : ℝ) :
    Function.support
        (formalDecayRate D (ClockExpression.primary (primary := primary) i) rho).coeff ⊆
      {exponentOfCoordinates m (rho • (primary i).coefficient)} := by
  change Function.support
      (Hilbert16.Retest.CoefficientArray.monomial
          (exponentOfCoordinates m (rho • (primary i).coefficient)) *
        Hilbert16.Retest.CoefficientArray.constantHom m _
          (ordinaryGermAt b
            (fun t => (Real.exp (-(rho * (primary i).ordinary.value t)) : ℂ)))).coeff ⊆ _
  intro e he
  obtain ⟨e₁, he₁, e₂, he₂, hsum⟩ :=
    Hilbert16.Retest.CoefficientArray.support_mul_subset _ _ he
  have he₁' : e₁ = exponentOfCoordinates m (rho • (primary i).coefficient) := by
    exact Set.mem_singleton_iff.mp
      (Hilbert16.Retest.CoefficientArray.support_single_subset _ _ he₁)
  have he₂' : e₂ = 0 := by
    exact Set.mem_singleton_iff.mp
      (Hilbert16.Retest.CoefficientArray.support_constantHom_subset _ he₂)
  have hsum' : e₁ + e₂ = e := hsum
  rw [← hsum', he₁', he₂', add_zero]
  exact Set.mem_singleton _

private theorem small_nonneg_of_mem_closure
    {A : Set (Hilbert16.Retest.FlagExponent m)} (hA : ∀ a ∈ A, 0 < a) {x : Hilbert16.Retest.FlagExponent m}
    (hx : x ∈ AddSubmonoid.closure A) : 0 ≤ x := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx => exact (hA x hx).le
  | zero => exact le_rfl
  | add x y _ _ ihx ihy => exact add_nonneg ihx ihy

private noncomputable def smallGeometricStep
    {S : Set (Hilbert16.Retest.FlagExponent m)} (hS : S.IsPWO)
    (x : HahnSeries (Hilbert16.Retest.FlagExponent m) (ComplexOrdinaryGerm b))
    (hpos : ∀ g ∈ x.support, 0 < g)
    (e : {g // g ∈ S}) (read : ∀ c : {g // g ∈ S}, c.val < e.val → ComplexOrdinaryGerm b) :
    ComplexOrdinaryGerm b := by
  classical
  by_cases he0 : e.val = 0
  · exact 1
  · let T := Finset.antidiagonal x.isPWO_support hS e.val
    exact T.attach.sum fun p =>
      x.coeff p.1.1 * read ⟨p.1.2, (Finset.mem_antidiagonal.mp p.2).2.1⟩ (by
        have hp := Finset.mem_antidiagonal.mp p.2
        change p.1.2 < e.val
        rw [← hp.2.2]
        exact lt_add_of_pos_left p.1.2 (hpos p.1.1 hp.1))

private noncomputable def smallGeometricCoeffOn
    {S : Set (Hilbert16.Retest.FlagExponent m)} (hS : S.IsPWO)
    (x : HahnSeries (Hilbert16.Retest.FlagExponent m) (ComplexOrdinaryGerm b))
    (hpos : ∀ g ∈ x.support, 0 < g) :
    {g // g ∈ S} → ComplexOrdinaryGerm b :=
  hS.isWF.fix (smallGeometricStep hS x hpos)

private theorem smallGeometricCoeffOn_eq
    {S : Set (Hilbert16.Retest.FlagExponent m)} (hS : S.IsPWO)
    (x : HahnSeries (Hilbert16.Retest.FlagExponent m) (ComplexOrdinaryGerm b))
    (hpos : ∀ g ∈ x.support, 0 < g)
    (e : {g // g ∈ S}) :
    smallGeometricCoeffOn hS x hpos e =
      smallGeometricStep hS x hpos e (fun c _ => smallGeometricCoeffOn hS x hpos c) := by
  exact hS.isWF.fix_eq (smallGeometricStep hS x hpos) e

private theorem small_array_unit_of_leading_term
    (q : FlagArray m n b) (g : Hilbert16.Retest.FlagExponent m)
    (c0 : ComplexOrdinaryGerm b) (hg : 0 < -g)
    (hlower : ∀ e ∈ Function.support q.coeff, g ≤ e)
    (hlead : q.coeff g = c0) (ha : IsUnit c0) :
    IsUnit q ∧ ArrayPositive (Ring.inverse q) ∧
      Function.support (Ring.inverse q).coeff ⊆
        ({-g} : Set (Hilbert16.Retest.FlagExponent m)) +
          (AddSubmonoid.closure (smallCorrectionAlphabet g q) :
            Set (Hilbert16.Retest.FlagExponent m)) := by
  classical
  let qH : HahnSeries (Hilbert16.Retest.FlagExponent m) (ComplexOrdinaryGerm b) :=
    q.toHahnSeries
  let u : HahnSeries (Hilbert16.Retest.FlagExponent m) (ComplexOrdinaryGerm b) :=
    HahnSeries.single (-g) (Ring.inverse c0)
  let x : HahnSeries (Hilbert16.Retest.FlagExponent m) (ComplexOrdinaryGerm b) :=
    1 - u * qH
  have hcancel : (u * qH).coeff 0 = 1 := by
    rw [HahnSeries.coeff_single_mul]
    have hcoeff : qH.coeff g = c0 := by
      simpa [qH, Hilbert16.Retest.CoefficientArray.toHahnSeries] using hlead
    have heq : (0 : Hilbert16.Retest.FlagExponent m) - (-g) = g := by simp
    rw [heq, hcoeff, Ring.inverse_mul_cancel c0 ha]
  have hxzero : x.coeff 0 = 0 := by
    simp [x, hcancel]
  have huSupport : u.support ⊆ {-g} := by
    dsimp [u]
    exact HahnSeries.support_single_subset
  have huPF : Hilbert16.Retest.PrefixLeftFinite u.support :=
    (Hilbert16.Retest.PrefixLeftFinite.of_finite (Set.finite_singleton (-g))).mono huSupport
  have hqPF : Hilbert16.Retest.PrefixLeftFinite qH.support := by
    dsimp [qH]
    exact q.prefixLeftFinite
  have honeSupport : (1 : HahnSeries (Hilbert16.Retest.FlagExponent m)
      (ComplexOrdinaryGerm b)).support ⊆ {0} := by
    intro e he
    change (1 : HahnSeries (Hilbert16.Retest.FlagExponent m)
      (ComplexOrdinaryGerm b)).coeff e ≠ 0 at he
    change e = 0
    by_cases he0 : e = 0
    · exact he0
    · have hz : (1 : HahnSeries (Hilbert16.Retest.FlagExponent m)
          (ComplexOrdinaryGerm b)).coeff e = 0 := by simp [he0]
      exact (he hz).elim
  have honePF : Hilbert16.Retest.PrefixLeftFinite
      (1 : HahnSeries (Hilbert16.Retest.FlagExponent m)
        (ComplexOrdinaryGerm b)).support :=
    (Hilbert16.Retest.PrefixLeftFinite.of_finite (Set.finite_singleton
      (0 : Hilbert16.Retest.FlagExponent m))).mono honeSupport
  have hprodPF : Hilbert16.Retest.PrefixLeftFinite (u * qH).support :=
    (huPF.add hqPF).mono (HahnSeries.support_mul_subset (x := u) (y := qH))
  have hnegProdPF : Hilbert16.Retest.PrefixLeftFinite (-(u * qH)).support := by
    simpa using hprodPF
  have hxSupportSubset : x.support ⊆
      (1 : HahnSeries (Hilbert16.Retest.FlagExponent m)
        (ComplexOrdinaryGerm b)).support ∪ (-(u * qH)).support := by
    intro e he
    have he' : e ∈ (1 + -(u * qH)).support := by simpa [x, sub_eq_add_neg] using he
    exact HahnSeries.support_add_subset (1 : HahnSeries _ _) (-(u * qH)) he'
  have hxPF : Hilbert16.Retest.PrefixLeftFinite x.support :=
    (honePF.union hnegProdPF).mono hxSupportSubset
  have hxPositive : ∀ e ∈ x.support, 0 < e := by
    intro e he
    have he' : e ∈ (1 : HahnSeries (Hilbert16.Retest.FlagExponent m)
        (ComplexOrdinaryGerm b)).support ∪ (-(u * qH)).support := hxSupportSubset he
    rcases he' with hOne | hProdNeg
    · have he0 : e = 0 := Set.mem_singleton_iff.mp (honeSupport hOne)
      subst e
      change x.coeff 0 ≠ 0 at he
      exact (he hxzero).elim
    · have hProd : e ∈ (u * qH).support := by simpa using hProdNeg
      have hxe : x.coeff e ≠ 0 := by simpa using he
      obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := HahnSeries.support_mul_subset hProd
      have he₁val : e₁ = -g := Set.mem_singleton_iff.mp (huSupport he₁)
      subst e₁
      have heNonneg : 0 ≤ -g + e₂ := by
        have he₂lower := hlower e₂ he₂
        simpa [sub_eq_add_neg, add_comm] using (sub_nonneg.mpr he₂lower)
      have heNe : -g + e₂ ≠ 0 := by
        intro heZero
        apply hxe
        simpa [heZero] using hxzero
      exact lt_of_le_of_ne heNonneg heNe.symm
  let S : Set (Hilbert16.Retest.FlagExponent m) := AddSubmonoid.closure x.support
  have hSPF : Hilbert16.Retest.PrefixLeftFinite S :=
    Hilbert16.Retest.PrefixLeftFinite.addSubmonoid_closure hxPF hxPositive
  have hSPWO : S.IsPWO := hSPF.isPWO
  let pOn : {e // e ∈ S} → ComplexOrdinaryGerm b :=
    smallGeometricCoeffOn hSPWO x hxPositive
  let pCoeff : Hilbert16.Retest.FlagExponent m → ComplexOrdinaryGerm b := fun e =>
    if he : e ∈ S then pOn ⟨e, he⟩ else 0
  have hpSupport : Function.support pCoeff ⊆ S := by
    intro e he
    by_cases heS : e ∈ S
    · exact heS
    · change pCoeff e ≠ 0 at he
      simp [pCoeff, heS] at he
  let pH : HahnSeries (Hilbert16.Retest.FlagExponent m) (ComplexOrdinaryGerm b) := {
    coeff := pCoeff
    isPWO_support' := hSPWO.mono hpSupport
  }
  have hpPF : Hilbert16.Retest.PrefixLeftFinite pH.support := hSPF.mono hpSupport
  have hpOnEq (e : {e // e ∈ S}) :
      pOn e = smallGeometricStep hSPWO x hxPositive e (fun q _ => pOn q) :=
    smallGeometricCoeffOn_eq hSPWO x hxPositive e
  have hprodCoeff (e : Hilbert16.Retest.FlagExponent m) :
      (x * pH).coeff e =
        (Finset.antidiagonal x.isPWO_support hSPWO e).attach.sum
          (fun p => x.coeff p.1.1 * pH.coeff p.1.2) := by
    let T := Finset.antidiagonal x.isPWO_support hSPWO e
    let U := Finset.antidiagonal x.isPWO_support pH.isPWO_support e
    have hsubset : U ⊆ T := by
      intro p hp
      have hp' : p.1 ∈ x.support ∧ p.2 ∈ pH.support ∧ p.1 + p.2 = e :=
        Finset.mem_antidiagonal.mp hp
      exact Finset.mem_antidiagonal.mpr ⟨hp'.1, hpSupport hp'.2.1, hp'.2.2⟩
    have hzero : ∀ p ∈ T, p ∉ U → x.coeff p.1 * pH.coeff p.2 = 0 := by
      intro p hp hpnot
      have hp' : p.1 ∈ x.support ∧ p.2 ∈ S ∧ p.1 + p.2 = e :=
        Finset.mem_antidiagonal.mp hp
      have hpBnot : p.2 ∉ pH.support := by
        intro hpB
        apply hpnot
        exact Finset.mem_antidiagonal.mpr ⟨hp'.1, hpB, hp'.2.2⟩
      have hpCoeff : pH.coeff p.2 = 0 := by
        by_contra hpNe
        exact hpBnot (by change p.2 ∈ Function.support pH.coeff; exact hpNe)
      simp [hpCoeff]
    calc
      (x * pH).coeff e = ∑ p ∈ U, x.coeff p.1 * pH.coeff p.2 := by
        rw [HahnSeries.coeff_mul]
      _ = ∑ p ∈ T, x.coeff p.1 * pH.coeff p.2 := Finset.sum_subset hsubset hzero
      _ = T.attach.sum (fun p => x.coeff p.1.1 * pH.coeff p.1.2) := by
        exact (T.sum_attach (fun p => x.coeff p.1 * pH.coeff p.2)).symm
  have hrec (e : Hilbert16.Retest.FlagExponent m) (heS : e ∈ S) (he0 : e ≠ 0) :
      pH.coeff e =
        (Finset.antidiagonal x.isPWO_support hSPWO e).attach.sum
          (fun p => x.coeff p.1.1 * pH.coeff p.1.2) := by
    let eS : {g // g ∈ S} := ⟨e, heS⟩
    have hleft : pH.coeff e = pOn eS := by
      change pCoeff e = pOn eS
      simp only [pCoeff, dif_pos heS]
      rfl
    calc
      pH.coeff e = pOn eS := hleft
      _ = smallGeometricStep hSPWO x hxPositive eS (fun q _ => pOn q) := hpOnEq eS
      _ = (Finset.antidiagonal x.isPWO_support hSPWO e).attach.sum
          (fun p => x.coeff p.1.1 * pH.coeff p.1.2) := by
        have heS0 : eS.val ≠ 0 := by simpa [eS] using he0
        simp [smallGeometricStep, eS, heS0]
        apply Finset.sum_congr rfl
        intro p hp
        have hp' := Finset.mem_antidiagonal.mp p.2
        simp [pH, pCoeff, hp'.2.1]
  have hzeroS : (0 : Hilbert16.Retest.FlagExponent m) ∈ S := by simp [S]
  let eZero : {g // g ∈ S} := ⟨0, hzeroS⟩
  have hpOnZero : pOn eZero = 1 := by
    calc
      pOn eZero = smallGeometricStep hSPWO x hxPositive eZero (fun q _ => pOn q) :=
        hpOnEq eZero
      _ = 1 := by simp [smallGeometricStep, eZero]
  have hpZero : pH.coeff 0 = 1 := by
    change pCoeff 0 = 1
    change (if he : (0 : Hilbert16.Retest.FlagExponent m) ∈ S then
      pOn ⟨0, he⟩ else 0) = 1
    rw [dif_pos hzeroS]
    simpa [eZero] using hpOnZero
  have hTzero :
      Finset.antidiagonal x.isPWO_support hSPWO
        (0 : Hilbert16.Retest.FlagExponent m) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hp' : p.1 ∈ x.support ∧ p.2 ∈ S ∧ p.1 + p.2 = 0 :=
      Finset.mem_antidiagonal.mp hp
    have hpPos := hxPositive p.1 hp'.1
    have hpNonneg := small_nonneg_of_mem_closure hxPositive hp'.2.1
    have hpSumPos : 0 < p.1 + p.2 :=
      lt_of_le_of_lt hpNonneg (lt_add_of_pos_left p.2 hpPos)
    rw [hp'.2.2] at hpSumPos
    exact (lt_irrefl 0) hpSumPos
  have hpProductSupport : (x * pH).support ⊆ S := by
    intro e he
    obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := HahnSeries.support_mul_subset he
    exact (AddSubmonoid.closure x.support).add_mem
      (AddSubmonoid.subset_closure he₁) (hpSupport he₂)
  have hgeom : (1 - x) * pH = 1 := by
    calc
      (1 - x) * pH = pH - x * pH := by ring
      _ = 1 := by
        ext e
        rw [HahnSeries.coeff_sub, HahnSeries.coeff_one]
        by_cases heS : e ∈ S
        · by_cases he0 : e = 0
          · subst e
            rw [hpZero, hprodCoeff, hTzero]
            simp
          · rw [hrec e heS he0, hprodCoeff]
            simp [he0]
        · have hpCoeff : pH.coeff e = 0 := by
            change pCoeff e = 0
            simp [pCoeff, heS]
          have hprod : (x * pH).coeff e = 0 := by
            by_contra hpNe
            have heProd : e ∈ (x * pH).support := by
              change (x * pH).coeff e ≠ 0
              exact hpNe
            exact heS (hpProductSupport heProd)
          have he0 : e ≠ 0 := by
            intro heq
            subst e
            exact heS (by simp [S])
          simp [hpCoeff, hprod, if_neg he0]
  let p := pH
  let vH := u * p
  have hvPF : Hilbert16.Retest.PrefixLeftFinite vH.support :=
    (huPF.add hpPF).mono (HahnSeries.support_mul_subset (x := u) (y := p))
  have hvPositive : ∀ e ∈ vH.support, 0 < e := by
    intro e he
    obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := HahnSeries.support_mul_subset he
    have he₁val : e₁ = -g := Set.mem_singleton_iff.mp (huSupport he₁)
    subst e₁
    have he₂closure : e₂ ∈ S := hpSupport he₂
    have he₂nonneg := small_nonneg_of_mem_closure hxPositive he₂closure
    exact lt_of_le_of_lt he₂nonneg (lt_add_of_pos_left e₂ hg)
  have huqp : (u * qH) * p = 1 := by
    simpa [p, x] using hgeom
  have hqvH : qH * vH = 1 := by
    calc
      qH * vH = (u * qH) * p := by dsimp [vH]; ring
      _ = 1 := huqp
  let v : FlagArray m n b := ⟨vH.coeff, hvPF⟩
  have hqv : q * v = 1 := by
    apply Hilbert16.Retest.CoefficientArray.toHahnSeries_injective
    rw [Hilbert16.Retest.CoefficientArray.toHahnSeries_mul,
      Hilbert16.Retest.CoefficientArray.toHahnSeries_one]
    change qH * vH = 1
    exact hqvH
  have hqUnit : IsUnit q := IsUnit.of_mul_eq_one v hqv
  have hinv : Ring.inverse q = v := by
    rcases hqUnit with ⟨u, hu⟩
    have hqv' : (u : FlagArray m n b) * v = 1 := by simpa [hu] using hqv
    let uInv : FlagArray m n b := ((u⁻¹ : (FlagArray m n b)ˣ) : FlagArray m n b)
    have hvEq : v = uInv := by
      calc
        v = 1 * v := by simp
        _ = (uInv * (u : FlagArray m n b)) * v := by simp [uInv]
        _ = uInv * ((u : FlagArray m n b) * v) := by ring
        _ = uInv := by rw [hqv']; simp [uInv]
    calc
      Ring.inverse q = Ring.inverse (u : FlagArray m n b) := by rw [← hu]
      _ = uInv := Ring.inverse_unit u
      _ = v := hvEq.symm
  have hposInv : ArrayPositive v := by
    simpa [v, ArrayPositive] using hvPositive
  have hsuppInv : Function.support v.coeff ⊆
      ({-g} : Set (Hilbert16.Retest.FlagExponent m)) +
        (AddSubmonoid.closure (smallCorrectionAlphabet g q) :
          Set (Hilbert16.Retest.FlagExponent m)) := by
    intro e he
    change vH.coeff e ≠ 0 at he
    obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := HahnSeries.support_mul_subset he
    have he₁val : e₁ = -g := Set.mem_singleton_iff.mp (huSupport he₁)
    subst e₁
    refine ⟨-g, Set.mem_singleton _, e₂, ?_, rfl⟩
    have he₂S : e₂ ∈ S := hpSupport he₂
    have hxAlpha : x.support ⊆ smallCorrectionAlphabet g q := by
      intro d hd
      have hd' : d ∈ (u * qH).support := by
        have hdUnion : d ∈ (1 : HahnSeries (Hilbert16.Retest.FlagExponent m)
            (ComplexOrdinaryGerm b)).support ∪ (-(u * qH)).support := hxSupportSubset hd
        rcases hdUnion with hOne | hNeg
        · have hd0 : d = 0 := Set.mem_singleton_iff.mp (honeSupport hOne)
          subst d
          exact (hd hxzero).elim
        · simpa using hNeg
      obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := HahnSeries.support_mul_subset hd'
      have ha₁val : a₁ = -g := Set.mem_singleton_iff.mp (huSupport ha₁)
      subst a₁
      have ha₂q : a₂ ∈ Function.support q.coeff := ha₂
      have hmem : -g + a₂ ∈ Function.support (smallClockCorrection g q).coeff := by
        change ((Hilbert16.Retest.CoefficientArray.monomial (-g) : FlagArray m n b) * q).coeff
            (-g + a₂) ≠ 0
        rw [Hilbert16.Retest.CoefficientArray.monomial,
          Hilbert16.Retest.CoefficientArray.coeff_single_mul]
        have hsub : -g + a₂ - (-g) = a₂ := by abel
        rw [hsub]
        simpa using ha₂q
      have hne : -g + a₂ ≠ 0 := by
        intro hz
        apply hd
        simpa [hz] using hxzero
      exact ⟨hmem, hne⟩
    exact AddSubmonoid.closure_mono hxAlpha he₂S
  exact ⟨hqUnit, by rwa [hinv], by rwa [hinv]⟩


private theorem small_primary_leading_unit (P : PrimaryCombination D) (i : Fin m)
    (hi : P.coefficient i ≠ 0) :
    IsUnit (smallPrimaryClockTermGerm P i) := by
  have hconst : IsUnit (ordinaryGermAt b (fun _ : Space n => ((P.coefficient i : ℝ) : ℂ))) := by
    rw [ordinaryGermAt, dif_pos analyticAt_const]
    let f : Space n → ℂ := fun _ => ((P.coefficient i : ℝ) : ℂ)
    have hf : AnalyticAt ℝ f b := analyticAt_const
    have hfb : f b ≠ 0 := Complex.ofReal_ne_zero.mpr hi
    let gfun : Space n → ℂ := fun t => (f t)⁻¹
    have hg : AnalyticAt ℝ gfun b := hf.inv hfb
    apply IsUnit.of_mul_eq_one (ComplexOrdinaryGerm.ofFun gfun hg)
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [hf.continuousAt.eventually_ne hfb] with t ht
    simp [gfun, f, ht]
  have hbg : IsUnit (ordinaryGermAt b (fun t => (Real.exp (D.background t i) : ℂ))) := by
    have hcoord : AnalyticAt ℝ (fun t => D.background t i) b :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).analyticAt _).comp
        (D.background_analytic b D.ordinary_contains)
    have hexp : AnalyticAt ℝ (fun t => Real.exp (D.background t i)) b :=
      hcoord.rexp'
    have hf : AnalyticAt ℝ (fun t => (Real.exp (D.background t i) : ℂ)) b :=
      (Complex.ofRealCLM.analyticAt _).comp hexp
    have hfb : (fun t => (Real.exp (D.background t i) : ℂ)) b ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
    rw [ordinaryGermAt, dif_pos hf]
    let f : Space n → ℂ := fun t => (Real.exp (D.background t i) : ℂ)
    let gfun : Space n → ℂ := fun t => (f t)⁻¹
    have hg : AnalyticAt ℝ gfun b := hf.inv hfb
    apply IsUnit.of_mul_eq_one (ComplexOrdinaryGerm.ofFun gfun hg)
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [hf.continuousAt.eventually_ne hfb] with t ht
    simp [gfun, f, ht]
  simpa [smallPrimaryClockTermGerm] using hconst.mul hbg

private theorem small_primaryClock_leading_coeff {r : ℕ}
    (primary : Fin r → PrimaryCombination D) (j : Fin r) :
    (formalClock D (ClockExpression.primary (primary := primary) j)).coeff
        (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (primary j))))) =
      smallPrimaryClockTermGerm (primary j) (smallPrimaryLead (primary j)) := by
  let P := primary j
  let i₀ := smallPrimaryLead P
  let g : Hilbert16.Retest.FlagExponent m := exponentOfCoordinates m (-(F.coefficient i₀))
  have hlead := smallPrimaryLead_spec P
  have hi₀free : i₀ ∉ Set.range F.freeNode := P.primary_logs i₀ (ne_of_gt hlead.1)
  have hdecomp := small_primaryClock_eq_sum primary j
  have hgneg : g < 0 := by
    obtain ⟨l, _, hpos, hzero⟩ := F.leading i₀ hi₀free
    have hFpos : 0 < exponentOfCoordinates m (F.coefficient i₀) :=
      small_exponentOfCoordinates_pos_of_first_positive (F.coefficient i₀) l hpos hzero
    dsimp [g]
    rw [small_exponentOfCoordinates_neg]
    exact neg_neg_of_pos hFpos
  have hterm (i : Fin m) :
      (smallPrimaryClockTerm P i).coeff g =
        if i = i₀ then smallPrimaryClockTermGerm P i₀ else 0 := by
    by_cases hie : i = i₀
    · subst i
      simp [smallPrimaryClockTerm, g]
    · by_cases hci : P.coefficient i = 0
      · have hc : ordinaryGermAt b (fun _ : Space n => ((P.coefficient i : ℝ) : ℂ)) = 0 := by
          have hf : (fun _ : Space n => ((P.coefficient i : ℝ) : ℂ)) = fun _ => (0 : ℂ) := by
            funext t
            simp [hci]
          rw [hf, small_ordinaryGermAt_zero]
        have hgi : smallPrimaryClockTermGerm P i = 0 := by
          simp [smallPrimaryClockTermGerm, hc]
        simp [smallPrimaryClockTerm, g, hie, hgi]
      · have hle : i₀ ≤ i := by
          by_contra hnot
          exact hci (hlead.2 i (lt_of_not_ge hnot))
        have hlt : i₀ < i := lt_of_le_of_ne hle (Ne.symm hie)
        have hgap : 0 < exponentOfCoordinates m (F.coefficient i₀ - F.coefficient i) :=
          small_primary_scale_gap_positive D i₀ i hlt hi₀free (P.primary_logs i hci)
        have hdiff : exponentOfCoordinates m (-(F.coefficient i)) - g =
            exponentOfCoordinates m (F.coefficient i₀ - F.coefficient i) := by
          dsimp [g]
          rw [← small_exponentOfCoordinates_sub]
          congr 1
          ext l
          simp
          ring
        have hneq : g ≠ exponentOfCoordinates m (-(F.coefficient i)) := by
          intro heq
          have hz : exponentOfCoordinates m (-(F.coefficient i)) - g = 0 := by rw [heq]; simp
          rw [hdiff] at hz
          exact (ne_of_gt hgap) hz
        simp [smallPrimaryClockTerm, g, hie, hneq]
  have hsumCoeff : (∑ i : Fin m, smallPrimaryClockTerm P i).coeff g =
      ∑ i : Fin m, (smallPrimaryClockTerm P i).coeff g :=
    small_coeff_finset_sum Finset.univ (smallPrimaryClockTerm P) g
  rw [hdecomp, Hilbert16.Retest.CoefficientArray.coeff_add, Pi.add_apply, hsumCoeff]
  have hord : (Hilbert16.Retest.CoefficientArray.single 0
      (ordinaryGermAt b (fun t => ((P.ordinary.value t : ℝ) : ℂ)))).coeff g = 0 := by
    rw [Hilbert16.Retest.CoefficientArray.coeff_single]
    simp [ne_of_lt hgneg]
  rw [hord, add_zero]
  rw [Finset.sum_eq_single i₀]
  · rw [hterm i₀]
    simp [P, i₀]
  · intro i _ hie
    rw [hterm i]
    simp [hie]
  · intro hnot
    exact (hnot (Finset.mem_univ i₀)).elim

private theorem small_primary_clock_unit {r : ℕ}
    (primary : Fin r → PrimaryCombination D) (j : Fin r) :
    IsUnit (formalClock D (ClockExpression.primary (primary := primary) j)) ∧
      ArrayPositive (Ring.inverse
        (formalClock D (ClockExpression.primary (primary := primary) j))) := by
  let i₀ := smallPrimaryLead (primary j)
  let g := exponentOfCoordinates m (-(F.coefficient i₀))
  let q : FlagArray m n b := formalClock D (ClockExpression.primary (primary := primary) j)
  have hlead := smallPrimaryLead_spec (primary j)
  have hi₀free : i₀ ∉ Set.range F.freeNode :=
    (primary j).primary_logs i₀ (ne_of_gt hlead.1)
  have hgpos : 0 < -g := by
    obtain ⟨l, _, hpos, hzero⟩ := F.leading i₀ hi₀free
    have hF := small_exponentOfCoordinates_pos_of_first_positive
      (F.coefficient i₀) l hpos hzero
    simpa [g, small_exponentOfCoordinates_neg] using hF
  have hfloor := small_primaryClock_support_lower primary j
  have hcoeff := small_primaryClock_leading_coeff primary j
  have ha := small_primary_leading_unit (primary j) i₀ (ne_of_gt hlead.1)
  have hunit := small_array_unit_of_leading_term q g _ hgpos hfloor hcoeff ha
  exact ⟨hunit.1, hunit.2.1⟩

private theorem small_primaryClock_hahn_lowest {r : ℕ}
    (primary : Fin r → PrimaryCombination D) (j : Fin r) :
    (formalClock D (ClockExpression.primary (primary := primary) j)).toHahnSeries.orderTop =
        exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (primary j)))) ∧
      IsUnit ((formalClock D (ClockExpression.primary (primary := primary) j)).toHahnSeries.leadingCoeff) := by
  let P := primary j
  let i₀ := smallPrimaryLead P
  let g : Hilbert16.Retest.FlagExponent m := exponentOfCoordinates m (-(F.coefficient i₀))
  let q : FlagArray m n b := formalClock D (ClockExpression.primary (primary := primary) j)
  have hlead := smallPrimaryLead_spec P
  have hcoeff := small_primaryClock_leading_coeff primary j
  have haUnit := small_primary_leading_unit P i₀ (ne_of_gt hlead.1)
  have hcoeffne : q.coeff g ≠ 0 := by
    rw [hcoeff]
    exact haUnit.ne_zero
  have hgmem : g ∈ q.toHahnSeries.support := by
    change q.coeff g ≠ 0
    exact hcoeffne
  have hqne : q.toHahnSeries ≠ 0 :=
    HahnSeries.support_nonempty_iff.mp ⟨g, hgmem⟩
  have horder : q.toHahnSeries.orderTop = g := by
    apply HahnSeries.orderTop_eq_of_le hgmem
    intro e he
    exact small_primaryClock_support_lower primary j e he
  have horder' : q.toHahnSeries.order = g := by
    apply WithTop.coe_inj.mp
    calc
      (q.toHahnSeries.order : WithTop (Hilbert16.Retest.FlagExponent m)) =
          q.toHahnSeries.orderTop := HahnSeries.order_eq_orderTop_of_ne_zero hqne
      _ = (g : WithTop (Hilbert16.Retest.FlagExponent m)) := horder
  have hcoeffH : q.toHahnSeries.coeff g = smallPrimaryClockTermGerm P i₀ := by
    change q.coeff g = _
    simpa [q, P, i₀, g] using hcoeff
  have hleadingCoeff : q.toHahnSeries.leadingCoeff = smallPrimaryClockTermGerm P i₀ := by
    rw [HahnSeries.leadingCoeff_eq, horder']
    exact hcoeffH
  constructor
  · exact horder
  · rw [hleadingCoeff]
    exact haUnit

private theorem small_primary_inverse_floor {r : ℕ}
    (primary : Fin r → PrimaryCombination D) (j : Fin r) :
    ∀ e ∈ Function.support
        (Ring.inverse (formalClock D (ClockExpression.primary (primary := primary) j))).coeff,
      exponentOfCoordinates m (F.coefficient (smallPrimaryLead (primary j))) ≤ e := by
  let q : FlagArray m n b := formalClock D (ClockExpression.primary (primary := primary) j)
  let qH := q.toHahnSeries
  let v : FlagArray m n b := Ring.inverse q
  let vH := v.toHahnSeries
  have hqUnit : IsUnit q := (small_primary_clock_unit primary j).1
  have hmul : qH * vH = 1 := by
    have hmulA : q * v = 1 := Ring.mul_inverse_cancel q hqUnit
    have hmulH := congrArg Hilbert16.Retest.CoefficientArray.toHahnSeries hmulA
    simpa [qH, vH] using hmulH
  have hvne : vH ≠ 0 := by
    intro hvzero
    rw [hvzero, mul_zero] at hmul
    exact one_ne_zero hmul.symm
  have hlow := small_primaryClock_hahn_lowest primary j
  have hqOrder : qH.orderTop =
      exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (primary j)))) := by
    simpa [q, qH] using hlow.1
  have hqLeadUnit : IsUnit qH.leadingCoeff := by
    simpa [q, qH] using hlow.2
  have hvLeadNe : vH.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mpr hvne
  have hprodLeadNe : qH.leadingCoeff * vH.leadingCoeff ≠ 0 := by
    intro hz
    have hzv : vH.leadingCoeff = 0 := by
      calc
        vH.leadingCoeff = 1 * vH.leadingCoeff := by simp
        _ = (Ring.inverse qH.leadingCoeff * qH.leadingCoeff) * vH.leadingCoeff := by
          rw [Ring.inverse_mul_cancel qH.leadingCoeff hqLeadUnit]
        _ = Ring.inverse qH.leadingCoeff *
            (qH.leadingCoeff * vH.leadingCoeff) := by ac_rfl
        _ = 0 := by rw [hz, mul_zero]
    exact hvLeadNe hzv
  have hsumOrder : qH.orderTop + vH.orderTop = 0 := by
    calc
      qH.orderTop + vH.orderTop = (qH * vH).orderTop :=
        (HahnSeries.orderTop_mul_of_ne_zero hprodLeadNe).symm
      _ = (1 : HahnSeries (Hilbert16.Retest.FlagExponent m)
          (ComplexOrdinaryGerm b)).orderTop := by rw [hmul]
      _ = 0 := by simp
  have hvOrderNeTop : vH.orderTop ≠ ⊤ := HahnSeries.orderTop_ne_top.mpr hvne
  let eInv := vH.orderTop.untop hvOrderNeTop
  have heInvOrder : (eInv : WithTop (Hilbert16.Retest.FlagExponent m)) = vH.orderTop :=
    WithTop.coe_untop _ _
  have heInvEq : eInv =
      -exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (primary j)))) := by
    have hsum :
        (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (primary j))) : Space m) :
          WithTop (Hilbert16.Retest.FlagExponent m)) +
          (eInv : WithTop (Hilbert16.Retest.FlagExponent m)) = 0 := by
      simpa [hqOrder, heInvOrder] using hsumOrder
    apply WithTop.coe_inj.mp at hsum
    exact (eq_neg_iff_add_eq_zero).2 (by simpa [add_comm] using hsum)
  have hshift : -exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (primary j)))) =
      exponentOfCoordinates m (F.coefficient (smallPrimaryLead (primary j))) := by
    rw [small_exponentOfCoordinates_neg]
    simp
  have heInvBase : eInv =
      exponentOfCoordinates m (F.coefficient (smallPrimaryLead (primary j))) :=
    heInvEq.trans (by rw [hshift])
  intro e he
  have hcoeffNe : vH.coeff e ≠ 0 := by
    exact he
  have htopLe : vH.orderTop ≤ (e : WithTop (Hilbert16.Retest.FlagExponent m)) :=
    HahnSeries.orderTop_le_of_coeff_ne_zero hcoeffNe
  have heInvLe : eInv ≤ e := by
    apply WithTop.coe_le_coe.mp
    simpa [heInvOrder] using htopLe
  simpa [heInvBase] using heInvLe

private theorem small_exponentOfCoordinates_zsmul (z : ℤ) (x : Space m) :
    exponentOfCoordinates m ((z : ℝ) • x) = z • exponentOfCoordinates m x := by
  cases z with
  | ofNat n =>
      simpa using small_exponentOfCoordinates_nsmul n x
  | negSucc n =>
      calc
        exponentOfCoordinates m (((Int.negSucc n : ℤ) : ℝ) • x)
            = exponentOfCoordinates m ((-(((n.succ : ℕ) : ℝ))) • x) := by
              congr 1
              apply congrArg (fun r : ℝ => r • x)
              simp [Int.cast_negSucc]
        _ = exponentOfCoordinates m (-((((n.succ : ℕ) : ℝ)) • x)) := by
              rw [neg_smul]
        _ = -exponentOfCoordinates m ((((n.succ : ℕ) : ℝ)) • x) :=
              small_exponentOfCoordinates_neg _
        _ = -((n.succ : ℕ) • exponentOfCoordinates m x) := by
              rw [small_exponentOfCoordinates_nsmul]
        _ = (Int.negSucc n) • exponentOfCoordinates m x :=
              (negSucc_zsmul (exponentOfCoordinates m x) n).symm

private theorem small_exponentCoordinates_add (x y : Space m) (j : Fin m) :
    exponentCoordinates m (exponentOfCoordinates m x + exponentOfCoordinates m y) j =
      x j + y j := by
  rw [← small_exponentOfCoordinates_add, exponentCoordinates_ofCoordinates]
  rfl

private theorem small_exponentCoordinates_zsmul (z : ℤ) (x : Space m) (j : Fin m) :
    exponentCoordinates m (z • exponentOfCoordinates m x) j = (z : ℝ) * x j := by
  rw [← small_exponentOfCoordinates_zsmul, exponentCoordinates_ofCoordinates, Pi.smul_apply,
    smul_eq_mul]

private theorem small_nsmul_pos {g : Hilbert16.Retest.FlagExponent m} (hg : 0 < g) (n : ℕ)
    (hn : 0 < n) : 0 < n • g := by
  induction n with
  | zero => exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
      cases n with
      | zero => simpa using hg
      | succ n =>
          rw [succ_nsmul]
          exact add_pos (ih (Nat.succ_pos _)) hg

private theorem small_zsmul_ne_zero {g : Hilbert16.Retest.FlagExponent m} (hg : 0 < g) {z : ℤ}
    (hz : z ≠ 0) : z • g ≠ 0 := by
  cases z with
  | ofNat n =>
      have hn : n ≠ 0 := by
        intro hn0
        apply hz
        simp [hn0]
      simpa [natCast_zsmul] using (small_nsmul_pos hg n (Nat.pos_of_ne_zero hn)).ne'
  | negSucc n =>
      rw [negSucc_zsmul]
      exact (neg_ne_zero.mpr (small_nsmul_pos hg (n + 1) (Nat.succ_pos n)).ne')

private theorem small_zsmul_injective {g : Hilbert16.Retest.FlagExponent m} (hg : 0 < g) :
    Function.Injective (fun z : ℤ => z • g) := by
  intro z1 z2 h
  change z1 • g = z2 • g at h
  have hzero : (z1 - z2) • g = 0 := by
    rw [sub_zsmul, h, add_neg_cancel]
  by_contra hne
  exact small_zsmul_ne_zero hg (sub_ne_zero.mpr hne) hzero

private theorem small_prefixLeftFinite_chargeSlices {α : Type*} :
    ∀ {m : ℕ} (i : Fin m) (I : Set α) (head : α → ℝ)
      (A : α → Set (Hilbert16.Retest.FlagExponent m)),
      (∀ t, t ∈ I → Hilbert16.Retest.PrefixLeftFinite (A t)) →
      (∀ t, t ∈ I → ∀ ν, ν ∈ A t →
        (∀ j, j < i → exponentCoordinates m ν j = 0) ∧
          exponentCoordinates m ν i = head t) →
      (∀ M, {x : ℝ | x ≤ M ∧ ∃ t, t ∈ I ∧ head t = x}.Finite) →
      (∀ x, {t : α | t ∈ I ∧ head t = x}.Finite) →
      Hilbert16.Retest.PrefixLeftFinite (⋃ t ∈ I, A t) := by
  intro m
  induction m with
  | zero =>
      intro i
      exact Fin.elim0 i
  | succ m ih =>
      intro i I head A hA hCoord hHeadFinite hFiberFinite
      cases i using Fin.cases with
      | zero =>
          constructor
          · intro M
            refine (hHeadFinite M).subset ?_
            rintro x ⟨⟨ν, hν, hx⟩, hxM⟩
            rcases Set.mem_iUnion₂.mp hν with ⟨t, ht, hνt⟩
            have hfirst : (ofLex ν).1 = head t := by
              have h := (hCoord t ht ν hνt).2
              simpa [exponentCoordinates] using h
            exact ⟨hxM, t, ht, hfirst.symm.trans hx⟩
          · intro x
            have htailEq :
                Hilbert16.Retest.tailSupport (⋃ t ∈ I, A t) x =
                  ⋃ t ∈ {t | t ∈ I ∧ head t = x},
                    Hilbert16.Retest.tailSupport (A t) x := by
              ext ν
              constructor
              · intro hν
                change toLex (x, ν) ∈ ⋃ t ∈ I, A t at hν
                rcases Set.mem_iUnion₂.mp hν with ⟨t, ht, hνt⟩
                have hfirst : head t = x := by
                  have h := (hCoord t ht (toLex (x, ν)) hνt).2
                  simpa [exponentCoordinates] using h.symm
                exact Set.mem_iUnion₂.mpr ⟨t, ⟨ht, hfirst⟩, hνt⟩
              · intro hν
                rcases Set.mem_iUnion₂.mp hν with ⟨t, ht, hνt⟩
                exact Set.mem_iUnion₂.mpr ⟨t, ht.1, hνt⟩
            rw [htailEq]
            exact Hilbert16.Retest.PrefixLeftFinite.biUnion (hFiberFinite x)
              (by intro t ht; exact (hA t ht.1).2 x)
      | succ i =>
          constructor
          · intro M
            refine (Set.finite_singleton (0 : ℝ)).subset ?_
            rintro x ⟨⟨ν, hν, hx⟩, hxM⟩
            rcases Set.mem_iUnion₂.mp hν with ⟨t, ht, hνt⟩
            have hzero := (hCoord t ht ν hνt).1 0 (by simp)
            have hfirst : (ofLex ν).1 = 0 := by
              simpa [exponentCoordinates] using hzero
            exact Set.mem_singleton_iff.mpr (hx.symm.trans hfirst)
          · intro x
            by_cases hx : x = 0
            · subst x
              let B : α → Set (Hilbert16.Retest.FlagExponent m) := fun t =>
                Hilbert16.Retest.tailSupport (A t) 0
              have hB : ∀ t, t ∈ I → Hilbert16.Retest.PrefixLeftFinite (B t) := by
                intro t ht
                exact (hA t ht).2 0
              have hCoordB : ∀ t, t ∈ I → ∀ ν, ν ∈ B t →
                  (∀ j, j < i → exponentCoordinates m ν j = 0) ∧
                    exponentCoordinates m ν i = head t := by
                intro t ht ν hν
                change toLex (0, ν) ∈ A t at hν
                have hfull := hCoord t ht (toLex (0, ν)) hν
                constructor
                · intro j hj
                  have hj' : j.succ < i.succ := Fin.succ_lt_succ_iff.mpr hj
                  have hzero := hfull.1 j.succ hj'
                  simpa [exponentCoordinates] using hzero
                · have hhead := hfull.2
                  simpa [exponentCoordinates] using hhead
              have htailEq :
                  Hilbert16.Retest.tailSupport (⋃ t ∈ I, A t) 0 = ⋃ t ∈ I, B t := by
                ext ν
                constructor
                · intro hν
                  change toLex (0, ν) ∈ ⋃ t ∈ I, A t at hν
                  rcases Set.mem_iUnion₂.mp hν with ⟨t, ht, hmem⟩
                  exact Set.mem_iUnion₂.mpr ⟨t, ht, hmem⟩
                · intro hν
                  change ν ∈ ⋃ t ∈ I, Hilbert16.Retest.tailSupport (A t) 0 at hν
                  rcases Set.mem_iUnion₂.mp hν with ⟨t, ht, hνt⟩
                  change toLex (0, ν) ∈ A t at hνt
                  exact Set.mem_iUnion₂.mpr ⟨t, ht, hνt⟩
              rw [htailEq]
              exact ih i I head B hB hCoordB hHeadFinite hFiberFinite
            · have hemp :
                  Hilbert16.Retest.tailSupport (⋃ t ∈ I, A t) x = ∅ := by
                apply Set.eq_empty_iff_forall_notMem.mpr
                intro ν hν
                change toLex (x, ν) ∈ ⋃ t ∈ I, A t at hν
                rcases Set.mem_iUnion₂.mp hν with ⟨t, ht, hνt⟩
                have hzero := (hCoord t ht (toLex (x, ν)) hνt).1 0 (by simp)
                have hfirst : x = 0 := by
                  simpa [exponentCoordinates] using hzero
                exact hx hfirst
              rw [hemp]
              exact Hilbert16.Retest.PrefixLeftFinite.of_finite Set.finite_empty

private theorem small_finite_pairSum_fiber {I J : Type*}
    {A B : Set (Hilbert16.Retest.FlagExponent m)}
    (hA : A.IsPWO) (hB : B.IsPWO)
    (f : I → Hilbert16.Retest.FlagExponent m)
    (g : J → Hilbert16.Retest.FlagExponent m)
    (hf : ∀ i, f i ∈ A) (hg : ∀ j, g j ∈ B)
    (hfi : ∀ x, {i | f i = x}.Finite) (hgj : ∀ x, {j | g j = x}.Finite)
    (z : Hilbert16.Retest.FlagExponent m) :
    {p : I × J | f p.1 + g p.2 = z}.Finite := by
  let P := Set.antidiagonal A B z
  have hP : P.Finite := Set.AddAntidiagonal.finite_of_isPWO hA hB z
  have hfiber (ab : Hilbert16.Retest.FlagExponent m × Hilbert16.Retest.FlagExponent m) :
      {p : I × J | f p.1 = ab.1 ∧ g p.2 = ab.2}.Finite := by
    have hprod : ({i | f i = ab.1} ×ˢ {j | g j = ab.2}).Finite :=
      (hfi ab.1).prod (hgj ab.2)
    refine hprod.subset ?_
    intro p hp
    exact ⟨hp.1, hp.2⟩
  have hUnion :
      (⋃ ab ∈ P, {p : I × J | f p.1 = ab.1 ∧ g p.2 = ab.2}).Finite :=
    hP.biUnion (fun ab _ => hfiber ab)
  refine hUnion.subset ?_
  intro p hp
  have hab : (f p.1, g p.2) ∈ P := by
    refine ⟨hf p.1, hg p.2, ?_⟩
    exact hp
  exact Set.mem_iUnion₂.mpr ⟨(f p.1, g p.2), hab, ⟨rfl, rfl⟩⟩

private theorem small_finite_tripleSum_fiber {I J L : Type*}
    {A B C : Set (Hilbert16.Retest.FlagExponent m)}
    (hA : Hilbert16.Retest.PrefixLeftFinite A)
    (hB : Hilbert16.Retest.PrefixLeftFinite B)
    (hC : Hilbert16.Retest.PrefixLeftFinite C)
    (f : I → Hilbert16.Retest.FlagExponent m)
    (g : J → Hilbert16.Retest.FlagExponent m)
    (h : L → Hilbert16.Retest.FlagExponent m)
    (hf : ∀ i, f i ∈ A) (hg : ∀ j, g j ∈ B) (hh : ∀ l, h l ∈ C)
    (hfi : ∀ x, {i | f i = x}.Finite) (hgj : ∀ x, {j | g j = x}.Finite)
    (hhl : ∀ x, {l | h l = x}.Finite) (z : Hilbert16.Retest.FlagExponent m) :
    {p : (I × J) × L | f p.1.1 + g p.1.2 + h p.2 = z}.Finite := by
  let fg : I × J → Hilbert16.Retest.FlagExponent m := fun p => f p.1 + g p.2
  have hfg : ∀ p, fg p ∈ A + B := by
    intro p
    exact ⟨f p.1, hf p.1, g p.2, hg p.2, rfl⟩
  have hfgfiber : ∀ x, {p : I × J | fg p = x}.Finite := by
    intro x
    exact small_finite_pairSum_fiber hA.isPWO hB.isPWO f g hf hg hfi hgj x
  exact small_finite_pairSum_fiber (hA.add hB).isPWO hC.isPWO fg h
    hfg hh hfgfiber hhl z

private theorem small_finite_quadSum_fiber {I J L M : Type*}
    {A B C E : Set (Hilbert16.Retest.FlagExponent m)}
    (hA : Hilbert16.Retest.PrefixLeftFinite A)
    (hB : Hilbert16.Retest.PrefixLeftFinite B)
    (hC : Hilbert16.Retest.PrefixLeftFinite C)
    (hE : Hilbert16.Retest.PrefixLeftFinite E)
    (f : I → Hilbert16.Retest.FlagExponent m)
    (g : J → Hilbert16.Retest.FlagExponent m)
    (h : L → Hilbert16.Retest.FlagExponent m)
    (k : M → Hilbert16.Retest.FlagExponent m)
    (hf : ∀ i, f i ∈ A) (hg : ∀ j, g j ∈ B)
    (hh : ∀ l, h l ∈ C) (hk : ∀ u, k u ∈ E)
    (hfi : ∀ x, {i | f i = x}.Finite) (hgj : ∀ x, {j | g j = x}.Finite)
    (hhl : ∀ x, {l | h l = x}.Finite) (hkm : ∀ x, {u | k u = x}.Finite)
    (z : Hilbert16.Retest.FlagExponent m) :
    {p : ((I × J) × L) × M |
      f p.1.1.1 + g p.1.1.2 + h p.1.2 + k p.2 = z}.Finite := by
  let fgh : (I × J) × L → Hilbert16.Retest.FlagExponent m :=
    fun p => f p.1.1 + g p.1.2 + h p.2
  have hfgh : ∀ p, fgh p ∈ (A + B) + C := by
    intro p
    exact ⟨f p.1.1 + g p.1.2, ⟨f p.1.1, hf _, g p.1.2, hg _, rfl⟩,
      h p.2, hh _, rfl⟩
  have hfghFiber : ∀ x, {p : (I × J) × L | fgh p = x}.Finite := by
    intro x
    exact small_finite_tripleSum_fiber hA hB hC f g h hf hg hh hfi hgj hhl x
  exact small_finite_pairSum_fiber ((hA.add hB).add hC).isPWO hE.isPWO
    fgh k hfgh hk hfghFiber hkm z

private theorem small_nsmul_fiber {g : Hilbert16.Retest.FlagExponent m} (hg : 0 < g)
    (x : Hilbert16.Retest.FlagExponent m) : {q : ℕ | q • g = x}.Finite := by
  have hmono : StrictMono (fun q : ℕ => q • g) := nsmul_left_strictMono hg
  have hf := (Set.finite_singleton x).preimage hmono.injective.injOn
  have hset : (fun q : ℕ => q • g) ⁻¹' ({x} : Set _) = {q : ℕ | q • g = x} := by
    ext q
    simp
  rw [← hset]
  exact hf

private theorem small_flagConstant_zero :
    flagConstant m (b := b) (fun _ : Space n => (0 : ℂ)) = 0 := by
  rw [flagConstant, small_ordinaryGermAt_zero]
  exact RingHom.map_zero _

private theorem small_flagConstant_support (g : Space n → ℂ) :
    Function.support (flagConstant m (b := b) g).coeff ⊆
      {(0 : Hilbert16.Retest.FlagExponent m)} := by
  simpa [flagConstant] using
    (Hilbert16.Retest.CoefficientArray.support_constantHom_subset
      (ordinaryGermAt b g))

private theorem small_formalDetuning_zero {model : PrimitiveCertificate K}
    (A : PrimitiveFlagMap model D) :
    formalDetuning A 0 = formalClock D (A.clockExpression 1) := by
  have hfun : (fun _ : Space n => ((0 : ℝ) : ℂ)) = fun _ => (0 : ℂ) := by
    funext
    rfl
  rw [formalDetuning, hfun, small_flagConstant_zero, zero_mul, sub_zero]

private theorem small_constMul_support (g : Space n → ℂ) (y : FlagArray m n b) :
    Function.support (flagConstant m g * y).coeff ⊆ Function.support y.coeff := by
  intro e he
  obtain ⟨e₁, he₁, e₂, he₂, hsum⟩ :=
    Hilbert16.Retest.CoefficientArray.support_mul_subset (flagConstant m (b := b) g) y he
  have he₁' : e₁ = 0 :=
    Set.mem_singleton_iff.mp (small_flagConstant_support g he₁)
  have hsum' : e₁ + e₂ = e := hsum
  rw [← hsum', he₁', zero_add]
  exact he₂

private theorem small_card_le_of_spread {r : ℕ} (s : Finset (Fin (r + 1))) {t : ℝ}
    (h : ∀ j ∈ s, ∀ j' ∈ s, (j : ℝ) - (j' : ℝ) ≤ t) : s.card ≤ ⌊t⌋₊ + 1 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  set a : Fin (r + 1) := s.min' hne
  have hsub : s.map Fin.valEmbedding ⊆ Finset.Icc (a : ℕ) ((a : ℕ) + ⌊t⌋₊) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx
    have h1 : (a : ℕ) ≤ j := s.min'_le j hj
    have h2 : ((j : ℕ) : ℝ) - ((a : ℕ) : ℝ) ≤ t := h j hj a (s.min'_mem hne)
    have h3 : (j : ℕ) - (a : ℕ) ≤ ⌊t⌋₊ := by
      apply Nat.le_floor
      rw [Nat.cast_sub h1]
      exact h2
    have h4raw : (j : ℕ) ≤ ⌊t⌋₊ + (a : ℕ) := (Nat.sub_le_iff_le_add).mp h3
    have h4 : (j : ℕ) ≤ (a : ℕ) + ⌊t⌋₊ :=
      le_of_le_of_eq h4raw (Nat.add_comm (⌊t⌋₊) (a : ℕ))
    refine Finset.mem_Icc.mpr ⟨h1, ?_⟩
    simpa [Fin.valEmbedding_apply] using h4
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map, Nat.card_Icc, Nat.add_assoc, Nat.add_sub_cancel_left] at hcard
  exact hcard

private theorem small_cluster_card_le {r : ℕ} (cost : MixedCostList r) (ν : ℝ)
    (hpair : ∀ j j' : Fin (r + 1),
      S.fastLower * |(j : ℝ) - (j' : ℝ)| ≤
        mixedMainCost cost 0 j + mixedMainCost cost 0 j') :
    (mixedCollisionCluster cost 0 ν).card ≤ ⌊2 * ν / S.fastLower⌋₊ + 1 := by
  apply small_card_le_of_spread
  intro j hj j' hj'
  have hjν : mixedMainCost cost 0 j = ν := by simpa [mixedCollisionCluster] using hj
  have hj'ν : mixedMainCost cost 0 j' = ν := by simpa [mixedCollisionCluster] using hj'
  have hfl : 0 < S.fastLower := S.fastLower_positive
  have hpairj := hpair j j'
  rw [hjν, hj'ν] at hpairj
  rw [le_div_iff₀ hfl]
  nlinarith [hpairj, le_abs_self ((j : ℝ) - (j' : ℝ))]

private theorem small_separatedCoefficient_vanish {r : ℕ} (cost : MixedCostList r)
    (ν : ℝ) (B : ℚ) (l : ℕ) (e : ℤ)
    (hl : (mixedSlopeGroup cost 0 ν B).card ≤ l) :
    mixedSeparatedCoefficient cost 0 ν B l e = 0 := by
  have hrange : (mixedSlopeGroup cost 0 ν B).card - l = 0 := Nat.sub_eq_zero_of_le hl
  simp [mixedSeparatedCoefficient, hrange, Finset.range_zero]

private theorem small_separatedCoefficient_bounds {r : ℕ} (cost : MixedCostList r)
    (ν : ℝ) (B : ℚ) (l : ℕ) (e : ℤ)
    (hne : mixedSeparatedCoefficient cost 0 ν B l e ≠ 0) :
    l < (mixedSlopeGroup cost 0 ν B).card ∧
      -((mixedCollisionCluster cost 0 ν).card : ℤ) + 1 ≤ e := by
  classical
  let slope := mixedSlopeGroup cost 0 ν B
  let cluster := mixedCollisionCluster cost 0 ν
  have hsubset : slope ⊆ cluster := by
    simpa [slope, cluster, mixedSlopeGroup] using
      (Finset.filter_subset (fun j => (cost j).2 = B) cluster)
  have hl : l < slope.card := by
    by_contra hge
    exact hne (small_separatedCoefficient_vanish cost ν B l e (Nat.le_of_not_lt hge))
  have hex : ∃ k ∈ Finset.range (slope.card - l),
      0 ≤ e + ((cluster \ slope).card : ℤ) + (k : ℤ) := by
    by_contra hall
    apply hne
    simp only [mixedSeparatedCoefficient]
    apply Finset.sum_eq_zero
    intro k hk
    have hnot : ¬ (0 ≤ e + ((cluster \ slope).card : ℤ) + (k : ℤ)) := by
      intro hle
      exact hall ⟨k, hk, hle⟩
    rw [ite_eq_right hnot]
  obtain ⟨k, hk, hke⟩ := hex
  have hlLe : l ≤ slope.card := Nat.le_of_lt hl
  have hkSl : k < slope.card := lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.sub_le _ l)
  have hkpred : k ≤ slope.card - 1 := Nat.le_sub_one_of_lt hkSl
  have hsumCard : (cluster \ slope).card + slope.card = cluster.card :=
    Finset.card_sdiff_add_card_eq_card hsubset
  have hzero : 0 < slope.card := Nat.lt_of_le_of_lt (Nat.zero_le k) hkSl
  have hpos : 1 ≤ slope.card := Nat.succ_le_of_lt hzero
  have hknat : (cluster \ slope).card + k ≤ cluster.card - 1 := by
    calc
      (cluster \ slope).card + k
          ≤ (cluster \ slope).card + (slope.card - 1) := Nat.add_le_add_left hkpred _
      _ = (cluster \ slope).card + slope.card - 1 := (Nat.add_sub_assoc hpos _).symm
      _ = cluster.card - 1 := by rw [hsumCard]
  have hZ : ((cluster \ slope).card : ℤ) + (k : ℤ) ≤ (cluster.card : ℤ) - 1 := by
    have hcast : ((cluster \ slope).card + k : ℤ) ≤ ((cluster.card - 1 : ℕ) : ℤ) := by
      exact_mod_cast hknat
    have hcard : ((cluster.card - 1 : ℕ) : ℤ) = (cluster.card : ℤ) - 1 := by
      have hone : 1 ≤ cluster.card := le_trans hpos (Finset.card_le_card hsubset)
      exact Nat.cast_sub hone
    simpa [Nat.cast_add, hcard] using hcast
  have hek : -(((cluster \ slope).card : ℤ) + (k : ℤ)) ≤ e := by linarith
  have hneg : -((cluster.card : ℤ) - 1) ≤ -(((cluster \ slope).card : ℤ) + (k : ℤ)) :=
    neg_le_neg hZ
  refine ⟨hl, ?_⟩
  linarith

private theorem small_live_bounds (J : MixedSmallCostControl S) (T : OrderedMixedTree S)
    (ν : ℝ) (B : ℚ) (l : ℕ) (e : ℤ)
    (hne : mixedSeparatedCoefficient T.cost 0 ν B l e ≠ 0) :
    l ≤ ⌊2 * ν / S.fastLower⌋₊ ∧
      -((⌊2 * ν / S.fastLower⌋₊ + 1 : ℕ) : ℤ) ≤ e ∧
      (mixedSlopeGroup T.cost 0 ν B).Nonempty := by
  have hcard := small_cluster_card_le T.cost ν (J.main_pair T)
  have hb := small_separatedCoefficient_bounds T.cost ν B l e hne
  have hfilter : (mixedSlopeGroup T.cost 0 ν B).card ≤
      (mixedCollisionCluster T.cost 0 ν).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hl : l < (mixedCollisionCluster T.cost 0 ν).card := lt_of_lt_of_le hb.1 hfilter
  have hlFloor : l < ⌊2 * ν / S.fastLower⌋₊ + 1 := lt_of_lt_of_le hl hcard
  refine ⟨Nat.le_of_lt_succ hlFloor, ?_, ?_⟩
  · have hcardZ : ((mixedCollisionCluster T.cost 0 ν).card : ℤ) ≤
        ((⌊2 * ν / S.fastLower⌋₊ + 1 : ℕ) : ℤ) := by exact_mod_cast hcard
    linarith [hb.2]
  · have hpos : 0 < (mixedSlopeGroup T.cost 0 ν B).card :=
      Nat.lt_of_le_of_lt (Nat.zero_le l) hb.1
    exact Finset.card_pos.mp hpos

private theorem small_int_toNat_sub (z : ℤ) :
    (Int.toNat z : ℤ) - (Int.toNat (-z) : ℤ) = z := by
  cases z with
  | ofNat n =>
      cases n with
      | zero => rfl
      | succ n => rfl
  | negSucc n =>
      rw [Int.negSucc_eq]
      simp

private theorem small_pred_cast (n : ℕ) :
    ((n - 1 : ℕ) : ℤ) ≤ (n : ℤ) ∧ (n : ℤ) ≤ ((n - 1 : ℕ) : ℤ) + 1 := by
  cases n with
  | zero => simp
  | succ n =>
      simp only [Nat.succ_sub_one, Nat.cast_succ]
      constructor
      · exact Int.le_add_one (le_refl _)
      · exact le_rfl

private def smallClockNet (p q : ℕ) : ℤ := (p : ℤ) - (q : ℤ)

private def smallNetL (μ : MixedMonomial) : ℤ :=
  smallClockNet (μ.clockPower 0) (μ.inversePower 0)

private def smallNetW (μ : MixedMonomial) : ℤ :=
  smallClockNet (μ.clockPower 1) (μ.inversePower 1) +
    smallClockNet μ.detuningPower μ.inverseDetuningPower

private theorem small_clockNet_increase (p q : ℕ) :
    smallClockNet p (q + 1) = smallClockNet p q - 1 := by
  simp only [smallClockNet, Nat.cast_add, Nat.cast_one]
  ring

private theorem small_clockNet_decrease (p q : ℕ) :
    smallClockNet (p - 1) q ≤ smallClockNet p q ∧
      smallClockNet p q ≤ smallClockNet (p - 1) q + 1 := by
  have hp := small_pred_cast p
  constructor <;> simp [smallClockNet] <;> linarith [hp]

private theorem small_monomialShift_net (μ : MixedMonomial) (k : ℕ) :
    smallNetL (mixedMonomialShift μ k) ≤ smallNetL μ ∧
      smallNetL μ ≤ smallNetL (mixedMonomialShift μ k) + 1 ∧
      smallNetW (mixedMonomialShift μ k) ≤ smallNetW μ ∧
        smallNetW μ ≤ smallNetW (mixedMonomialShift μ k) + 1 ∧
      (mixedMonomialShift μ k).rate = μ.rate ∧
      (mixedMonomialShift μ k).slope = μ.slope := by
  have hsame : smallNetL μ ≤ smallNetL μ ∧ smallNetL μ ≤ smallNetL μ + 1 ∧
      smallNetW μ ≤ smallNetW μ ∧ smallNetW μ ≤ smallNetW μ + 1 ∧
      μ.rate = μ.rate ∧ μ.slope = μ.slope := by
    refine ⟨le_rfl, le_add_of_nonneg_right zero_le_one, le_rfl,
      le_add_of_nonneg_right zero_le_one, by trivial, by trivial⟩
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  · simpa [mixedMonomialShift] using hsame
  · simpa [mixedMonomialShift] using hsame
  · have h0 := small_clockNet_decrease (μ.clockPower 0) (μ.inversePower 0)
    have hupd : (Function.update μ.clockPower 0 (μ.clockPower 0 - 1)) 0 = μ.clockPower 0 - 1 :=
      Function.update_self _ _ _
    have hother : (Function.update μ.clockPower 0 (μ.clockPower 0 - 1)) 1 = μ.clockPower 1 :=
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0) _ _
    simp only [mixedMonomialShift, smallNetL, smallNetW, hupd, hother]
    refine ⟨h0.1, h0.2, le_rfl, le_add_of_nonneg_right zero_le_one, by trivial, by trivial⟩
  · have hinc := small_clockNet_increase (μ.clockPower 0) (μ.inversePower 0)
    have hupd : (Function.update μ.inversePower 0 (μ.inversePower 0 + 1)) 0 =
        μ.inversePower 0 + 1 := Function.update_self _ _ _
    have hother : (Function.update μ.inversePower 0 (μ.inversePower 0 + 1)) 1 =
        μ.inversePower 1 := Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0) _ _
    simp only [mixedMonomialShift, smallNetL, smallNetW, hupd, hother, hinc]
    refine ⟨by linarith, by linarith, le_rfl, le_add_of_nonneg_right zero_le_one, by trivial, by trivial⟩
  · have h0 := small_clockNet_decrease μ.detuningPower μ.inverseDetuningPower
    simp only [mixedMonomialShift, smallNetL, smallNetW]
    refine ⟨le_rfl, le_add_of_nonneg_right zero_le_one, ?_, ?_, by trivial, by trivial⟩
    · linarith [h0.1]
    · linarith [h0.2]
  · have hinc := small_clockNet_increase μ.detuningPower μ.inverseDetuningPower
    simp only [mixedMonomialShift, smallNetL, smallNetW, hinc]
    refine ⟨le_rfl, le_add_of_nonneg_right zero_le_one, by linarith, by linarith, by trivial, by trivial⟩
  · simpa [mixedMonomialShift] using hsame
  · have h0 := small_clockNet_decrease (μ.clockPower 1) (μ.inversePower 1)
    have hupd : (Function.update μ.clockPower 1 (μ.clockPower 1 - 1)) 1 = μ.clockPower 1 - 1 :=
      Function.update_self _ _ _
    have hother : (Function.update μ.clockPower 1 (μ.clockPower 1 - 1)) 0 = μ.clockPower 0 :=
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1) _ _
    simp only [mixedMonomialShift, smallNetL, smallNetW, hupd, hother]
    refine ⟨le_rfl, le_add_of_nonneg_right zero_le_one, ?_, ?_, by trivial, by trivial⟩
    · linarith [h0.1]
    · linarith [h0.2]
  · have hinc := small_clockNet_increase (μ.clockPower 1) (μ.inversePower 1)
    have hupd : (Function.update μ.inversePower 1 (μ.inversePower 1 + 1)) 1 =
        μ.inversePower 1 + 1 := Function.update_self _ _ _
    have hother : (Function.update μ.inversePower 1 (μ.inversePower 1 + 1)) 0 =
        μ.inversePower 0 := Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1) _ _
    simp only [mixedMonomialShift, smallNetL, smallNetW, hupd, hother, hinc]
    refine ⟨le_rfl, le_add_of_nonneg_right zero_le_one, by linarith, by linarith, by trivial, by trivial⟩
  · have h0 := small_clockNet_decrease μ.detuningPower μ.inverseDetuningPower
    simp only [mixedMonomialShift, smallNetL, smallNetW]
    refine ⟨le_rfl, le_add_of_nonneg_right zero_le_one, ?_, ?_, by trivial, by trivial⟩
    · linarith [h0.1]
    · linarith [h0.2]
  · have hinc := small_clockNet_increase μ.detuningPower μ.inverseDetuningPower
    simp only [mixedMonomialShift, smallNetL, smallNetW, hinc]
    refine ⟨le_rfl, le_add_of_nonneg_right zero_le_one, by linarith, by linarith, by trivial, by trivial⟩
  · simpa [mixedMonomialShift] using hsame

private def smallShiftAll (μ : MixedMonomial) : ℕ → ℕ → MixedMonomial
  | 0, _ => μ
  | w + 1, p => mixedMonomialShift (smallShiftAll μ w (p / 11)) (p % 11)

private theorem smallShiftAll_net (μ : MixedMonomial) :
    ∀ w p, smallNetL (smallShiftAll μ w p) ≤ smallNetL μ ∧
      smallNetL μ ≤ smallNetL (smallShiftAll μ w p) + w ∧
      smallNetW (smallShiftAll μ w p) ≤ smallNetW μ ∧
        smallNetW μ ≤ smallNetW (smallShiftAll μ w p) + w ∧
      (smallShiftAll μ w p).rate = μ.rate ∧
      (smallShiftAll μ w p).slope = μ.slope := by
  intro w
  induction w with
  | zero =>
      intro p
      simp [smallShiftAll]
  | succ w ih =>
      intro p
      obtain ⟨hLle, hLge, hWle, hWge, hrate, hslope⟩ := ih (p / 11)
      obtain ⟨sLle, sLge, sWle, sWge, srate, sslope⟩ :=
        small_monomialShift_net (smallShiftAll μ w (p / 11)) (p % 11)
      dsimp [smallShiftAll]
      refine ⟨le_trans sLle hLle, ?_, le_trans sWle hWle, ?_, srate.trans hrate, sslope.trans hslope⟩
      · have hw : ((w + 1 : ℕ) : ℤ) = (w : ℤ) + 1 := Nat.cast_succ w
        linarith
      · have hw : ((w + 1 : ℕ) : ℤ) = (w : ℤ) + 1 := Nat.cast_succ w
        linarith

private theorem small_some_base_net (ν : mixedTreeChargeSet S (0 : ℝ)) (B : ℚ) (l : ℕ) (e : ℤ) :
    let μ := mixedSeparatedMonomial (S := S) (0 : ℝ) (some (ν, B, l, e))
    smallNetL μ = (l : ℤ) - e ∧ smallNetW μ = e ∧ μ.slope = 0 ∧
      μ.rate 0 = (ν : ℝ) ∧ μ.rate 1 = (B : ℝ) := by
  intro μ
  have hL : smallNetL μ = (l : ℤ) - e := by
    dsimp [μ, mixedSeparatedMonomial, smallNetL, smallClockNet]
    have hsub : e - (l : ℤ) = -((l : ℤ) - e) := by ring
    rw [hsub]
    exact small_int_toNat_sub ((l : ℤ) - e)
  have hW : smallNetW μ = e := by
    dsimp [μ, mixedSeparatedMonomial, smallNetW, smallClockNet]
    rw [small_int_toNat_sub e]
    simp
  have hs : μ.slope = 0 := by
    dsimp [μ, mixedSeparatedMonomial]
  have hr0 : μ.rate 0 = (ν : ℝ) := by
    dsimp [μ, mixedSeparatedMonomial]
    simp [mul_zero, sub_zero]
  have hr1 : μ.rate 1 = (B : ℝ) := by
    dsimp [μ, mixedSeparatedMonomial]
  exact ⟨hL, hW, hs, hr0, hr1⟩

private theorem small_none_base_net :
    let μ := mixedSeparatedMonomial (S := S) (0 : ℝ) none
    smallNetL μ = 0 ∧ smallNetW μ = 0 ∧ μ.slope = 0 ∧ μ.rate 0 = 0 := by
  intro μ
  simp [μ, mixedSeparatedMonomial, smallNetL, smallNetW, smallClockNet]

private theorem small_numbering_injective :
    Function.Injective (mixedSeparatedNumbering S (0 : ℝ)) :=
  (Countable.exists_injective_nat (MixedSeparatedIndex S (0 : ℝ))).choose_spec

private theorem small_jet_monomial {eN hN qN : ℕ}
    (layout : Space a ≃L[ℝ] MixedArguments eN hN qN) (word : List (Fin a))
    (R : MixedTerminalRecipe a) (sign : Bool) (p : ℕ) :
    (mixedRecipeJet layout word R).monomial sign p =
      smallShiftAll (R.monomial sign (p / 11 ^ word.length)) word.length p := by
  induction word generalizing p with
  | nil => simp [mixedRecipeJet, smallShiftAll]
  | cons j rest ih =>
      have hdiv : (p / 11) / 11 ^ rest.length = p / 11 ^ (rest.length + 1) := by
        rw [Nat.pow_succ']
        exact Nat.div_div_eq_div_mul p 11 (11 ^ rest.length)
      simp only [mixedRecipeJet, mixedRecipeDerivative]
      rw [ih, hdiv]
      rfl

private theorem small_jet_coeff_zero {eN hN qN : ℕ}
    (layout : Space a ≃L[ℝ] MixedArguments eN hN qN) (word : List (Fin a))
    (R : MixedTerminalRecipe a) (sign : Bool) (p : ℕ)
    (h : ∀ xb oL oW, R.coefficient sign (p / 11 ^ word.length) xb oL oW = 0) :
    ∀ xb oL oW, (mixedRecipeJet layout word R).coefficient sign p xb oL oW = 0 := by
  induction word generalizing p with
  | nil =>
      intro xb oL oW
      simpa [mixedRecipeJet] using h xb oL oW
  | cons j rest ih =>
      intro xb oL oW
      have hdiv : (p / 11) / 11 ^ rest.length = p / 11 ^ (rest.length + 1) := by
        rw [Nat.pow_succ']
        exact Nat.div_div_eq_div_mul p 11 (11 ^ rest.length)
      have hrest : ∀ xb oL oW,
          R.coefficient sign ((p / 11) / 11 ^ rest.length) xb oL oW = 0 := by
        intro xb oL oW
        simpa [hdiv] using h xb oL oW
      have hinner := ih (p / 11) hrest
      rw [mixedRecipeJet]
      simp only [mixedRecipeDerivative]
      by_cases hp : p % 11 = 0
      · simp only [hp, ite_true]
        have hfun : (fun y =>
            (mixedRecipeJet layout rest R).coefficient sign (p / 11) y oL oW) =
            fun _ => (0 : ℂ) := by
          funext y
          exact hinner y oL oW
        have hLfun : (fun s : ℝ =>
            (mixedRecipeJet layout rest R).coefficient sign (p / 11) xb s oW) =
            fun _ => (0 : ℂ) := by
          funext s
          exact hinner xb s oW
        have hWfun : (fun s : ℝ =>
            (mixedRecipeJet layout rest R).coefficient sign (p / 11) xb oL s) =
            fun _ => (0 : ℂ) := by
          funext s
          exact hinner xb oL s
        rw [hfun, hLfun, hWfun]
        simp
      · simp only [hp, ite_false]
        rw [hinner xb oL oW]
        simp

private theorem small_term_of_zero_coeff (ρ : MixedTerminalRecipe a)
    (A : PrimitiveFlagMap (.mixed S C) D) (sign : Bool) (p : ℕ)
    (h : ∀ xb oL oW, ρ.coefficient sign p xb oL oW = 0) :
    mixedTerm ρ A sign p = 0 := by
  have hfun : mixedTermFunction ρ A sign p = fun _ => (0 : ℂ) := by
    funext t
    simp [mixedTermFunction, h]
  rw [mixedTerm, hfun, small_flagConstant_zero, zero_mul]

private def smallIndexLive (idx : MixedSeparatedIndex S (0 : ℝ)) : Prop :=
  match idx with
  | none => True
  | some ⟨ν, B, l, e⟩ =>
      ∃ T : OrderedMixedTree S, (ν : ℝ) ∈ mixedMainCharges T.cost 0 ∧
        mixedSeparatedCoefficient T.cost 0 (ν : ℝ) B l e ≠ 0

private theorem small_treeSum_zero_of_not_live (ν : mixedTreeChargeSet S (0 : ℝ))
    (B : ℚ) (l : ℕ) (e : ℤ)
    (h : ¬ ∃ T : OrderedMixedTree S, (ν : ℝ) ∈ mixedMainCharges T.cost 0 ∧
      mixedSeparatedCoefficient T.cost 0 (ν : ℝ) B l e ≠ 0)
    (x : MixedCoefficientPoint S) :
    mixedTreeSeparatedSum 0 (ν : ℝ) B l e x = 0 := by
  classical
  have hfun : (fun T : OrderedMixedTree S =>
      if (ν : ℝ) ∈ mixedMainCharges T.cost 0 then
        T.weight x * mixedSeparatedCoefficient T.cost 0 (ν : ℝ) B l e else 0) = 0 := by
    funext T
    by_cases hT : (ν : ℝ) ∈ mixedMainCharges T.cost 0
    · have hc : mixedSeparatedCoefficient T.cost 0 (ν : ℝ) B l e = 0 := by
        by_contra hne
        exact h ⟨T, hT, hne⟩
      simp [hT, hc]
    · simp [hT]
  simp only [mixedTreeSeparatedSum, hfun]
  exact tsum_zero

private theorem small_nsmul_neg (n : ℕ) (g : Hilbert16.Retest.FlagExponent m) :
    n • (-g) = -(n • g) := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        (n + 1) • (-g) = n • (-g) + -g := succ_nsmul _ _
        _ = -(n • g) + -g := by rw [ih]
        _ = -(n • g + g) := by rw [neg_add]
        _ = -((n + 1) • g) := by rw [succ_nsmul]

private theorem small_nat_net_zsmul (g : Hilbert16.Retest.FlagExponent m) (p q : ℕ) :
    p • g + q • (-g) = ((p : ℤ) - (q : ℤ)) • g := by
  calc
    p • g + q • (-g) = p • g + -(q • g) := by rw [small_nsmul_neg]
    _ = (p : ℤ) • g + -((q : ℤ) • g) := by rw [← natCast_zsmul, ← natCast_zsmul]
    _ = (p : ℤ) • g + (-(q : ℤ)) • g := by rw [neg_zsmul]
    _ = ((p : ℤ) + -(q : ℤ)) • g := by rw [← add_zsmul]
    _ = ((p : ℤ) - (q : ℤ)) • g := by rw [sub_eq_add_neg]

private theorem small_primary_clock_inverse_data {r : ℕ}
    (primary : Fin r → PrimaryCombination D) (j : Fin r) :
    let g := exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (primary j))))
    let q : FlagArray m n b :=
      formalClock D (ClockExpression.primary (primary := primary) j)
    let E := smallCorrectionAlphabet g q
    let y : FlagArray m n b :=
      Hilbert16.Retest.CoefficientArray.monomial g * Ring.inverse q
    q = Hilbert16.Retest.CoefficientArray.monomial g * smallClockCorrection g q ∧
      Function.support (smallClockCorrection g q).coeff ⊆
        (AddSubmonoid.closure E : Set (Hilbert16.Retest.FlagExponent m)) ∧
      Ring.inverse q = Hilbert16.Retest.CoefficientArray.monomial (-g) * y ∧
      Function.support y.coeff ⊆
        (AddSubmonoid.closure E : Set (Hilbert16.Retest.FlagExponent m)) := by
  intro g q E y
  have hlead := smallPrimaryLead_spec (primary j)
  have hi₀free : smallPrimaryLead (primary j) ∉ Set.range F.freeNode :=
    (primary j).primary_logs _ (ne_of_gt hlead.1)
  have hgpos : 0 < -g := by
    obtain ⟨l, _, hpos, hzero⟩ := F.leading (smallPrimaryLead (primary j)) hi₀free
    have hF := small_exponentOfCoordinates_pos_of_first_positive
      (F.coefficient (smallPrimaryLead (primary j))) l hpos hzero
    simpa [g, small_exponentOfCoordinates_neg] using hF
  have hfloor := small_primaryClock_support_lower primary j
  have hcoeff := small_primaryClock_leading_coeff primary j
  have ha := small_primary_leading_unit (primary j) (smallPrimaryLead (primary j))
    (ne_of_gt hlead.1)
  have hunit := small_array_unit_of_leading_term q g _ hgpos hfloor hcoeff ha
  have hcorr := (small_clockCorrection_data g q hfloor).2.2
  refine ⟨?_, hcorr, ?_, ?_⟩
  · simpa [q, g, smallClockCorrection] using (small_monomial_shift_cancel g q).symm
  · simpa [y, neg_neg] using (small_monomial_shift_cancel (-g) (Ring.inverse q)).symm
  · intro e he
    obtain ⟨e₁, he₁, e₂, he₂, hsum⟩ :=
      Hilbert16.Retest.CoefficientArray.support_mul_subset
        (Hilbert16.Retest.CoefficientArray.monomial g) (Ring.inverse q) he
    have he₁' : e₁ = g :=
      Set.mem_singleton_iff.mp
        (Hilbert16.Retest.CoefficientArray.support_single_subset g (1 : ComplexOrdinaryGerm b) he₁)
    obtain ⟨a, ha, c, hc, h2⟩ := hunit.2.2 he₂
    have ha' : a = -g := Set.mem_singleton_iff.mp ha
    have hcancel : g + (-g + c) = c :=
      (add_assoc g (-g) c).symm.trans
        ((congrArg (fun t => t + c) (add_neg_cancel g)).trans (zero_add c))
    have heq : e = c :=
      (((hsum.symm.trans (congrArg (fun t => t + e₂) he₁')).trans
        (congrArg (fun t => g + t) h2.symm)).trans
          (congrArg (fun t => g + (t + c)) ha')).trans hcancel
    exact heq ▸ hc

private theorem small_pairedPower_support (g : Hilbert16.Retest.FlagExponent m)
    (q y : FlagArray m n b) {E : Set (Hilbert16.Retest.FlagExponent m)}
    (hfactor : q = Hilbert16.Retest.CoefficientArray.monomial g * smallClockCorrection g q)
    (hcorr : Function.support (smallClockCorrection g q).coeff ⊆
      (AddSubmonoid.closure E : Set (Hilbert16.Retest.FlagExponent m)))
    (hinv : Ring.inverse q = Hilbert16.Retest.CoefficientArray.monomial (-g) * y)
    (hy : Function.support y.coeff ⊆
      (AddSubmonoid.closure E : Set (Hilbert16.Retest.FlagExponent m)))
    (cp ip : ℕ) :
    Function.support (q ^ cp * (Ring.inverse q) ^ ip).coeff ⊆
      ({((cp : ℤ) - (ip : ℤ)) • g} : Set (Hilbert16.Retest.FlagExponent m)) +
        (AddSubmonoid.closure E : Set (Hilbert16.Retest.FlagExponent m)) := by
  have hpow := small_power_shifted_support g hfactor hcorr cp
  have hinvpow := small_power_shifted_support (-g) hinv hy ip
  intro e he
  obtain ⟨e₁, he₁, e₂, he₂, hsum⟩ :=
    Hilbert16.Retest.CoefficientArray.support_mul_subset (q ^ cp) ((Ring.inverse q) ^ ip) he
  obtain ⟨s, hs, c₁, hc₁, h₁⟩ := hpow he₁
  have hs' : s = cp • g := Set.mem_singleton_iff.mp hs
  obtain ⟨u, hu, c₂, hc₂, h₂⟩ := hinvpow he₂
  have hu' : u = ip • (-g) := Set.mem_singleton_iff.mp hu
  refine ⟨((cp : ℤ) - (ip : ℤ)) • g, Set.mem_singleton _, c₁ + c₂,
    AddSubmonoid.add_mem _ hc₁ hc₂, ?_⟩
  calc
    ((cp : ℤ) - (ip : ℤ)) • g + (c₁ + c₂)
        = (cp • g + ip • (-g)) + (c₁ + c₂) := by rw [← small_nat_net_zsmul]
    _ = (s + u) + (c₁ + c₂) := by rw [← hs', ← hu']
    _ = (s + c₁) + (u + c₂) := by abel
    _ = e₁ + e₂ := by
      exact (congrArg (fun t => t + (u + c₂)) h₁).trans (congrArg (fun t => e₁ + t) h₂)
    _ = e := hsum

private theorem small_singleton_into_closure {x : FlagArray m n b}
    {a : Hilbert16.Retest.FlagExponent m} {E : Set (Hilbert16.Retest.FlagExponent m)}
    (hx : Function.support x.coeff ⊆ ({a} : Set (Hilbert16.Retest.FlagExponent m))) :
    Function.support x.coeff ⊆
      ({a} : Set (Hilbert16.Retest.FlagExponent m)) +
        (AddSubmonoid.closure E : Set (Hilbert16.Retest.FlagExponent m)) := by
  intro e he
  refine ⟨a, Set.mem_singleton _, 0, AddSubmonoid.zero_mem _, ?_⟩
  exact (add_zero a).trans (Set.mem_singleton_iff.mp (hx he)).symm

private theorem small_singletonClosure_mul {x y : FlagArray m n b}
    {a b : Hilbert16.Retest.FlagExponent m} {E : Set (Hilbert16.Retest.FlagExponent m)}
    (hx : Function.support x.coeff ⊆
      ({a} : Set (Hilbert16.Retest.FlagExponent m)) +
        (AddSubmonoid.closure E : Set (Hilbert16.Retest.FlagExponent m)))
    (hy : Function.support y.coeff ⊆
      ({b} : Set (Hilbert16.Retest.FlagExponent m)) +
        (AddSubmonoid.closure E : Set (Hilbert16.Retest.FlagExponent m))) :
    Function.support (x * y).coeff ⊆
      ({a + b} : Set (Hilbert16.Retest.FlagExponent m)) +
        (AddSubmonoid.closure E : Set (Hilbert16.Retest.FlagExponent m)) := by
  intro e he
  obtain ⟨e₁, he₁, e₂, he₂, hsum⟩ :=
    Hilbert16.Retest.CoefficientArray.support_mul_subset x y he
  obtain ⟨s, hs, c₁, hc₁, h₁⟩ := hx he₁
  obtain ⟨u, hu, c₂, hc₂, h₂⟩ := hy he₂
  have hs' : s = a := Set.mem_singleton_iff.mp hs
  have hu' : u = b := Set.mem_singleton_iff.mp hu
  refine ⟨a + b, Set.mem_singleton _, c₁ + c₂, AddSubmonoid.add_mem _ hc₁ hc₂, ?_⟩
  calc
    (a + b) + (c₁ + c₂) = (s + u) + (c₁ + c₂) := by rw [← hs', ← hu']
    _ = (s + c₁) + (u + c₂) := by abel
    _ = e₁ + e₂ := by
      exact (congrArg (fun t => t + (u + c₂)) h₁).trans (congrArg (fun t => e₁ + t) h₂)
    _ = e := hsum

private theorem small_slopeZero_array_support
    (A : PrimitiveFlagMap (.mixed S C) D) (geom : MixedUnbalancedGeometry A 0)
    (μ : MixedMonomial) (hslope : μ.slope = 0) :
    let rL := geom.primaryIndex 0
    let rW := geom.primaryIndex 1
    let gL := exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rL))))
    let gW := exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rW))))
    let EL := smallCorrectionAlphabet gL
      (formalClock D (ClockExpression.primary (primary := A.primary) rL))
    let EW := smallCorrectionAlphabet gW
      (formalClock D (ClockExpression.primary (primary := A.primary) rW))
    Function.support (mixedMonomialArray A μ).coeff ⊆
      ({exponentOfCoordinates m (μ.rate 0 • (A.primary rL).coefficient) +
          exponentOfCoordinates m (μ.rate 1 • (A.primary rW).coefficient) +
          smallNetL μ • gL + smallNetW μ • gW} :
        Set (Hilbert16.Retest.FlagExponent m)) +
        (AddSubmonoid.closure (EL ∪ EW) : Set (Hilbert16.Retest.FlagExponent m)) := by
  intro rL rW gL gW EL EW
  let qL : FlagArray m n b :=
    formalClock D (ClockExpression.primary (primary := A.primary) rL)
  let qW : FlagArray m n b :=
    formalClock D (ClockExpression.primary (primary := A.primary) rW)
  let yL : FlagArray m n b :=
    Hilbert16.Retest.CoefficientArray.monomial gL * Ring.inverse qL
  let yW : FlagArray m n b :=
    Hilbert16.Retest.CoefficientArray.monomial gW * Ring.inverse qW
  have hpackL :
      qL = Hilbert16.Retest.CoefficientArray.monomial gL * smallClockCorrection gL qL ∧
        Function.support (smallClockCorrection gL qL).coeff ⊆
          (AddSubmonoid.closure EL : Set (Hilbert16.Retest.FlagExponent m)) ∧
        Ring.inverse qL = Hilbert16.Retest.CoefficientArray.monomial (-gL) * yL ∧
        Function.support yL.coeff ⊆
          (AddSubmonoid.closure EL : Set (Hilbert16.Retest.FlagExponent m)) := by
    simpa [qL, yL, gL, EL] using small_primary_clock_inverse_data A.primary rL
  have hpackW :
      qW = Hilbert16.Retest.CoefficientArray.monomial gW * smallClockCorrection gW qW ∧
        Function.support (smallClockCorrection gW qW).coeff ⊆
          (AddSubmonoid.closure EW : Set (Hilbert16.Retest.FlagExponent m)) ∧
        Ring.inverse qW = Hilbert16.Retest.CoefficientArray.monomial (-gW) * yW ∧
        Function.support yW.coeff ⊆
          (AddSubmonoid.closure EW : Set (Hilbert16.Retest.FlagExponent m)) := by
    simpa [qW, yW, gW, EW] using small_primary_clock_inverse_data A.primary rW
  obtain ⟨hfactorL, hcorrL, hinvL, hyL⟩ := hpackL
  obtain ⟨hfactorW, hcorrW, hinvW, hyW⟩ := hpackW
  have hcorrLU : Function.support (smallClockCorrection gL qL).coeff ⊆
      (AddSubmonoid.closure (EL ∪ EW) : Set _) := by
    intro e he
    exact AddSubmonoid.closure_mono Set.subset_union_left (hcorrL he)
  have hyLU : Function.support yL.coeff ⊆ (AddSubmonoid.closure (EL ∪ EW) : Set _) := by
    intro e he
    exact AddSubmonoid.closure_mono Set.subset_union_left (hyL he)
  have hcorrWU : Function.support (smallClockCorrection gW qW).coeff ⊆
      (AddSubmonoid.closure (EL ∪ EW) : Set _) := by
    intro e he
    exact AddSubmonoid.closure_mono Set.subset_union_right (hcorrW he)
  have hyWU : Function.support yW.coeff ⊆ (AddSubmonoid.closure (EL ∪ EW) : Set _) := by
    intro e he
    exact AddSubmonoid.closure_mono Set.subset_union_right (hyW he)
  have hLclock : formalClock D (A.clockExpression 0) = qL := by
    simpa [qL] using congrArg (formalClock D) (geom.primary_eq 0)
  have hWclock : formalClock D (A.clockExpression 1) = qW := by
    simpa [qW] using congrArg (formalClock D) (geom.primary_eq 1)
  have hdet : formalDetuning A μ.slope = qW := by
    rw [hslope, small_formalDetuning_zero, hWclock]
  let dL := formalDecayRate D (A.clockExpression 0) (μ.rate 0)
  let dW := formalDecayRate D (A.clockExpression 1) (μ.rate 1)
  let pL := qL ^ μ.clockPower 0 * (Ring.inverse qL) ^ μ.inversePower 0
  let pW := qW ^ μ.clockPower 1 * (Ring.inverse qW) ^ μ.inversePower 1
  let pD := qW ^ μ.detuningPower * (Ring.inverse qW) ^ μ.inverseDetuningPower
  have harray : mixedMonomialArray A μ = dL * dW * pL * pW * pD := by
    simp only [mixedMonomialArray, dL, dW, pL, pW, pD, hLclock, hWclock, hdet]
    ac_rfl
  let τL := exponentOfCoordinates m (μ.rate 0 • (A.primary rL).coefficient)
  let τW := exponentOfCoordinates m (μ.rate 1 • (A.primary rW).coefficient)
  let nL : ℤ := (μ.clockPower 0 : ℤ) - (μ.inversePower 0 : ℤ)
  let nW : ℤ := (μ.clockPower 1 : ℤ) - (μ.inversePower 1 : ℤ)
  let nD : ℤ := (μ.detuningPower : ℤ) - (μ.inverseDetuningPower : ℤ)
  have hdL : Function.support dL.coeff ⊆ ({τL} : Set _) := by
    dsimp [dL, τL]
    rw [geom.primary_eq 0]
    exact small_formalDecayRate_support rL (μ.rate 0)
  have hdW : Function.support dW.coeff ⊆ ({τW} : Set _) := by
    dsimp [dW, τW]
    rw [geom.primary_eq 1]
    exact small_formalDecayRate_support rW (μ.rate 1)
  have hpL : Function.support pL.coeff ⊆ ({nL • gL} : Set _) +
      (AddSubmonoid.closure (EL ∪ EW) : Set _) := by
    dsimp [pL]
    simpa [nL] using
      small_pairedPower_support gL qL yL hfactorL hcorrLU hinvL hyLU
        (μ.clockPower 0) (μ.inversePower 0)
  have hpW : Function.support pW.coeff ⊆ ({nW • gW} : Set _) +
      (AddSubmonoid.closure (EL ∪ EW) : Set _) := by
    dsimp [pW]
    simpa [nW] using
      small_pairedPower_support gW qW yW hfactorW hcorrWU hinvW hyWU
        (μ.clockPower 1) (μ.inversePower 1)
  have hpD : Function.support pD.coeff ⊆ ({nD • gW} : Set _) +
      (AddSubmonoid.closure (EL ∪ EW) : Set _) := by
    dsimp [pD]
    simpa [nD] using
      small_pairedPower_support gW qW yW hfactorW hcorrWU hinvW hyWU
        μ.detuningPower μ.inverseDetuningPower
  have hprod := small_singletonClosure_mul
    (small_singletonClosure_mul
      (small_singletonClosure_mul
        (small_singletonClosure_mul
          (small_singleton_into_closure (E := EL ∪ EW) hdL)
          (small_singleton_into_closure (E := EL ∪ EW) hdW)) hpL) hpW) hpD
  have hsing : (((τL + τW) + nL • gL) + nW • gW) + nD • gW =
      τL + τW + smallNetL μ • gL + smallNetW μ • gW := by
    have hnetL : smallNetL μ = nL := by simp [smallNetL, smallClockNet, nL]
    have hnetW : smallNetW μ = nW + nD := by simp [smallNetW, smallClockNet, nW, nD]
    have hre : (((τL + τW) + nL • gL) + nW • gW) + nD • gW =
        ((τL + τW) + nL • gL) + (nW • gW + nD • gW) := by abel
    have hsum : nW • gW + nD • gW = (nW + nD) • gW := (add_zsmul gW nW nD).symm
    have hstep := hre.trans (congrArg (fun t => ((τL + τW) + nL • gL) + t) hsum)
    rw [hnetL, hnetW]
    exact hstep
  intro e he
  rw [harray] at he
  obtain ⟨s, hs, c, hc, hse⟩ := hprod he
  have hs' : s = (((τL + τW) + nL • gL) + nW • gW) + nD • gW :=
    Set.mem_singleton_iff.mp hs
  refine ⟨τL + τW + smallNetL μ • gL + smallNetW μ • gW, Set.mem_singleton _, c, hc, ?_⟩
  exact (congrArg (fun t => t + c) ((hsing.symm.trans hs'.symm))).trans hse

private theorem small_coord_zero (j : Fin m) :
    exponentCoordinates m (0 : Hilbert16.Retest.FlagExponent m) j = 0 := by
  have h := congrFun (exponentCoordinates_ofCoordinates m (0 : Space m)) j
  simpa [exponentOfCoordinates_zero] using h

private theorem small_coord_add (x y : Hilbert16.Retest.FlagExponent m) (j : Fin m) :
    exponentCoordinates m (x + y) j =
      exponentCoordinates m x j + exponentCoordinates m y j := by
  have hx := exponentOfCoordinates_coordinates m x
  have hy := exponentOfCoordinates_coordinates m y
  have hxy : x + y =
      exponentOfCoordinates m (exponentCoordinates m x + exponentCoordinates m y) := by
    have h1 : x + y =
        exponentOfCoordinates m (exponentCoordinates m x) +
          exponentOfCoordinates m (exponentCoordinates m y) :=
      (congrArg (fun t => t + y) hx.symm).trans
        (congrArg (fun t => exponentOfCoordinates m (exponentCoordinates m x) + t) hy.symm)
    exact h1.trans (small_exponentOfCoordinates_add _ _).symm
  have hcoord := congrFun (congrArg (exponentCoordinates m) hxy) j
  rw [exponentCoordinates_ofCoordinates] at hcoord
  simpa [Pi.add_apply] using hcoord

private theorem small_coord_zsmul (z : ℤ) (x : Hilbert16.Retest.FlagExponent m) (j : Fin m) :
    exponentCoordinates m (z • x) j = (z : ℝ) * exponentCoordinates m x j := by
  have hx := exponentOfCoordinates_coordinates m x
  have hzx : z • x = exponentOfCoordinates m ((z : ℝ) • exponentCoordinates m x) := by
    have h1 : z • x = z • exponentOfCoordinates m (exponentCoordinates m x) :=
      congrArg (fun t => z • t) hx.symm
    exact h1.trans (small_exponentOfCoordinates_zsmul z _).symm
  have hcoord := congrFun (congrArg (exponentCoordinates m) hzx) j
  rw [exponentCoordinates_ofCoordinates] at hcoord
  simpa [Pi.smul_apply, smul_eq_mul] using hcoord

private theorem small_primaryClock_support_shape {r : ℕ}
    (primary : Fin r → PrimaryCombination D) (j : Fin r)
    {e : Hilbert16.Retest.FlagExponent m}
    (he : e ∈ Function.support
      (formalClock D (ClockExpression.primary (primary := primary) j)).coeff) :
    e = 0 ∨ ∃ i : Fin m, smallPrimaryLead (primary j) ≤ i ∧
      e = exponentOfCoordinates m (-(F.coefficient i)) := by
  let P := primary j
  let i₀ := smallPrimaryLead P
  have hlead := smallPrimaryLead_spec P
  have hdecomp := small_primaryClock_eq_sum primary j
  rw [hdecomp] at he
  have hparts : e ∈ Function.support (∑ i : Fin m, smallPrimaryClockTerm P i).coeff ∪
      Function.support (Hilbert16.Retest.CoefficientArray.single 0
        (ordinaryGermAt b (fun t => ((P.ordinary.value t : ℝ) : ℂ)))).coeff :=
    Function.support_add _ _ he
  rcases hparts with hsum | hord
  · have hsome : ∃ i : Fin m,
        e ∈ Function.support (smallPrimaryClockTerm P i).coeff :=
      Set.mem_iUnion.mp ((small_support_finset_sum_subset (smallPrimaryClockTerm P)) hsum)
    rcases hsome with ⟨i, hi⟩
    have hi' : e ∈ Function.support
        (Hilbert16.Retest.CoefficientArray.single
          (exponentOfCoordinates m (-(F.coefficient i)))
          (smallPrimaryClockTermGerm P i)).coeff := by
      simpa [smallPrimaryClockTerm] using hi
    have hs := small_single_support_spec hi'
    have hci : P.coefficient i ≠ 0 := by
      intro hzero
      have hc : ordinaryGermAt b (fun _ : Space n => ((P.coefficient i : ℝ) : ℂ)) = 0 := by
        have hf : (fun _ : Space n => ((P.coefficient i : ℝ) : ℂ)) = fun _ => (0 : ℂ) := by
          funext t
          simp [hzero]
        rw [hf, small_ordinaryGermAt_zero]
      have : smallPrimaryClockTermGerm P i = 0 := by
        simp [smallPrimaryClockTermGerm, hc]
      exact hs.2 this
    have hleadle : i₀ ≤ i := by
      by_contra hnot
      exact hci (hlead.2 i (lt_of_not_ge hnot))
    exact Or.inr ⟨i, hleadle, hs.1⟩
  · exact Or.inl (small_single_support_spec hord).1

/-- A corrected primary clock is a gap `F_i₀ - F_j` or the row `F_i₀`, hence zero through `i₀`. -/
private theorem small_clockCorrection_coord_vanish {r : ℕ}
    (primary : Fin r → PrimaryCombination D) (j : Fin r)
    {t : Fin m} (ht : t ≤ smallPrimaryLead (primary j))
    {e : Hilbert16.Retest.FlagExponent m}
    (he : e ∈ Function.support (smallClockCorrection
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (primary j)))))
      (formalClock D (ClockExpression.primary (primary := primary) j))).coeff) :
    exponentCoordinates m e t = 0 := by
  let i₀ := smallPrimaryLead (primary j)
  let g := exponentOfCoordinates m (-(F.coefficient i₀))
  let q := formalClock D (ClockExpression.primary (primary := primary) j)
  obtain ⟨e₁, he₁, e₂, he₂, hsum⟩ :=
    Hilbert16.Retest.CoefficientArray.support_mul_subset
      (Hilbert16.Retest.CoefficientArray.monomial (-g)) q he
  have he₁' : e₁ = -g :=
    Set.mem_singleton_iff.mp
      (Hilbert16.Retest.CoefficientArray.support_single_subset
        (-g) (1 : ComplexOrdinaryGerm b) he₁)
  have hshift : e = -g + e₂ :=
    hsum.symm.trans (congrArg (fun u => u + e₂) he₁')
  have hg : -g = exponentOfCoordinates m (F.coefficient i₀) := by
    dsimp [g]
    rw [small_exponentOfCoordinates_neg]
    simp
  rcases small_primaryClock_support_shape primary j he₂ with he0 | ⟨i, hi, hei⟩
  · have he₂' : e₂ = 0 := he0
    have hzero : -g + e₂ = -g :=
      (congrArg (fun u => -g + u) he₂').trans (add_zero (-g))
    have heF : e = exponentOfCoordinates m (F.coefficient i₀) :=
      (hshift.trans hzero).trans hg
    have hcoord := congrFun (congrArg (exponentCoordinates m) heF) t
    rw [exponentCoordinates_ofCoordinates] at hcoord
    rw [hcoord]
    exact F.triangular i₀ t ht
  · have h1 : -g + e₂ = exponentOfCoordinates m (F.coefficient i₀) + e₂ :=
      congrArg (fun u => u + e₂) hg
    have h2 : exponentOfCoordinates m (F.coefficient i₀) + e₂ =
        exponentOfCoordinates m (F.coefficient i₀) +
          exponentOfCoordinates m (-(F.coefficient i)) :=
      congrArg (fun u => exponentOfCoordinates m (F.coefficient i₀) + u) hei
    have hsub : exponentOfCoordinates m (F.coefficient i₀) +
        exponentOfCoordinates m (-(F.coefficient i)) =
        exponentOfCoordinates m (F.coefficient i₀ - F.coefficient i) := by
      rw [← small_exponentOfCoordinates_add]
      congr 1
    have heF : e = exponentOfCoordinates m (F.coefficient i₀ - F.coefficient i) :=
      hshift.trans (h1.trans (h2.trans hsub))
    have hcoord := congrFun (congrArg (exponentCoordinates m) heF) t
    rw [exponentCoordinates_ofCoordinates] at hcoord
    rw [hcoord]
    exact small_clockGap_vanish hi t ht

private theorem small_closure_coord_vanish
    {E : Set (Hilbert16.Retest.FlagExponent m)} {i₀ : Fin m}
    (hE : ∀ e ∈ E, ∀ t : Fin m, t ≤ i₀ → exponentCoordinates m e t = 0)
    {μ : Hilbert16.Retest.FlagExponent m} (hμ : μ ∈ AddSubmonoid.closure E)
    {t : Fin m} (ht : t ≤ i₀) : exponentCoordinates m μ t = 0 := by
  induction hμ using AddSubmonoid.closure_induction with
  | mem e he => exact hE e he t ht
  | zero => exact small_coord_zero t
  | add x y _ _ ihx ihy =>
      rw [small_coord_add, ihx, ihy, add_zero]

/-- `F_i = F_n + F_k` rewrites the two clock nets as `-l' F_i + e' F_k`. -/
private theorem small_geom_net_tie
    (A : PrimitiveFlagMap (.mixed S C) D) (geom : MixedUnbalancedGeometry A 0)
    (nL nW : ℤ) :
    nL • exponentOfCoordinates m
        (-(F.coefficient (smallPrimaryLead (A.primary (geom.primaryIndex 0))))) +
      nW • exponentOfCoordinates m
        (-(F.coefficient (smallPrimaryLead (A.primary (geom.primaryIndex 1))))) =
      (-(nL + nW)) • exponentOfCoordinates m (F.coefficient (geom.leadingNode 0)) +
        nW • exponentOfCoordinates m (F.coefficient geom.ratioNode) := by
  have hL : smallPrimaryLead (A.primary (geom.primaryIndex 0)) = geom.leadingNode 0 :=
    small_lead_unique _ _ (geom.leading_pos 0) (geom.leading_before 0)
  have hW : smallPrimaryLead (A.primary (geom.primaryIndex 1)) = geom.leadingNode 1 :=
    small_lead_unique _ _ (geom.leading_pos 1) (geom.leading_before 1)
  have hvec :
      (nL : ℝ) • (-(F.coefficient (geom.leadingNode 0))) +
        (nW : ℝ) • (-(F.coefficient (geom.leadingNode 1))) =
        (((-(nL + nW) : ℤ) : ℝ) • F.coefficient (geom.leadingNode 0)) +
          ((nW : ℝ) • F.coefficient geom.ratioNode) := by
    have hrow : F.coefficient geom.ratioNode =
        F.coefficient (geom.leadingNode 0) - F.coefficient (geom.leadingNode 1) := by
      funext t
      have hclock : otherMixedClock (0 : Fin 2) = 1 := by simp [otherMixedClock]
      have h := congrFun geom.log_row_tie t
      rw [hclock] at h
      simp only [Pi.add_apply] at h
      simp only [Pi.sub_apply]
      linarith
    rw [hrow]
    funext t
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul,
      Int.cast_neg, Int.cast_add]
    ring
  have hLexp : nL • exponentOfCoordinates m (-(F.coefficient (geom.leadingNode 0))) =
      exponentOfCoordinates m ((nL : ℝ) • (-(F.coefficient (geom.leadingNode 0)))) :=
    (small_exponentOfCoordinates_zsmul nL (-(F.coefficient (geom.leadingNode 0)))).symm
  have hWexp : nW • exponentOfCoordinates m (-(F.coefficient (geom.leadingNode 1))) =
      exponentOfCoordinates m ((nW : ℝ) • (-(F.coefficient (geom.leadingNode 1)))) :=
    (small_exponentOfCoordinates_zsmul nW (-(F.coefficient (geom.leadingNode 1)))).symm
  have hsumL :
      nL • exponentOfCoordinates m (-(F.coefficient (geom.leadingNode 0))) +
        nW • exponentOfCoordinates m (-(F.coefficient (geom.leadingNode 1))) =
      exponentOfCoordinates m
        ((nL : ℝ) • (-(F.coefficient (geom.leadingNode 0))) +
          (nW : ℝ) • (-(F.coefficient (geom.leadingNode 1)))) :=
    (congrArg (fun u =>
        u + nW • exponentOfCoordinates m (-(F.coefficient (geom.leadingNode 1)))) hLexp).trans
      ((congrArg (fun u =>
          exponentOfCoordinates m ((nL : ℝ) • (-(F.coefficient (geom.leadingNode 0)))) + u)
        hWexp).trans (small_exponentOfCoordinates_add _ _).symm)
  have hR1 : (-(nL + nW)) • exponentOfCoordinates m (F.coefficient (geom.leadingNode 0)) =
      exponentOfCoordinates m
        (((-(nL + nW) : ℤ) : ℝ) • F.coefficient (geom.leadingNode 0)) :=
    (small_exponentOfCoordinates_zsmul (-(nL + nW)) (F.coefficient (geom.leadingNode 0))).symm
  have hR2 : nW • exponentOfCoordinates m (F.coefficient geom.ratioNode) =
      exponentOfCoordinates m ((nW : ℝ) • F.coefficient geom.ratioNode) :=
    (small_exponentOfCoordinates_zsmul nW (F.coefficient geom.ratioNode)).symm
  have hsumR :
      (-(nL + nW)) • exponentOfCoordinates m (F.coefficient (geom.leadingNode 0)) +
        nW • exponentOfCoordinates m (F.coefficient geom.ratioNode) =
      exponentOfCoordinates m
        (((-(nL + nW) : ℤ) : ℝ) • F.coefficient (geom.leadingNode 0) +
          (nW : ℝ) • F.coefficient geom.ratioNode) :=
    (congrArg (fun u => u + nW • exponentOfCoordinates m (F.coefficient geom.ratioNode)) hR1).trans
      ((congrArg (fun u =>
          exponentOfCoordinates m
            (((-(nL + nW) : ℤ) : ℝ) • F.coefficient (geom.leadingNode 0)) + u) hR2).trans
        (small_exponentOfCoordinates_add _ _).symm)
  rw [hL, hW]
  exact hsumL.trans ((congrArg (exponentOfCoordinates m) hvec).trans hsumR.symm)

private theorem small_geom_net_coord
    (A : PrimitiveFlagMap (.mixed S C) D) (geom : MixedUnbalancedGeometry A 0)
    (nL nW : ℤ) {t : Fin m} (ht : t ≤ geom.leadingNode 0) :
    exponentCoordinates m
        (nL • exponentOfCoordinates m
            (-(F.coefficient (smallPrimaryLead (A.primary (geom.primaryIndex 0))))) +
          nW • exponentOfCoordinates m
            (-(F.coefficient (smallPrimaryLead (A.primary (geom.primaryIndex 1)))))) t = 0 := by
  have htie := small_geom_net_tie A geom nL nW
  have hFi : F.coefficient (geom.leadingNode 0) t = 0 := F.triangular _ _ ht
  have hFk : F.coefficient geom.ratioNode t = 0 :=
    F.triangular _ _ (le_trans ht (le_of_lt geom.leading_lt_ratio))
  have hstep := congrFun (congrArg (exponentCoordinates m) htie) t
  calc
    exponentCoordinates m
          (nL • exponentOfCoordinates m
              (-(F.coefficient (smallPrimaryLead (A.primary (geom.primaryIndex 0))))) +
            nW • exponentOfCoordinates m
              (-(F.coefficient (smallPrimaryLead (A.primary (geom.primaryIndex 1)))))) t
        = exponentCoordinates m
            ((-(nL + nW)) • exponentOfCoordinates m (F.coefficient (geom.leadingNode 0)) +
              nW • exponentOfCoordinates m (F.coefficient geom.ratioNode)) t := hstep
    _ = exponentCoordinates m
            ((-(nL + nW)) • exponentOfCoordinates m (F.coefficient (geom.leadingNode 0))) t +
          exponentCoordinates m
            (nW • exponentOfCoordinates m (F.coefficient geom.ratioNode)) t :=
          small_coord_add _ _ t
    _ = 0 := by
        rw [small_coord_zsmul, small_coord_zsmul, exponentCoordinates_ofCoordinates,
          exponentCoordinates_ofCoordinates, hFi, hFk]
        simp

private theorem small_slope_head_coord
    (A : PrimitiveFlagMap (.mixed S C) D) (geom : MixedUnbalancedGeometry A 0)
    (μ : MixedMonomial) {t : Fin m} (ht : t ≤ geom.leadingNode 0) :
    let rL := geom.primaryIndex 0
    let rW := geom.primaryIndex 1
    let gL := exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rL))))
    let gW := exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rW))))
    exponentCoordinates m
        (exponentOfCoordinates m (μ.rate 0 • (A.primary rL).coefficient) +
          exponentOfCoordinates m (μ.rate 1 • (A.primary rW).coefficient) +
          smallNetL μ • gL + smallNetW μ • gW) t =
      μ.rate 0 * (A.primary rL).coefficient t := by
  intro rL rW gL gW
  set a := exponentOfCoordinates m (μ.rate 0 • (A.primary rL).coefficient)
  set b := exponentOfCoordinates m (μ.rate 1 • (A.primary rW).coefficient)
  set c := smallNetL μ • gL
  set d := smallNetW μ • gW
  have hassoc : ((a + b) + c) + d = (a + b) + (c + d) := add_assoc (a + b) c d
  have hleft := congrFun (congrArg (exponentCoordinates m) hassoc) t
  have hnet := small_geom_net_coord A geom (smallNetL μ) (smallNetW μ) ht
  have hcd : exponentCoordinates m (c + d) t = 0 := by
    simpa [c, d, gL, gW, rL, rW] using hnet
  have ha : exponentCoordinates m a t =
      μ.rate 0 * (A.primary rL).coefficient t := by
    simpa [a, Pi.smul_apply, smul_eq_mul] using
      congrFun (exponentCoordinates_ofCoordinates m
        (μ.rate 0 • (A.primary rL).coefficient)) t
  have hb0 : exponentCoordinates m b t = 0 := by
    have hcoef : (A.primary rW).coefficient t = 0 :=
      geom.leading_before 1 t (lt_of_le_of_lt ht geom.dominant_earlier)
    simpa [b, Pi.smul_apply, smul_eq_mul, hcoef] using
      congrFun (exponentCoordinates_ofCoordinates m
        (μ.rate 1 • (A.primary rW).coefficient)) t
  calc
    exponentCoordinates m (((a + b) + c) + d) t
        = exponentCoordinates m ((a + b) + (c + d)) t := hleft
    _ = exponentCoordinates m (a + b) t + exponentCoordinates m (c + d) t :=
          small_coord_add _ _ t
    _ = (exponentCoordinates m a t + exponentCoordinates m b t) +
          exponentCoordinates m (c + d) t := by
        rw [small_coord_add]
    _ = μ.rate 0 * (A.primary rL).coefficient t := by
        rw [ha, hb0, hcd]
        ring

private theorem small_geom_closure_coord_vanish
    (A : PrimitiveFlagMap (.mixed S C) D) (geom : MixedUnbalancedGeometry A 0)
    {t : Fin m} (ht : t ≤ geom.leadingNode 0)
    {e : Hilbert16.Retest.FlagExponent m}
    (he : e ∈ AddSubmonoid.closure
      ((smallCorrectionAlphabet
          (exponentOfCoordinates m
            (-(F.coefficient (smallPrimaryLead (A.primary (geom.primaryIndex 0))))))
          (formalClock D (ClockExpression.primary (primary := A.primary) (geom.primaryIndex 0)))) ∪
        (smallCorrectionAlphabet
          (exponentOfCoordinates m
            (-(F.coefficient (smallPrimaryLead (A.primary (geom.primaryIndex 1))))))
          (formalClock D
            (ClockExpression.primary (primary := A.primary) (geom.primaryIndex 1)))))) :
    exponentCoordinates m e t = 0 := by
  let iL := smallPrimaryLead (A.primary (geom.primaryIndex 0))
  let iW := smallPrimaryLead (A.primary (geom.primaryIndex 1))
  have hL : iL = geom.leadingNode 0 :=
    small_lead_unique _ _ (geom.leading_pos 0) (geom.leading_before 0)
  have hW : iW = geom.leadingNode 1 :=
    small_lead_unique _ _ (geom.leading_pos 1) (geom.leading_before 1)
  refine small_closure_coord_vanish ?_ he ht
  intro u hu s hs
  rcases hu with hu | hu
  · have hsL : s ≤ iL := by
      rw [hL]
      exact hs
    simpa [iL] using
      small_clockCorrection_coord_vanish (A.primary) (geom.primaryIndex 0) hsL hu.1
  · have hsW : s ≤ iW := by
      rw [hW]
      exact le_of_lt (lt_of_le_of_lt hs geom.dominant_earlier)
    simpa [iW] using
      small_clockCorrection_coord_vanish (A.primary) (geom.primaryIndex 1) hsW hu.1

/-- At the leading node of the slow clock, and before it, only `rate₀ c_L` survives. -/
private theorem small_slopeZero_coord_through
    (A : PrimitiveFlagMap (.mixed S C) D) (geom : MixedUnbalancedGeometry A 0)
    (μ : MixedMonomial) (hslope : μ.slope = 0)
    {e : Hilbert16.Retest.FlagExponent m}
    (he : e ∈ Function.support (mixedMonomialArray A μ).coeff)
    {t : Fin m} (ht : t ≤ geom.leadingNode 0) :
    exponentCoordinates m e t =
      μ.rate 0 * (A.primary (geom.primaryIndex 0)).coefficient t := by
  let rL := geom.primaryIndex 0
  let rW := geom.primaryIndex 1
  let gL := exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rL))))
  let gW := exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rW))))
  let EL := smallCorrectionAlphabet gL
    (formalClock D (ClockExpression.primary (primary := A.primary) rL))
  let EW := smallCorrectionAlphabet gW
    (formalClock D (ClockExpression.primary (primary := A.primary) rW))
  let head := exponentOfCoordinates m (μ.rate 0 • (A.primary rL).coefficient) +
    exponentOfCoordinates m (μ.rate 1 • (A.primary rW).coefficient) +
    smallNetL μ • gL + smallNetW μ • gW
  have hsup : Function.support (mixedMonomialArray A μ).coeff ⊆
      ({head} : Set (Hilbert16.Retest.FlagExponent m)) +
        (AddSubmonoid.closure (EL ∪ EW) : Set (Hilbert16.Retest.FlagExponent m)) := by
    simpa [rL, rW, gL, gW, EL, EW, head] using small_slopeZero_array_support A geom μ hslope
  obtain ⟨s, hs, c, hc, hse⟩ := hsup he
  have hs' : s = head := Set.mem_singleton_iff.mp hs
  have hse' : exponentCoordinates m e t =
      exponentCoordinates m s t + exponentCoordinates m c t := by
    have h := small_coord_add s c t
    exact (congrFun (congrArg (exponentCoordinates m) hse) t).symm.trans h
  have hc0 : exponentCoordinates m c t = 0 := by
    simpa [EL, EW, gL, gW, rL, rW] using small_geom_closure_coord_vanish A geom ht hc
  have hs0 : exponentCoordinates m s t =
      μ.rate 0 * (A.primary rL).coefficient t := by
    have hhead := small_slope_head_coord A geom μ ht
    simpa [head, rL, rW, gL, gW, hs'] using hhead
  rw [hse', hc0, hs0, add_zero]

private theorem small_nsmul_coord (n : ℕ) (g : Hilbert16.Retest.FlagExponent m) (j : Fin m) :
    exponentCoordinates m (n • g) j = (n : ℝ) * exponentCoordinates m g j := by
  have h := small_coord_zsmul (n : ℤ) g j
  simpa [natCast_zsmul] using h

/-- Natural multiples of one lexicographically positive exponent are prefix left finite. -/
private theorem small_ray_prefixLeftFinite {g : Hilbert16.Retest.FlagExponent m} (hg : 0 < g) :
    Hilbert16.Retest.PrefixLeftFinite {x | ∃ n : ℕ, x = n • g} := by
  obtain ⟨i₀, hi₀, hzero⟩ := small_exists_first_positive_of_exponent_pos hg
  let head : ℕ → ℝ := fun n => (n : ℝ) * exponentCoordinates m g i₀
  let A : ℕ → Set (Hilbert16.Retest.FlagExponent m) := fun n => {n • g}
  have hPLF : Hilbert16.Retest.PrefixLeftFinite (⋃ n ∈ (Set.univ : Set ℕ), A n) := by
    refine small_prefixLeftFinite_chargeSlices i₀ (Set.univ : Set ℕ) head A ?_ ?_ ?_ ?_
    · intro n _
      exact Hilbert16.Retest.PrefixLeftFinite.of_finite (Set.finite_singleton _)
    · intro n _ ν hν
      have hν' : ν = n • g := Set.mem_singleton_iff.mp hν
      rw [hν']
      refine ⟨?_, ?_⟩
      · intro j hj
        rw [small_nsmul_coord, hzero j hj, mul_zero]
      · rw [small_nsmul_coord]
    · intro M
      refine (Finset.finite_toSet
        ((Finset.range (⌊M / exponentCoordinates m g i₀⌋₊ + 1)).image head)).subset ?_
      intro x hx
      rcases hx with ⟨hxM, n, _, hn⟩
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨n, Finset.mem_range.mpr ?_, hn⟩
      have hc : 0 < exponentCoordinates m g i₀ := hi₀
      have hmul : (n : ℝ) * exponentCoordinates m g i₀ ≤ M := by
        change head n ≤ M
        rw [hn]
        exact hxM
      have hdiv : (n : ℝ) ≤ M / exponentCoordinates m g i₀ :=
        (le_div_iff₀ hc).mpr hmul
      exact Nat.lt_succ_of_le (Nat.le_floor hdiv)
    · intro x
      refine (Set.finite_singleton (⌊x / exponentCoordinates m g i₀⌋₊)).subset ?_
      intro n hn
      have hc : 0 < exponentCoordinates m g i₀ := hi₀
      have hxeq : x = (n : ℝ) * exponentCoordinates m g i₀ := hn.2.symm
      have hdiv : x / exponentCoordinates m g i₀ = n := by
        rw [hxeq, mul_div_cancel_right₀ _ (ne_of_gt hc)]
      have hfloor : ⌊x / exponentCoordinates m g i₀⌋₊ = n := by
        rw [hdiv]
        exact Nat.floor_natCast n
      exact hfloor.symm
  have hEq : (⋃ n ∈ (Set.univ : Set ℕ), A n) = {x | ∃ n : ℕ, x = n • g} := by
    ext x
    simp [A]
    constructor <;> rintro ⟨n, hn⟩ <;> exact ⟨n, hn.symm⟩
  exact hEq ▸ hPLF

private theorem small_dependent_exponent_pos {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    0 < exponentOfCoordinates m (F.coefficient i) := by
  obtain ⟨j, hj, hpos, hzero⟩ := F.leading i hi
  exact small_exponentOfCoordinates_pos_of_first_positive (F.coefficient i) j hpos hzero

private theorem small_pos_smul_exponent_pos {v : Space m} {ρ : ℝ}
    (hρ : 0 < ρ) (hv : 0 < exponentOfCoordinates m v) :
    0 < exponentOfCoordinates m (ρ • v) := by
  obtain ⟨i₀, hi₀, hzero⟩ := small_exists_first_positive_of_exponent_pos hv
  have hvi : 0 < v i₀ := by
    simpa [exponentCoordinates_ofCoordinates] using hi₀
  apply small_exponentOfCoordinates_pos_of_first_positive (ρ • v) i₀
  · simpa [Pi.smul_apply, smul_eq_mul] using mul_pos hρ hvi
  · intro j hj
    have hvj : v j = 0 := by
      simpa [exponentCoordinates_ofCoordinates] using hzero j hj
    simp [Pi.smul_apply, smul_eq_mul, hvj]

private theorem small_mainCost_nat (J : MixedSmallCostControl S)
    (T : OrderedMixedTree S) (g : Fin (T.eventCount + 1)) :
    ∃ z : ℕ, mixedMainCost T.cost 0 g = (z : ℝ) / (mixedRateDenominator S : ℝ) := by
  have hq : (0 : ℝ) < (mixedRateDenominator S : ℝ) := by
    exact_mod_cast J.denominator_positive
  obtain ⟨z, hz⟩ := (J.lattice T g).1
  have hmain : mixedMainCost T.cost 0 g = ((T.cost g).1 : ℝ) := by
    simp [mixedMainCost]
  have hR : ((T.cost g).1 : ℝ) = (z : ℝ) / (mixedRateDenominator S : ℝ) := by
    rw [hz]
    simp
  have hnn : 0 ≤ mixedMainCost T.cost 0 g := J.main_nonnegative T g
  have hz0 : (0 : ℝ) ≤ (z : ℝ) := by
    have hmul := mul_nonneg hnn hq.le
    rw [hmain, hR, div_mul_cancel₀ _ hq.ne'] at hmul
    exact hmul
  have hz_int : 0 ≤ z := by exact_mod_cast hz0
  have hz_nat : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hz_int)
  refine ⟨z.toNat, ?_⟩
  rw [hmain, hR, ← hz_nat]

private theorem small_charge_le_finite (J : MixedSmallCostControl S) (N : ℝ) :
    {ν : ℝ | (∃ T : OrderedMixedTree S, ν ∈ mixedMainCharges T.cost 0) ∧ ν ≤ N}.Finite := by
  have hq : (0 : ℝ) < (mixedRateDenominator S : ℝ) := by
    exact_mod_cast J.denominator_positive
  refine (Finset.finite_toSet ((Finset.range (⌊(mixedRateDenominator S : ℝ) * N⌋₊ + 1)).image
    (fun k : ℕ => (k : ℝ) / (mixedRateDenominator S : ℝ)))).subset ?_
  rintro ν ⟨⟨T, hT⟩, hνN⟩
  have hmain : ∃ j : Fin (T.eventCount + 1), mixedMainCost T.cost 0 j = ν := by
    simpa [mixedMainCharges] using hT
  obtain ⟨j, hj⟩ := hmain
  obtain ⟨k, hk⟩ := small_mainCost_nat J T j
  have hν : ν = (k : ℝ) / (mixedRateDenominator S : ℝ) := hj.symm.trans hk
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨k, Finset.mem_range.mpr ?_, hν.symm⟩
  have hmul : (k : ℝ) ≤ (mixedRateDenominator S : ℝ) * N := by
    rw [hν] at hνN
    have hmul' := (div_le_iff₀ hq).mp hνN
    rwa [mul_comm] at hmul'
  exact Nat.lt_succ_of_le (Nat.le_floor hmul)

/-- A tree slope lies on the same denominator lattice as its intercept. -/
private theorem small_slope_real (J : MixedSmallCostControl S)
    (T : OrderedMixedTree S) (g : Fin (T.eventCount + 1)) :
    ∃ t : ℤ, ((T.cost g).2 : ℝ) = (t : ℝ) / (mixedRateDenominator S : ℝ) := by
  obtain ⟨t, ht⟩ := (J.lattice T g).2
  refine ⟨t, ?_⟩
  rw [ht]
  simp

/-- The lattice numerator of a slope is at least the negative-slope bound. -/
private theorem small_slope_num_ge (J : MixedSmallCostControl S)
    (T : OrderedMixedTree S) (g : Fin (T.eventCount + 1)) (t : ℤ)
    (ht : ((T.cost g).2 : ℝ) = (t : ℝ) / (mixedRateDenominator S : ℝ)) :
    -(mixedNegativeSlopeConstant S * ((T.cost g).1 : ℝ)) *
        (mixedRateDenominator S : ℝ) ≤ (t : ℝ) := by
  have hq : (0 : ℝ) < (mixedRateDenominator S : ℝ) := by
    exact_mod_cast J.denominator_positive
  have hneg := J.negative_slope T g
  rw [ht] at hneg
  exact (le_div_iff₀ hq).mp hneg

/-- Split a slope into the ceiling of its negative-slope bound and a natural excess. -/
private theorem small_slope_excess (J : MixedSmallCostControl S)
    (T : OrderedMixedTree S) (g : Fin (T.eventCount + 1)) :
    ∃ s : ℕ, ((T.cost g).2 : ℝ) =
      ((⌈-(mixedNegativeSlopeConstant S * ((T.cost g).1 : ℝ)) *
          (mixedRateDenominator S : ℝ)⌉ : ℤ) : ℝ) /
        (mixedRateDenominator S : ℝ) +
      (s : ℝ) / (mixedRateDenominator S : ℝ) := by
  obtain ⟨t, ht⟩ := small_slope_real J T g
  have hge := small_slope_num_ge J T g t ht
  have hceil : ⌈-(mixedNegativeSlopeConstant S * ((T.cost g).1 : ℝ)) *
      (mixedRateDenominator S : ℝ)⌉ ≤ t :=
    (Int.ceil_le).mpr hge
  have hsub : 0 ≤ t - ⌈-(mixedNegativeSlopeConstant S * ((T.cost g).1 : ℝ)) *
      (mixedRateDenominator S : ℝ)⌉ :=
    sub_nonneg.mpr hceil
  refine ⟨(t - ⌈-(mixedNegativeSlopeConstant S * ((T.cost g).1 : ℝ)) *
      (mixedRateDenominator S : ℝ)⌉).toNat, ?_⟩
  have hnat : (((t - ⌈-(mixedNegativeSlopeConstant S * ((T.cost g).1 : ℝ)) *
      (mixedRateDenominator S : ℝ)⌉).toNat : ℕ) : ℝ) =
      ((t - ⌈-(mixedNegativeSlopeConstant S * ((T.cost g).1 : ℝ)) *
        (mixedRateDenominator S : ℝ)⌉ : ℤ) : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hsub)
  rw [ht]
  have hsplit : (t : ℝ) =
      ((⌈-(mixedNegativeSlopeConstant S * ((T.cost g).1 : ℝ)) *
          (mixedRateDenominator S : ℝ)⌉ : ℤ) : ℝ) +
      (((t - ⌈-(mixedNegativeSlopeConstant S * ((T.cost g).1 : ℝ)) *
          (mixedRateDenominator S : ℝ)⌉).toNat : ℕ) : ℝ) := by
    rw [hnat, Int.cast_sub]
    ring
  rw [hsplit, add_div]

/-- The flag row of a leading clock node is lexicographically positive. -/
private theorem small_lead_row_exponent_pos
    (A : PrimitiveFlagMap (.mixed S C) D) (geom : MixedUnbalancedGeometry A 0) (j : Fin 2) :
    0 < exponentOfCoordinates m (F.coefficient (geom.leadingNode j)) :=
  small_dependent_exponent_pos (geom.leading_dependent j)

/-- The flag row of the ratio node is lexicographically positive. -/
private theorem small_ratio_row_exponent_pos
    (A : PrimitiveFlagMap (.mixed S C) D) (geom : MixedUnbalancedGeometry A 0) :
    0 < exponentOfCoordinates m (F.coefficient geom.ratioNode) :=
  small_dependent_exponent_pos geom.ratio_dependent

/-- One lattice step of a primary coefficient is lexicographically positive. -/
private theorem small_primary_generator_pos (J : MixedSmallCostControl S)
    (A : PrimitiveFlagMap (.mixed S C) D) (geom : MixedUnbalancedGeometry A 0) (j : Fin 2) :
    0 < exponentOfCoordinates m
      ((1 / (mixedRateDenominator S : ℝ)) • (A.primary (geom.primaryIndex j)).coefficient) := by
  have hden : (0 : ℝ) < (mixedRateDenominator S : ℝ) := by
    exact_mod_cast J.denominator_positive
  exact small_pos_smul_exponent_pos (one_div_pos.mpr hden)
    (small_exponentOfCoordinates_pos_of_first_positive _
      (geom.leadingNode j) (geom.leading_pos j) (geom.leading_before j))

/-- The joint clock-correction monoid is prefix left finite. -/
private theorem small_twoClock_closure_prefixLeftFinite
    (A : PrimitiveFlagMap (.mixed S C) D) (geom : MixedUnbalancedGeometry A 0) :
    let rL := geom.primaryIndex 0
    let rW := geom.primaryIndex 1
    let gL := exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rL))))
    let gW := exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rW))))
    let EL := smallCorrectionAlphabet gL
      (formalClock D (ClockExpression.primary (primary := A.primary) rL))
    let EW := smallCorrectionAlphabet gW
      (formalClock D (ClockExpression.primary (primary := A.primary) rW))
    Hilbert16.Retest.PrefixLeftFinite
      (AddSubmonoid.closure (EL ∪ EW) : Set (Hilbert16.Retest.FlagExponent m)) := by
  intro rL rW gL gW EL EW
  have hL := small_clockCorrection_data gL
    (formalClock D (ClockExpression.primary (primary := A.primary) rL))
    (small_primaryClock_support_lower A.primary rL)
  have hW := small_clockCorrection_data gW
    (formalClock D (ClockExpression.primary (primary := A.primary) rW))
    (small_primaryClock_support_lower A.primary rW)
  have hunion : Hilbert16.Retest.PrefixLeftFinite (EL ∪ EW) :=
    Hilbert16.Retest.PrefixLeftFinite.union hL.1 hW.1
  have hpos : ∀ a ∈ EL ∪ EW, 0 < a := by
    intro a ha
    rcases ha with ha | ha
    · exact hL.2.1 a ha
    · exact hW.2.1 a ha
  exact Hilbert16.Retest.PrefixLeftFinite.addSubmonoid_closure hunion hpos

/-- A natural ray translated by a prefix-left-finite set stays prefix left finite. -/
private theorem small_ray_add_prefixLeftFinite
    {g : Hilbert16.Retest.FlagExponent m} (hg : 0 < g)
    {E : Set (Hilbert16.Retest.FlagExponent m)}
    (hE : Hilbert16.Retest.PrefixLeftFinite E) :
    Hilbert16.Retest.PrefixLeftFinite ({x | ∃ n : ℕ, x = n • g} + E) :=
  Hilbert16.Retest.PrefixLeftFinite.add (small_ray_prefixLeftFinite hg) hE

/-- A fixed translate of a prefix-left-finite set stays prefix left finite. -/
private theorem small_singleton_add_prefixLeftFinite
    (c : Hilbert16.Retest.FlagExponent m) {E : Set (Hilbert16.Retest.FlagExponent m)}
    (hE : Hilbert16.Retest.PrefixLeftFinite E) :
    Hilbert16.Retest.PrefixLeftFinite (({c} : Set (Hilbert16.Retest.FlagExponent m)) + E) :=
  Hilbert16.Retest.PrefixLeftFinite.add
    (Hilbert16.Retest.PrefixLeftFinite.of_finite (Set.finite_singleton c)) hE

/-- A charge `z / den` is `z` lattice steps of the primary row. -/
private theorem small_charge_exponent (v : Space m) (z : ℕ) :
    exponentOfCoordinates m (((z : ℝ) / (mixedRateDenominator S : ℝ)) • v) =
      z • exponentOfCoordinates m ((1 / (mixedRateDenominator S : ℝ)) • v) := by
  have hsmul : ((z : ℝ) / (mixedRateDenominator S : ℝ)) • v =
      (z : ℝ) • ((1 / (mixedRateDenominator S : ℝ)) • v) := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsmul, small_exponentOfCoordinates_nsmul]

/-- A slope `t₀ / den + s / den` splits into a fixed step and `s` lattice steps. -/
private theorem small_scalar_excess_exponent (v : Space m) (t0 : ℤ) (s : ℕ) :
    exponentOfCoordinates m
        ((((t0 : ℤ) : ℝ) / (mixedRateDenominator S : ℝ) +
            (s : ℝ) / (mixedRateDenominator S : ℝ)) • v) =
      exponentOfCoordinates m ((((t0 : ℤ) : ℝ) / (mixedRateDenominator S : ℝ)) • v) +
        s • exponentOfCoordinates m ((1 / (mixedRateDenominator S : ℝ)) • v) := by
  have hsmul :
      ((((t0 : ℤ) : ℝ) / (mixedRateDenominator S : ℝ) +
          (s : ℝ) / (mixedRateDenominator S : ℝ)) • v) =
        (((t0 : ℤ) : ℝ) / (mixedRateDenominator S : ℝ)) • v +
          (s : ℝ) • ((1 / (mixedRateDenominator S : ℝ)) • v) := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsmul, small_exponentOfCoordinates_add, small_exponentOfCoordinates_nsmul]

/-- The width net `e_min + u` contributes `u` positive ratio-row steps. -/
private theorem small_net_ratio_excess
    (A : PrimitiveFlagMap (.mixed S C) D) (geom : MixedUnbalancedGeometry A 0)
    (nL emin : ℤ) (u : ℕ) :
    nL • exponentOfCoordinates m
        (-(F.coefficient (smallPrimaryLead (A.primary (geom.primaryIndex 0))))) +
      (emin + (u : ℤ)) • exponentOfCoordinates m
        (-(F.coefficient (smallPrimaryLead (A.primary (geom.primaryIndex 1))))) =
      (-(nL + (emin + (u : ℤ)))) •
          exponentOfCoordinates m (F.coefficient (geom.leadingNode 0)) +
        emin • exponentOfCoordinates m (F.coefficient geom.ratioNode) +
        u • exponentOfCoordinates m (F.coefficient geom.ratioNode) := by
  have htie := small_geom_net_tie A geom nL (emin + (u : ℤ))
  rw [htie]
  have hsplit :
      (emin + (u : ℤ)) • exponentOfCoordinates m (F.coefficient geom.ratioNode) =
        emin • exponentOfCoordinates m (F.coefficient geom.ratioNode) +
          u • exponentOfCoordinates m (F.coefficient geom.ratioNode) := by
    rw [add_zsmul, natCast_zsmul]
  rw [hsplit, add_assoc]

/-- The slope-zero head is a charge core plus one step along each positive ray. -/
private theorem small_slopeZero_head_split
    (A : PrimitiveFlagMap (.mixed S C) D) (geom : MixedUnbalancedGeometry A 0)
    (z : ℕ) (t0 : ℤ) (s u : ℕ) (nL emin : ℤ) :
    let cL := (A.primary (geom.primaryIndex 0)).coefficient
    let cW := (A.primary (geom.primaryIndex 1)).coefficient
    let gL := exponentOfCoordinates m
      (-(F.coefficient (smallPrimaryLead (A.primary (geom.primaryIndex 0)))))
    let gW := exponentOfCoordinates m
      (-(F.coefficient (smallPrimaryLead (A.primary (geom.primaryIndex 1)))))
    exponentOfCoordinates m (((z : ℝ) / (mixedRateDenominator S : ℝ)) • cL) +
        exponentOfCoordinates m
          (((((t0 : ℤ) : ℝ) / (mixedRateDenominator S : ℝ) +
              (s : ℝ) / (mixedRateDenominator S : ℝ)) • cW)) +
        nL • gL + (emin + (u : ℤ)) • gW =
      (z • exponentOfCoordinates m ((1 / (mixedRateDenominator S : ℝ)) • cL) +
          exponentOfCoordinates m
            ((((t0 : ℤ) : ℝ) / (mixedRateDenominator S : ℝ)) • cW) +
          (-(nL + (emin + (u : ℤ)))) •
            exponentOfCoordinates m (F.coefficient (geom.leadingNode 0)) +
          emin • exponentOfCoordinates m (F.coefficient geom.ratioNode)) +
        s • exponentOfCoordinates m ((1 / (mixedRateDenominator S : ℝ)) • cW) +
        u • exponentOfCoordinates m (F.coefficient geom.ratioNode) := by
  intro cL cW gL gW
  have hC := small_charge_exponent (S := S) cL z
  have hS := small_scalar_excess_exponent (S := S) cW t0 s
  have hN := small_net_ratio_excess A geom nL emin u
  rw [hC, hS, add_assoc, hN]
  abel

/-- A slope-zero monomial with lattice rates lies in one core translate of the two rays. -/
private theorem small_slopeZero_support_in_rays
    (A : PrimitiveFlagMap (.mixed S C) D) (geom : MixedUnbalancedGeometry A 0)
    (μ : MixedMonomial) (hslope : μ.slope = 0) (z : ℕ) (t0 : ℤ) (s u : ℕ)
    (nL emin : ℤ)
    (hν : μ.rate 0 = (z : ℝ) / (mixedRateDenominator S : ℝ))
    (hB : μ.rate 1 = (((t0 : ℤ) : ℝ) / (mixedRateDenominator S : ℝ) +
      (s : ℝ) / (mixedRateDenominator S : ℝ)))
    (hNL : smallNetL μ = nL) (hNW : smallNetW μ = emin + (u : ℤ)) :
    let rL := geom.primaryIndex 0
    let rW := geom.primaryIndex 1
    let gS := exponentOfCoordinates m ((1 / (mixedRateDenominator S : ℝ)) •
      (A.primary rW).coefficient)
    let gR := exponentOfCoordinates m (F.coefficient geom.ratioNode)
    let EL := smallCorrectionAlphabet
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rL)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rL))
    let EW := smallCorrectionAlphabet
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rW)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rW))
    let core :=
      z • exponentOfCoordinates m ((1 / (mixedRateDenominator S : ℝ)) •
          (A.primary rL).coefficient) +
        exponentOfCoordinates m ((((t0 : ℤ) : ℝ) / (mixedRateDenominator S : ℝ)) •
          (A.primary rW).coefficient) +
        (-(nL + (emin + (u : ℤ)))) •
          exponentOfCoordinates m (F.coefficient (geom.leadingNode 0)) +
        emin • gR
    Function.support (mixedMonomialArray A μ).coeff ⊆
      ({core + s • gS + u • gR} : Set (Hilbert16.Retest.FlagExponent m)) +
        (AddSubmonoid.closure (EL ∪ EW) : Set (Hilbert16.Retest.FlagExponent m)) := by
  intro rL rW gS gR EL EW core
  let gL := exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rL))))
  let gW := exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rW))))
  let head := exponentOfCoordinates m (μ.rate 0 • (A.primary rL).coefficient) +
    exponentOfCoordinates m (μ.rate 1 • (A.primary rW).coefficient) +
    smallNetL μ • gL + smallNetW μ • gW
  have hsup : Function.support (mixedMonomialArray A μ).coeff ⊆
      ({head} : Set (Hilbert16.Retest.FlagExponent m)) +
        (AddSubmonoid.closure (EL ∪ EW) : Set (Hilbert16.Retest.FlagExponent m)) := by
    simpa [rL, rW, gL, gW, EL, EW, head] using small_slopeZero_array_support A geom μ hslope
  have hhead : head = core + s • gS + u • gR := by
    dsimp [head, core, gS, gR]
    rw [hν, hB, hNL, hNW]
    exact small_slopeZero_head_split (S := S) A geom z t0 s u nL emin
  intro e he
  obtain ⟨p, hp, c, hc, hse⟩ := hsup he
  have hp' : p = head := Set.mem_singleton_iff.mp hp
  refine ⟨core + s • gS + u • gR, Set.mem_singleton _, c, hc, ?_⟩
  exact ((congrArg (fun t => t + c) (hp'.trans hhead)).symm).trans hse

/-- One core-and-ray point sits in the sum of the two rays and the correction monoid. -/
private theorem small_core_into_ray_sum
    (core gS gR : Hilbert16.Retest.FlagExponent m) (s u : ℕ)
    (E : Set (Hilbert16.Retest.FlagExponent m)) :
    ({core + s • gS + u • gR} : Set (Hilbert16.Retest.FlagExponent m)) +
        (AddSubmonoid.closure E : Set (Hilbert16.Retest.FlagExponent m)) ⊆
      ({core} : Set (Hilbert16.Retest.FlagExponent m)) +
        ({x | ∃ n : ℕ, x = n • gS} +
          ({x | ∃ n : ℕ, x = n • gR} +
            (AddSubmonoid.closure E : Set (Hilbert16.Retest.FlagExponent m)))) := by
  intro e he
  obtain ⟨p, hp, c, hc, hse⟩ := he
  have hp' : p = core + s • gS + u • gR := Set.mem_singleton_iff.mp hp
  refine ⟨core, Set.mem_singleton _, s • gS + (u • gR + c), ?_, ?_⟩
  · refine ⟨s • gS, ⟨s, rfl⟩, u • gR + c, ?_, rfl⟩
    exact ⟨u • gR, ⟨u, rfl⟩, c, hc, rfl⟩
  · have hsum : core + (s • gS + (u • gR + c)) = p + c := by
      rw [hp']
      abel
    exact hsum.trans hse

/-- A fixed core plus the two positive rays and the clock corrections is prefix left finite. -/
private theorem small_core_ray_prefixLeftFinite (J : MixedSmallCostControl S)
    (A : PrimitiveFlagMap (.mixed S C) D) (geom : MixedUnbalancedGeometry A 0)
    (core : Hilbert16.Retest.FlagExponent m) :
    let rL := geom.primaryIndex 0
    let rW := geom.primaryIndex 1
    let gS := exponentOfCoordinates m ((1 / (mixedRateDenominator S : ℝ)) •
      (A.primary rW).coefficient)
    let gR := exponentOfCoordinates m (F.coefficient geom.ratioNode)
    let EL := smallCorrectionAlphabet
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rL)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rL))
    let EW := smallCorrectionAlphabet
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rW)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rW))
    Hilbert16.Retest.PrefixLeftFinite
      (({core} : Set (Hilbert16.Retest.FlagExponent m)) +
        ({x | ∃ n : ℕ, x = n • gS} +
          ({x | ∃ n : ℕ, x = n • gR} +
            (AddSubmonoid.closure (EL ∪ EW) : Set (Hilbert16.Retest.FlagExponent m))))) := by
  intro rL rW gS gR EL EW
  have hgS : 0 < gS := by
    simpa [gS, rW] using small_primary_generator_pos J A geom 1
  have hgR : 0 < gR := by
    simpa [gR] using small_ratio_row_exponent_pos A geom
  have hE : Hilbert16.Retest.PrefixLeftFinite
      (AddSubmonoid.closure (EL ∪ EW) : Set (Hilbert16.Retest.FlagExponent m)) := by
    simpa [EL, EW, rL, rW] using small_twoClock_closure_prefixLeftFinite A geom
  exact small_singleton_add_prefixLeftFinite core
    (small_ray_add_prefixLeftFinite hgS (small_ray_add_prefixLeftFinite hgR hE))

/-- A finite family of cores, each plus the two rays and the corrections, is prefix left finite. -/
private theorem small_finite_cores_prefixLeftFinite (J : MixedSmallCostControl S)
    (A : PrimitiveFlagMap (.mixed S C) D) (geom : MixedUnbalancedGeometry A 0)
    {ι : Type*} {s : Set ι} (hs : s.Finite)
    (core : ι → Hilbert16.Retest.FlagExponent m) :
    let rL := geom.primaryIndex 0
    let rW := geom.primaryIndex 1
    let gS := exponentOfCoordinates m ((1 / (mixedRateDenominator S : ℝ)) •
      (A.primary rW).coefficient)
    let gR := exponentOfCoordinates m (F.coefficient geom.ratioNode)
    let EL := smallCorrectionAlphabet
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rL)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rL))
    let EW := smallCorrectionAlphabet
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rW)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rW))
    Hilbert16.Retest.PrefixLeftFinite
      (⋃ i ∈ s, ({core i} : Set (Hilbert16.Retest.FlagExponent m)) +
        ({x | ∃ n : ℕ, x = n • gS} +
          ({x | ∃ n : ℕ, x = n • gR} +
            (AddSubmonoid.closure (EL ∪ EW) : Set (Hilbert16.Retest.FlagExponent m))))) := by
  intro rL rW gS gR EL EW
  refine Hilbert16.Retest.PrefixLeftFinite.biUnion hs ?_
  intro i _
  simpa [rL, rW, gS, gR, EL, EW] using small_core_ray_prefixLeftFinite J A geom (core i)

/-- A slope-zero monomial whose clock sum is `l'` sits on the core of that `l'`. -/
private theorem small_slopeZero_support_at_clockSum
    (A : PrimitiveFlagMap (.mixed S C) D) (geom : MixedUnbalancedGeometry A 0)
    (μ : MixedMonomial) (hslope : μ.slope = 0) (z : ℕ) (t0 : ℤ) (s u : ℕ)
    (l' emin : ℤ)
    (hν : μ.rate 0 = (z : ℝ) / (mixedRateDenominator S : ℝ))
    (hB : μ.rate 1 = (((t0 : ℤ) : ℝ) / (mixedRateDenominator S : ℝ) +
      (s : ℝ) / (mixedRateDenominator S : ℝ)))
    (hsum : smallNetL μ + smallNetW μ = l')
    (hNW : smallNetW μ = emin + (u : ℤ)) :
    let rL := geom.primaryIndex 0
    let rW := geom.primaryIndex 1
    let gS := exponentOfCoordinates m ((1 / (mixedRateDenominator S : ℝ)) •
      (A.primary rW).coefficient)
    let gR := exponentOfCoordinates m (F.coefficient geom.ratioNode)
    let EL := smallCorrectionAlphabet
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rL)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rL))
    let EW := smallCorrectionAlphabet
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rW)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rW))
    let core :=
      z • exponentOfCoordinates m ((1 / (mixedRateDenominator S : ℝ)) •
          (A.primary rL).coefficient) +
        exponentOfCoordinates m ((((t0 : ℤ) : ℝ) / (mixedRateDenominator S : ℝ)) •
          (A.primary rW).coefficient) +
        (-l') • exponentOfCoordinates m (F.coefficient (geom.leadingNode 0)) +
        emin • gR
    Function.support (mixedMonomialArray A μ).coeff ⊆
      ({core} : Set (Hilbert16.Retest.FlagExponent m)) +
        ({x | ∃ n : ℕ, x = n • gS} +
          ({x | ∃ n : ℕ, x = n • gR} +
            (AddSubmonoid.closure (EL ∪ EW) : Set (Hilbert16.Retest.FlagExponent m)))) := by
  intro rL rW gS gR EL EW core
  let nL : ℤ := l' - emin - (u : ℤ)
  have hNL : smallNetL μ = nL := by
    have hsum' : smallNetL μ + (emin + (u : ℤ)) = l' := by simpa [hNW] using hsum
    calc
      smallNetL μ = smallNetL μ + (emin + (u : ℤ)) - (emin + (u : ℤ)) := by ring
      _ = l' - (emin + (u : ℤ)) := by rw [hsum']
      _ = nL := by
        dsimp [nL]
        ring
  have hcancel : nL + (emin + (u : ℤ)) = l' := by
    dsimp [nL]
    ring
  let coreDep :=
    z • exponentOfCoordinates m ((1 / (mixedRateDenominator S : ℝ)) •
        (A.primary rL).coefficient) +
      exponentOfCoordinates m ((((t0 : ℤ) : ℝ) / (mixedRateDenominator S : ℝ)) •
        (A.primary rW).coefficient) +
      (-(nL + (emin + (u : ℤ)))) •
        exponentOfCoordinates m (F.coefficient (geom.leadingNode 0)) +
      emin • gR
  have hcore : coreDep = core := by
    dsimp [coreDep, core]
    rw [hcancel]
  have hsup : Function.support (mixedMonomialArray A μ).coeff ⊆
      ({coreDep + s • gS + u • gR} : Set (Hilbert16.Retest.FlagExponent m)) +
        (AddSubmonoid.closure (EL ∪ EW) : Set (Hilbert16.Retest.FlagExponent m)) := by
    simpa [rL, rW, gS, gR, EL, EW, nL, coreDep] using
      small_slopeZero_support_in_rays A geom μ hslope z t0 s u nL emin hν hB hNL hNW
  have hsup' : Function.support (mixedMonomialArray A μ).coeff ⊆
      ({core + s • gS + u • gR} : Set (Hilbert16.Retest.FlagExponent m)) +
        (AddSubmonoid.closure (EL ∪ EW) : Set (Hilbert16.Retest.FlagExponent m)) := by
    simpa [hcore] using hsup
  exact Set.Subset.trans hsup' (small_core_into_ray_sum core gS gR s u (EL ∪ EW))

/-- At a fixed charge, the cores of an integer clock-sum interval stay prefix left finite. -/
private theorem small_clockBox_prefixLeftFinite (J : MixedSmallCostControl S)
    (A : PrimitiveFlagMap (.mixed S C) D) (geom : MixedUnbalancedGeometry A 0)
    (z : ℕ) (t0 emin lo hi : ℤ) :
    let rL := geom.primaryIndex 0
    let rW := geom.primaryIndex 1
    let gS := exponentOfCoordinates m ((1 / (mixedRateDenominator S : ℝ)) •
      (A.primary rW).coefficient)
    let gR := exponentOfCoordinates m (F.coefficient geom.ratioNode)
    let EL := smallCorrectionAlphabet
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rL)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rL))
    let EW := smallCorrectionAlphabet
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rW)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rW))
    let core : ℤ → Hilbert16.Retest.FlagExponent m := fun l' =>
      z • exponentOfCoordinates m ((1 / (mixedRateDenominator S : ℝ)) •
          (A.primary rL).coefficient) +
        exponentOfCoordinates m ((((t0 : ℤ) : ℝ) / (mixedRateDenominator S : ℝ)) •
          (A.primary rW).coefficient) +
        (-l') • exponentOfCoordinates m (F.coefficient (geom.leadingNode 0)) +
        emin • gR
    Hilbert16.Retest.PrefixLeftFinite
      (⋃ l' ∈ Set.Icc lo hi, ({core l'} : Set (Hilbert16.Retest.FlagExponent m)) +
        ({x | ∃ n : ℕ, x = n • gS} +
          ({x | ∃ n : ℕ, x = n • gR} +
            (AddSubmonoid.closure (EL ∪ EW) : Set (Hilbert16.Retest.FlagExponent m))))) := by
  intro rL rW gS gR EL EW core
  simpa [rL, rW, gS, gR, EL, EW, core] using
    small_finite_cores_prefixLeftFinite J A geom (Set.finite_Icc lo hi) core

/-- One lattice monomial with clock sum in the box sits in that box of cores. -/
private theorem small_slopeZero_support_in_clockBox
    (A : PrimitiveFlagMap (.mixed S C) D) (geom : MixedUnbalancedGeometry A 0)
    (μ : MixedMonomial) (hslope : μ.slope = 0) (z : ℕ) (t0 : ℤ) (s u : ℕ)
    (l' emin lo hi : ℤ)
    (hν : μ.rate 0 = (z : ℝ) / (mixedRateDenominator S : ℝ))
    (hB : μ.rate 1 = (((t0 : ℤ) : ℝ) / (mixedRateDenominator S : ℝ) +
      (s : ℝ) / (mixedRateDenominator S : ℝ)))
    (hsum : smallNetL μ + smallNetW μ = l')
    (hNW : smallNetW μ = emin + (u : ℤ))
    (hl' : lo ≤ l' ∧ l' ≤ hi) :
    let rL := geom.primaryIndex 0
    let rW := geom.primaryIndex 1
    let gS := exponentOfCoordinates m ((1 / (mixedRateDenominator S : ℝ)) •
      (A.primary rW).coefficient)
    let gR := exponentOfCoordinates m (F.coefficient geom.ratioNode)
    let EL := smallCorrectionAlphabet
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rL)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rL))
    let EW := smallCorrectionAlphabet
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rW)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rW))
    let core : ℤ → Hilbert16.Retest.FlagExponent m := fun l'' =>
      z • exponentOfCoordinates m ((1 / (mixedRateDenominator S : ℝ)) •
          (A.primary rL).coefficient) +
        exponentOfCoordinates m ((((t0 : ℤ) : ℝ) / (mixedRateDenominator S : ℝ)) •
          (A.primary rW).coefficient) +
        (-l'') • exponentOfCoordinates m (F.coefficient (geom.leadingNode 0)) +
        emin • gR
    Function.support (mixedMonomialArray A μ).coeff ⊆
      ⋃ l'' ∈ Set.Icc lo hi, ({core l''} : Set (Hilbert16.Retest.FlagExponent m)) +
        ({x | ∃ n : ℕ, x = n • gS} +
          ({x | ∃ n : ℕ, x = n • gR} +
            (AddSubmonoid.closure (EL ∪ EW) : Set (Hilbert16.Retest.FlagExponent m)))) := by
  intro rL rW gS gR EL EW core
  intro e he
  have hone : e ∈ ({core l'} : Set (Hilbert16.Retest.FlagExponent m)) +
      ({x | ∃ n : ℕ, x = n • gS} +
        ({x | ∃ n : ℕ, x = n • gR} +
          (AddSubmonoid.closure (EL ∪ EW) : Set (Hilbert16.Retest.FlagExponent m)))) := by
    have hsub := small_slopeZero_support_at_clockSum A geom μ hslope z t0 s u l' emin
      hν hB hsum hNW
    simpa [rL, rW, gS, gR, EL, EW, core] using hsub he
  exact Set.mem_iUnion₂.mpr ⟨l', Set.mem_Icc.mpr hl', hone⟩

/-- On and before the slow leading node, a core plus the two rays carries only the charge. -/
private theorem small_fixedCore_ray_coord
    (A : PrimitiveFlagMap (.mixed S C) D) (geom : MixedUnbalancedGeometry A 0)
    (z : ℕ) (t0 emin l' : ℤ) :
    let rL := geom.primaryIndex 0
    let rW := geom.primaryIndex 1
    let gS := exponentOfCoordinates m ((1 / (mixedRateDenominator S : ℝ)) •
      (A.primary rW).coefficient)
    let gR := exponentOfCoordinates m (F.coefficient geom.ratioNode)
    let EL := smallCorrectionAlphabet
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rL)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rL))
    let EW := smallCorrectionAlphabet
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rW)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rW))
    let core :=
      z • exponentOfCoordinates m ((1 / (mixedRateDenominator S : ℝ)) •
          (A.primary rL).coefficient) +
        exponentOfCoordinates m ((((t0 : ℤ) : ℝ) / (mixedRateDenominator S : ℝ)) •
          (A.primary rW).coefficient) +
        (-l') • exponentOfCoordinates m (F.coefficient (geom.leadingNode 0)) +
        emin • gR
    ∀ e, e ∈ ({core} : Set (Hilbert16.Retest.FlagExponent m)) +
        ({x | ∃ n : ℕ, x = n • gS} +
          ({x | ∃ n : ℕ, x = n • gR} +
            (AddSubmonoid.closure (EL ∪ EW) : Set (Hilbert16.Retest.FlagExponent m)))) →
      ∀ t, t ≤ geom.leadingNode 0 →
        exponentCoordinates m e t =
          ((z : ℝ) / (mixedRateDenominator S : ℝ)) * (A.primary rL).coefficient t := by
  intro rL rW gS gR EL EW core
  intro e he t ht
  obtain ⟨p, hp, rest, hrest, hpe⟩ := he
  have hp' : p = core := Set.mem_singleton_iff.mp hp
  obtain ⟨gs, hgs, tail, htail, hre⟩ := hrest
  obtain ⟨nS, hnS⟩ := hgs
  obtain ⟨gr, hgr, c, hc, hte⟩ := htail
  obtain ⟨nR, hnR⟩ := hgr
  have hWc : (A.primary rW).coefficient t = 0 :=
    geom.leading_before 1 t (lt_of_le_of_lt ht geom.dominant_earlier)
  have hFi : F.coefficient (geom.leadingNode 0) t = 0 := F.triangular _ _ ht
  have hFk : F.coefficient geom.ratioNode t = 0 :=
    F.triangular _ _ (le_trans ht (le_of_lt geom.leading_lt_ratio))
  have hgs0 : exponentCoordinates m gs t = 0 := by
    rw [hnS, small_nsmul_coord]
    have hrow : exponentCoordinates m gS t = 0 := by
      dsimp [gS]
      rw [exponentCoordinates_ofCoordinates]
      simp [Pi.smul_apply, smul_eq_mul, hWc]
    simp [hrow]
  have hgr0 : exponentCoordinates m gr t = 0 := by
    rw [hnR, small_nsmul_coord]
    have hrow : exponentCoordinates m gR t = 0 := by
      dsimp [gR]
      rw [exponentCoordinates_ofCoordinates, hFk]
    simp [hrow]
  have hc0 : exponentCoordinates m c t = 0 := by
    have hc' : c ∈ AddSubmonoid.closure
        ((smallCorrectionAlphabet
            (exponentOfCoordinates m
              (-(F.coefficient (smallPrimaryLead (A.primary (geom.primaryIndex 0))))))
            (formalClock D (ClockExpression.primary (primary := A.primary)
              (geom.primaryIndex 0)))) ∪
          (smallCorrectionAlphabet
            (exponentOfCoordinates m
              (-(F.coefficient (smallPrimaryLead (A.primary (geom.primaryIndex 1))))))
            (formalClock D (ClockExpression.primary (primary := A.primary)
              (geom.primaryIndex 1))))) := by
      simpa [EL, EW, rL, rW] using hc
    exact small_geom_closure_coord_vanish A geom ht hc'
  have htail0 : exponentCoordinates m tail t = 0 := by
    have h := small_coord_add gr c t
    rw [(congrFun (congrArg (exponentCoordinates m) hte) t).symm.trans h, hgr0, hc0, add_zero]
  have hrest0 : exponentCoordinates m rest t = 0 := by
    have h := small_coord_add gs tail t
    rw [(congrFun (congrArg (exponentCoordinates m) hre) t).symm.trans h, hgs0, htail0, add_zero]
  let den : ℝ := (mixedRateDenominator S : ℝ)
  let cL := (A.primary rL).coefficient
  let cW := (A.primary rW).coefficient
  let gC := exponentOfCoordinates m ((1 / den) • cL)
  let bW := exponentOfCoordinates m ((((t0 : ℤ) : ℝ) / den) • cW)
  let fL := (-l') • exponentOfCoordinates m (F.coefficient (geom.leadingNode 0))
  let fR := emin • gR
  have hshape : core = ((z • gC + bW) + fL) + fR := by
    dsimp [core, den, cL, cW, gC, bW, fL, fR, gR]
    try rfl
  have hz : exponentCoordinates m (z • gC) t = (z : ℝ) * ((1 / den) * cL t) := by
    rw [small_nsmul_coord]
    dsimp [gC]
    rw [exponentCoordinates_ofCoordinates]
    simp only [Pi.smul_apply, smul_eq_mul]
  have hbW : exponentCoordinates m bW t = 0 := by
    dsimp [bW, cW]
    rw [exponentCoordinates_ofCoordinates]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hWc, mul_zero]
  have hfL : exponentCoordinates m fL t = 0 := by
    rw [small_coord_zsmul]
    have hg := congrFun (exponentCoordinates_ofCoordinates m
      (F.coefficient (geom.leadingNode 0))) t
    rw [hg, hFi, mul_zero]
  have hfR : exponentCoordinates m fR t = 0 := by
    rw [small_coord_zsmul]
    have hrow : exponentCoordinates m gR t = 0 := by
      dsimp [gR]
      rw [exponentCoordinates_ofCoordinates, hFk]
    rw [hrow, mul_zero]
  have hcore : exponentCoordinates m core t = ((z : ℝ) / den) * cL t := by
    rw [hshape]
    calc
      exponentCoordinates m (((z • gC + bW) + fL) + fR) t
          = exponentCoordinates m ((z • gC + bW) + fL) t + exponentCoordinates m fR t :=
            small_coord_add _ _ t
      _ = (exponentCoordinates m (z • gC + bW) t + exponentCoordinates m fL t) +
            exponentCoordinates m fR t := by rw [small_coord_add]
      _ = ((exponentCoordinates m (z • gC) t + exponentCoordinates m bW t) +
            exponentCoordinates m fL t) + exponentCoordinates m fR t := by
            rw [small_coord_add]
      _ = ((z : ℝ) / den) * cL t := by
            rw [hz, hbW, hfL, hfR]
            ring
  have hp0 : exponentCoordinates m p t = ((z : ℝ) / den) * cL t := by
    rw [hp', hcore]
  have hadd := small_coord_add p rest t
  rw [(congrFun (congrArg (exponentCoordinates m) hpe) t).symm.trans hadd, hp0, hrest0, add_zero]

/-- Every exponent in a clock-sum box has coordinate `(z / den) c_L` through the slow node. -/
private theorem small_clockBox_coord
    (A : PrimitiveFlagMap (.mixed S C) D) (geom : MixedUnbalancedGeometry A 0)
    (z : ℕ) (t0 emin lo hi : ℤ) :
    let rL := geom.primaryIndex 0
    let rW := geom.primaryIndex 1
    let gS := exponentOfCoordinates m ((1 / (mixedRateDenominator S : ℝ)) •
      (A.primary rW).coefficient)
    let gR := exponentOfCoordinates m (F.coefficient geom.ratioNode)
    let EL := smallCorrectionAlphabet
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rL)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rL))
    let EW := smallCorrectionAlphabet
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rW)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rW))
    let core : ℤ → Hilbert16.Retest.FlagExponent m := fun l' =>
      z • exponentOfCoordinates m ((1 / (mixedRateDenominator S : ℝ)) •
          (A.primary rL).coefficient) +
        exponentOfCoordinates m ((((t0 : ℤ) : ℝ) / (mixedRateDenominator S : ℝ)) •
          (A.primary rW).coefficient) +
        (-l') • exponentOfCoordinates m (F.coefficient (geom.leadingNode 0)) +
        emin • gR
    let box := ⋃ l' ∈ Set.Icc lo hi,
      ({core l'} : Set (Hilbert16.Retest.FlagExponent m)) +
        ({x | ∃ n : ℕ, x = n • gS} +
          ({x | ∃ n : ℕ, x = n • gR} +
            (AddSubmonoid.closure (EL ∪ EW) : Set (Hilbert16.Retest.FlagExponent m))))
    ∀ e, e ∈ box → ∀ t, t ≤ geom.leadingNode 0 →
      exponentCoordinates m e t =
        ((z : ℝ) / (mixedRateDenominator S : ℝ)) * (A.primary rL).coefficient t := by
  intro rL rW gS gR EL EW core box
  intro e he t ht
  obtain ⟨l', hl', he'⟩ := Set.mem_iUnion₂.mp he
  simpa [rL, rW, gS, gR, EL, EW, core, box] using
    small_fixedCore_ray_coord A geom z t0 emin l' e he' t ht

/-- Clock-sum boxes over every charge, with any integer window, are prefix left finite. -/
private theorem small_chargeBoxes_prefixLeftFinite (J : MixedSmallCostControl S)
    (A : PrimitiveFlagMap (.mixed S C) D) (geom : MixedUnbalancedGeometry A 0)
    (t0 emin lo hi : ℕ → ℤ) :
    let rL := geom.primaryIndex 0
    let rW := geom.primaryIndex 1
    let gS := exponentOfCoordinates m ((1 / (mixedRateDenominator S : ℝ)) •
      (A.primary rW).coefficient)
    let gR := exponentOfCoordinates m (F.coefficient geom.ratioNode)
    let EL := smallCorrectionAlphabet
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rL)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rL))
    let EW := smallCorrectionAlphabet
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rW)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rW))
    let core : ℕ → ℤ → Hilbert16.Retest.FlagExponent m := fun z l' =>
      z • exponentOfCoordinates m ((1 / (mixedRateDenominator S : ℝ)) •
          (A.primary rL).coefficient) +
        exponentOfCoordinates m ((((t0 z : ℤ) : ℝ) / (mixedRateDenominator S : ℝ)) •
          (A.primary rW).coefficient) +
        (-l') • exponentOfCoordinates m (F.coefficient (geom.leadingNode 0)) +
        emin z • gR
    let box : ℕ → Set (Hilbert16.Retest.FlagExponent m) := fun z =>
      ⋃ l' ∈ Set.Icc (lo z) (hi z),
        ({core z l'} : Set (Hilbert16.Retest.FlagExponent m)) +
          ({x | ∃ n : ℕ, x = n • gS} +
            ({x | ∃ n : ℕ, x = n • gR} +
              (AddSubmonoid.closure (EL ∪ EW) : Set (Hilbert16.Retest.FlagExponent m))))
    Hilbert16.Retest.PrefixLeftFinite (⋃ z ∈ (Set.univ : Set ℕ), box z) := by
  intro rL rW gS gR EL EW core box
  let i := geom.leadingNode 0
  let head : ℕ → ℝ := fun z =>
    ((z : ℝ) / (mixedRateDenominator S : ℝ)) * (A.primary rL).coefficient i
  refine small_prefixLeftFinite_chargeSlices i (Set.univ : Set ℕ) head box ?_ ?_ ?_ ?_
  · intro z _
    simpa [rL, rW, gS, gR, EL, EW, core, box] using
      small_clockBox_prefixLeftFinite J A geom z (t0 z) (emin z) (lo z) (hi z)
  · intro z _ e he
    constructor
    · intro j hj
      have hj0 : j < geom.leadingNode 0 := by simpa [i] using hj
      have hco : exponentCoordinates m e j =
          ((z : ℝ) / (mixedRateDenominator S : ℝ)) * (A.primary rL).coefficient j := by
        simpa [rL, rW, gS, gR, EL, EW, core, box] using
          small_clockBox_coord A geom z (t0 z) (emin z) (lo z) (hi z) e he j (le_of_lt hj0)
      have hbefore : (A.primary rL).coefficient j = 0 := by
        simpa [rL] using geom.leading_before 0 j hj0
      rw [hco, hbefore, mul_zero]
    · have hit : i ≤ geom.leadingNode 0 := by simp [i]
      have hco : exponentCoordinates m e i =
          ((z : ℝ) / (mixedRateDenominator S : ℝ)) * (A.primary rL).coefficient i := by
        simpa [rL, rW, gS, gR, EL, EW, core, box] using
          small_clockBox_coord A geom z (t0 z) (emin z) (lo z) (hi z) e he i hit
      simpa [head] using hco
  · intro M
    let den : ℝ := (mixedRateDenominator S : ℝ)
    let c := (A.primary rL).coefficient i
    have hc : 0 < c := by simpa [c, rL, i] using geom.leading_pos 0
    have hq : 0 < den := by
      have hden : (0 : ℝ) < (mixedRateDenominator S : ℝ) := by
        exact_mod_cast J.denominator_positive
      simpa [den] using hden
    refine (Finset.finite_toSet ((Finset.range (⌊(M * den) / c⌋₊ + 1)).image head)).subset ?_
    intro x hx
    obtain ⟨hxM, hex⟩ := hx
    obtain ⟨z, hz⟩ := hex
    obtain ⟨_, hz⟩ := hz
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨z, Finset.mem_range.mpr ?_, hz⟩
    have hle : ((z : ℝ) / den) * c ≤ M := by
      have hhead : head z ≤ M := le_of_eq_of_le hz hxM
      simpa [head, den, c] using hhead
    have hform : ((z : ℝ) / den) * c = ((z : ℝ) * c) / den := by ring
    have hstep1 : (z : ℝ) * c ≤ M * den := (div_le_iff₀ hq).mp (by simpa [hform] using hle)
    have hstep2 : (z : ℝ) ≤ (M * den) / c := (le_div_iff₀ hc).mpr hstep1
    exact Nat.lt_succ_of_le (Nat.le_floor hstep2)
  · intro x
    let den : ℝ := (mixedRateDenominator S : ℝ)
    let c := (A.primary rL).coefficient i
    have hc : c ≠ 0 := by
      have hpos : 0 < c := by simpa [c, rL, i] using geom.leading_pos 0
      exact hpos.ne'
    have hq : den ≠ 0 := by
      have hpos : (0 : ℝ) < (mixedRateDenominator S : ℝ) := by
        exact_mod_cast J.denominator_positive
      have hden : 0 < den := by simpa [den] using hpos
      exact hden.ne'
    have hform (n : ℕ) : head n = ((n : ℝ) * c) / den := by
      dsimp [head, den, c]
      ring
    have hinj : Function.Injective head := by
      intro z1 z2 hz
      have hdiv : ((z1 : ℝ) * c) / den = ((z2 : ℝ) * c) / den := by
        rw [← hform z1, ← hform z2, hz]
      exact Nat.cast_injective (mul_right_cancel₀ hc ((div_left_inj' hq).mp hdiv))
    have hsub : Set.Subsingleton {z : ℕ | z ∈ Set.univ ∧ head z = x} := by
      intro z1 hz1 z2 hz2
      exact hinj (hz1.2.trans hz2.2.symm)
    exact Set.Subsingleton.finite hsub

/-- Shifts of one separated monomial keep the rates and bound the clock sum by `l`. -/
private theorem small_shifted_some_net_bounds
    (w p : ℕ) (ν : mixedTreeChargeSet S (0 : ℝ)) (B : ℚ) (l : ℕ) (e : ℤ) :
    let base := mixedSeparatedMonomial (S := S) (0 : ℝ) (some (ν, B, l, e))
    let μ := smallShiftAll base w p
    μ.slope = 0 ∧ μ.rate 0 = (ν : ℝ) ∧ μ.rate 1 = (B : ℝ) ∧
      smallNetW μ ≤ e ∧ e ≤ smallNetW μ + (w : ℤ) ∧
      smallNetL μ + smallNetW μ ≤ (l : ℤ) ∧
      (l : ℤ) ≤ smallNetL μ + smallNetW μ + 2 * (w : ℤ) := by
  intro base μ
  have hbase : smallNetL base = (l : ℤ) - e ∧ smallNetW base = e ∧ base.slope = 0 ∧
      base.rate 0 = (ν : ℝ) ∧ base.rate 1 = (B : ℝ) := by
    simpa [base] using small_some_base_net ν B l e
  obtain ⟨hbL, hbW, hbS, hb0, hb1⟩ := hbase
  obtain ⟨hLle, hLge, hWle, hWge, hrate, hslope⟩ := smallShiftAll_net base w p
  have hr0 : μ.rate 0 = (ν : ℝ) := (congrFun hrate 0).trans hb0
  have hr1 : μ.rate 1 = (B : ℝ) := (congrFun hrate 1).trans hb1
  have hsumLe : smallNetL μ + smallNetW μ ≤ (l : ℤ) := by
    have hsum : smallNetL μ + smallNetW μ ≤ smallNetL base + smallNetW base :=
      add_le_add hLle hWle
    have hbaseSum : smallNetL base + smallNetW base = (l : ℤ) := by
      rw [hbL, hbW]
      ring
    exact le_of_le_of_eq hsum hbaseSum
  have hsumGe : (l : ℤ) ≤ smallNetL μ + smallNetW μ + 2 * (w : ℤ) := by
    have hbaseSum : smallNetL base + smallNetW base = (l : ℤ) := by
      rw [hbL, hbW]
      ring
    have hsum : smallNetL base + smallNetW base ≤
        smallNetL μ + smallNetW μ + 2 * (w : ℤ) := by
      linarith
    exact le_of_eq_of_le hbaseSum.symm hsum
  exact ⟨hslope.trans hbS, hr0, hr1, hWle.trans (le_of_eq hbW),
    le_of_eq_of_le hbW.symm hWge, hsumLe, hsumGe⟩

/-- A live clock power and a lower bound on `e` put the shifted clock sum in a fixed interval. -/
private theorem small_shifted_some_clock_interval
    (w p : ℕ) (ν : mixedTreeChargeSet S (0 : ℝ)) (B : ℚ) (l : ℕ) (e : ℤ)
    (lMax : ℕ) (emin0 : ℤ) (hl : l ≤ lMax) (he : emin0 ≤ e) :
    let base := mixedSeparatedMonomial (S := S) (0 : ℝ) (some (ν, B, l, e));
    let μ := smallShiftAll base w p;
    let l' := smallNetL μ + smallNetW μ;
    let emin := emin0 - (w : ℤ);
    (-(2 * (w : ℤ)) ≤ l' ∧ l' ≤ (lMax : ℤ) ∧ emin ≤ smallNetW μ ∧
      smallNetW μ = emin + ((smallNetW μ - emin).toNat : ℤ)) := by
  intro base μ l' emin
  have hbounds : μ.slope = 0 ∧ μ.rate 0 = (ν : ℝ) ∧ μ.rate 1 = (B : ℝ) ∧
      smallNetW μ ≤ e ∧ e ≤ smallNetW μ + (w : ℤ) ∧
      smallNetL μ + smallNetW μ ≤ (l : ℤ) ∧
      (l : ℤ) ≤ smallNetL μ + smallNetW μ + 2 * (w : ℤ) := by
    simpa [base, μ] using small_shifted_some_net_bounds w p ν B l e
  obtain ⟨_, _, _, _, hWge, hsumLe, hsumGe⟩ := hbounds
  have hl'hi : l' ≤ (lMax : ℤ) := by
    dsimp [l']
    exact le_trans hsumLe (by exact_mod_cast hl)
  have hl'lo : -(2 * (w : ℤ)) ≤ l' := by
    dsimp [l']
    have hge : (l : ℤ) - 2 * (w : ℤ) ≤ smallNetL μ + smallNetW μ := by
      linarith
    have hl0 : -(2 * (w : ℤ)) ≤ (l : ℤ) - 2 * (w : ℤ) := by
      have hl0' : (0 : ℤ) ≤ (l : ℤ) := by exact_mod_cast (Nat.zero_le l)
      linarith
    exact le_trans hl0 hge
  have hW : emin ≤ smallNetW μ := by
    dsimp [emin]
    linarith
  have hnn : 0 ≤ smallNetW μ - emin := sub_nonneg.mpr hW
  have hback : ((smallNetW μ - emin).toNat : ℤ) = smallNetW μ - emin :=
    Int.toNat_of_nonneg hnn
  refine ⟨hl'lo, hl'hi, hW, ?_⟩
  rw [hback]
  ring

/-- Cancelling the rate denominator does not change the negative-slope ceiling. -/
private theorem small_slope_ceil_of_charge (J : MixedSmallCostControl S) (z : ℕ) (c1 : ℝ)
    (hc1 : c1 = (z : ℝ) / (mixedRateDenominator S : ℝ)) :
    ⌈-(mixedNegativeSlopeConstant S * c1) * (mixedRateDenominator S : ℝ)⌉ =
      ⌈-(mixedNegativeSlopeConstant S * (z : ℝ))⌉ := by
  have hq : (mixedRateDenominator S : ℝ) ≠ 0 := by
    exact_mod_cast J.denominator_positive.ne'
  congr 1
  rw [hc1]
  have hmul : (mixedNegativeSlopeConstant S * ((z : ℝ) / (mixedRateDenominator S : ℝ))) *
      (mixedRateDenominator S : ℝ) = mixedNegativeSlopeConstant S * (z : ℝ) := by
    rw [mul_assoc, div_mul_cancel₀ _ hq]
  calc
    -(mixedNegativeSlopeConstant S * ((z : ℝ) / (mixedRateDenominator S : ℝ))) *
        (mixedRateDenominator S : ℝ)
        = -((mixedNegativeSlopeConstant S * ((z : ℝ) / (mixedRateDenominator S : ℝ))) *
            (mixedRateDenominator S : ℝ)) := by ring
    _ = -(mixedNegativeSlopeConstant S * (z : ℝ)) := by rw [hmul]

/-- A live shifted separated monomial lies in the charge box of its lattice numerator. -/
private theorem small_live_shifted_in_chargeBoxes
    (J : MixedSmallCostControl S)
    (A : PrimitiveFlagMap (.mixed S C) D) (geom : MixedUnbalancedGeometry A 0)
    (w p : ℕ) (ν : mixedTreeChargeSet S (0 : ℝ)) (B : ℚ) (l : ℕ) (e : ℤ)
    (hlive : ∃ T : OrderedMixedTree S, (ν : ℝ) ∈ mixedMainCharges T.cost 0 ∧
      mixedSeparatedCoefficient T.cost 0 (ν : ℝ) B l e ≠ 0) :
    let base := mixedSeparatedMonomial (S := S) (0 : ℝ) (some (ν, B, l, e));
    let μ := smallShiftAll base w p;
    let den : ℝ := (mixedRateDenominator S : ℝ);
    let t0 : ℕ → ℤ := fun z => ⌈-(mixedNegativeSlopeConstant S * (z : ℝ))⌉;
    let lMax : ℕ → ℕ := fun z => ⌊2 * ((z : ℝ) / den) / S.fastLower⌋₊;
    let emin : ℕ → ℤ := fun z => -((lMax z + 1 : ℕ) : ℤ) - (w : ℤ);
    let lo : ℕ → ℤ := fun _ => -(2 * (w : ℤ));
    let hi : ℕ → ℤ := fun z => (lMax z : ℤ);
    let rL := geom.primaryIndex 0;
    let rW := geom.primaryIndex 1;
    let gS := exponentOfCoordinates m ((1 / den) • (A.primary rW).coefficient);
    let gR := exponentOfCoordinates m (F.coefficient geom.ratioNode);
    let EL := smallCorrectionAlphabet
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rL)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rL));
    let EW := smallCorrectionAlphabet
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rW)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rW));
    let core : ℕ → ℤ → Hilbert16.Retest.FlagExponent m := fun z l' =>
      z • exponentOfCoordinates m ((1 / den) • (A.primary rL).coefficient) +
        exponentOfCoordinates m ((((t0 z : ℤ) : ℝ) / den) • (A.primary rW).coefficient) +
        (-l') • exponentOfCoordinates m (F.coefficient (geom.leadingNode 0)) +
        emin z • gR;
    let box : ℕ → Set (Hilbert16.Retest.FlagExponent m) := fun z =>
      ⋃ l' ∈ Set.Icc (lo z) (hi z),
        ({core z l'} : Set (Hilbert16.Retest.FlagExponent m)) +
          ({x | ∃ n : ℕ, x = n • gS} +
            ({x | ∃ n : ℕ, x = n • gR} +
              (AddSubmonoid.closure (EL ∪ EW) : Set (Hilbert16.Retest.FlagExponent m))));
    Function.support (mixedMonomialArray A μ).coeff ⊆ ⋃ z ∈ (Set.univ : Set ℕ), box z := by
  intro base μ den t0 lMax emin lo hi rL rW gS gR EL EW core box
  obtain ⟨T, _, hcoeff⟩ := hlive
  have hliveB := small_live_bounds J T (ν : ℝ) B l e hcoeff
  obtain ⟨j, hj⟩ := hliveB.2.2
  have hmem : j ∈ mixedCollisionCluster T.cost 0 (ν : ℝ) ∧ (T.cost j).2 = B := by
    simpa [mixedSlopeGroup] using hj
  have hmain : mixedMainCost T.cost 0 j = (ν : ℝ) := by
    simpa [mixedCollisionCluster] using hmem.1
  obtain ⟨z, hz⟩ := small_mainCost_nat J T j
  have hνz : (ν : ℝ) = (z : ℝ) / den := by
    rw [← hmain, hz]
  have hcost1 : ((T.cost j).1 : ℝ) = (z : ℝ) / den := by
    have hmain1 : mixedMainCost T.cost 0 j = ((T.cost j).1 : ℝ) := by
      simp [mixedMainCost]
    rw [← hmain1, hmain, hνz]
  obtain ⟨s, hs⟩ := small_slope_excess J T j
  have ht0 : ⌈-(mixedNegativeSlopeConstant S * ((T.cost j).1 : ℝ)) *
      (mixedRateDenominator S : ℝ)⌉ = t0 z := by
    dsimp [t0]
    exact small_slope_ceil_of_charge J z ((T.cost j).1 : ℝ) (by rw [hcost1])
  have hrawNet := small_shifted_some_net_bounds w p ν B l e
  have hnet := by
    dsimp [base, μ] at hrawNet
    exact hrawNet
  obtain ⟨hslope, hr0, hr1, _, _, _, _⟩ := hnet
  have hlMax : l ≤ lMax z := by
    dsimp [lMax]
    rw [← hνz]
    exact hliveB.1
  have hemin0 : -((lMax z + 1 : ℕ) : ℤ) ≤ e := by
    dsimp [lMax]
    rw [← hνz]
    exact hliveB.2.1
  have hrawClock := small_shifted_some_clock_interval w p ν B l e (lMax z)
    (-((lMax z + 1 : ℕ) : ℤ)) hlMax hemin0
  have hclock := by
    dsimp [base, μ] at hrawClock
    exact hrawClock
  have hνμ : μ.rate 0 = (z : ℝ) / (mixedRateDenominator S : ℝ) := by
    rw [hr0, hνz]
  have hBμ : μ.rate 1 = (((t0 z : ℤ) : ℝ) / (mixedRateDenominator S : ℝ) +
      (s : ℝ) / (mixedRateDenominator S : ℝ)) := by
    rw [hr1]
    have hcast : (B : ℝ) = ((T.cost j).2 : ℝ) := by exact_mod_cast hmem.2.symm
    rw [hcast, hs, ht0]
    try rfl
  have hNW : smallNetW μ = emin z + (((smallNetW μ - emin z).toNat : ℕ) : ℤ) := hclock.2.2.2
  have hl' : lo z ≤ smallNetL μ + smallNetW μ ∧ smallNetL μ + smallNetW μ ≤ hi z := by
    dsimp [lo, hi]
    exact ⟨hclock.1, hclock.2.1⟩
  intro e he
  refine Set.mem_iUnion₂.mpr ⟨z, Set.mem_univ z, ?_⟩
  have hsub := small_slopeZero_support_in_clockBox A geom μ hslope z (t0 z) s
    (smallNetW μ - emin z).toNat (smallNetL μ + smallNetW μ) (emin z) (lo z) (hi z)
    hνμ hBμ rfl hNW hl'
  simpa [den, rL, rW, gS, gR, EL, EW, core, box, t0, emin, lo, hi] using hsub he

/-- The free separated term, after shifts, lies in the charge box of numerator zero. -/
private theorem small_none_shifted_in_chargeBoxes
    (J : MixedSmallCostControl S)
    (A : PrimitiveFlagMap (.mixed S C) D) (geom : MixedUnbalancedGeometry A 0)
    (w p : ℕ) :
    let base := mixedSeparatedMonomial (S := S) (0 : ℝ) none;
    let μ := smallShiftAll base w p;
    let den : ℝ := (mixedRateDenominator S : ℝ);
    let t0 : ℕ → ℤ := fun z => ⌈-(mixedNegativeSlopeConstant S * (z : ℝ))⌉;
    let lMax : ℕ → ℕ := fun z => ⌊2 * ((z : ℝ) / den) / S.fastLower⌋₊;
    let emin : ℕ → ℤ := fun z => -((lMax z + 1 : ℕ) : ℤ) - (w : ℤ);
    let lo : ℕ → ℤ := fun _ => -(2 * (w : ℤ));
    let hi : ℕ → ℤ := fun z => (lMax z : ℤ);
    let rL := geom.primaryIndex 0;
    let rW := geom.primaryIndex 1;
    let gS := exponentOfCoordinates m ((1 / den) • (A.primary rW).coefficient);
    let gR := exponentOfCoordinates m (F.coefficient geom.ratioNode);
    let EL := smallCorrectionAlphabet
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rL)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rL));
    let EW := smallCorrectionAlphabet
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rW)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rW));
    let core : ℕ → ℤ → Hilbert16.Retest.FlagExponent m := fun z l' =>
      z • exponentOfCoordinates m ((1 / den) • (A.primary rL).coefficient) +
        exponentOfCoordinates m ((((t0 z : ℤ) : ℝ) / den) • (A.primary rW).coefficient) +
        (-l') • exponentOfCoordinates m (F.coefficient (geom.leadingNode 0)) +
        emin z • gR;
    let box : ℕ → Set (Hilbert16.Retest.FlagExponent m) := fun z =>
      ⋃ l' ∈ Set.Icc (lo z) (hi z),
        ({core z l'} : Set (Hilbert16.Retest.FlagExponent m)) +
          ({x | ∃ n : ℕ, x = n • gS} +
            ({x | ∃ n : ℕ, x = n • gR} +
              (AddSubmonoid.closure (EL ∪ EW) : Set (Hilbert16.Retest.FlagExponent m))));
    Function.support (mixedMonomialArray A μ).coeff ⊆ ⋃ z ∈ (Set.univ : Set ℕ), box z := by
  intro base μ den t0 lMax emin lo hi rL rW gS gR EL EW core box
  have hbase : smallNetL base = 0 ∧ smallNetW base = 0 ∧ base.slope = 0 ∧ base.rate 0 = 0 := by
    simpa [base] using small_none_base_net
  obtain ⟨hbL, hbW, hbS, hb0⟩ := hbase
  obtain ⟨hLle, hLge, hWle, hWge, hrate, hslope⟩ := smallShiftAll_net base w p
  have hsμ : μ.slope = 0 := hslope.trans hbS
  have hr0μ : μ.rate 0 = 0 := (congrFun hrate 0).trans hb0
  have hr1μ : μ.rate 1 = base.rate 1 := congrFun hrate 1
  have hr1b : base.rate 1 = (if S.damped then (1 : ℝ) else 0) := by
    simp [base, mixedSeparatedMonomial]
  have hsumHi : smallNetL μ + smallNetW μ ≤ 0 := by
    have hsum := add_le_add hLle hWle
    rw [hbL, hbW, add_zero] at hsum
    exact hsum
  have hsumLo : -(2 * (w : ℤ)) ≤ smallNetL μ + smallNetW μ := by
    linarith [hLge, hWge, hbL, hbW]
  have hWlo : -(w : ℤ) ≤ smallNetW μ := by
    linarith [hWge, hbW]
  have hfloor : lMax 0 = 0 := by
    dsimp [lMax]
    simp
  have heminLe : emin 0 ≤ smallNetW μ := by
    dsimp [emin]
    rw [hfloor]
    linarith [hWlo]
  have hNW : smallNetW μ = emin 0 + ((smallNetW μ - emin 0).toNat : ℤ) := by
    have hnn : 0 ≤ smallNetW μ - emin 0 := sub_nonneg.mpr heminLe
    rw [Int.toNat_of_nonneg hnn]
    ring
  have hl' : lo 0 ≤ smallNetL μ + smallNetW μ ∧ smallNetL μ + smallNetW μ ≤ hi 0 := by
    dsimp [lo, hi]
    rw [hfloor]
    exact ⟨hsumLo, hsumHi⟩
  have ht0zero : t0 0 = 0 := by
    dsimp [t0]
    simp
  have hq : (mixedRateDenominator S : ℝ) ≠ 0 := by
    exact_mod_cast J.denominator_positive.ne'
  let s : ℕ := if S.damped then mixedRateDenominator S else 0
  have hνμ : μ.rate 0 = ((0 : ℕ) : ℝ) / (mixedRateDenominator S : ℝ) := by
    rw [hr0μ, Nat.cast_zero, zero_div]
  have hBμ : μ.rate 1 = (((t0 0 : ℤ) : ℝ) / (mixedRateDenominator S : ℝ) +
      (s : ℝ) / (mixedRateDenominator S : ℝ)) := by
    rw [hr1μ, hr1b]
    cases hd : S.damped with
    | true =>
        have hs' : s = mixedRateDenominator S := by simp [s, hd]
        rw [hs', ht0zero, Int.cast_zero, zero_div, zero_add]
        exact (div_self hq).symm
    | false =>
        have hs' : s = 0 := by simp [s, hd]
        rw [hs', ht0zero, Int.cast_zero, Nat.cast_zero, zero_div, zero_add]
        simp
  intro e he
  refine Set.mem_iUnion₂.mpr ⟨0, Set.mem_univ 0, ?_⟩
  have hsub := small_slopeZero_support_in_clockBox A geom μ hsμ 0 (t0 0) s
    (smallNetW μ - emin 0).toNat (smallNetL μ + smallNetW μ) (emin 0) (lo 0) (hi 0)
    hνμ hBμ rfl hNW hl'
  simpa [den, rL, rW, gS, gR, EL, EW, core, box, t0, emin, lo, hi] using hsub he

/-- The charge boxes of every numerator, on the shifted clock window, are prefix left finite. -/
private theorem small_shifted_chargeBoxes_prefixLeftFinite
    (J : MixedSmallCostControl S)
    (A : PrimitiveFlagMap (.mixed S C) D) (geom : MixedUnbalancedGeometry A 0)
    (w : ℕ) :
    let den : ℝ := (mixedRateDenominator S : ℝ);
    let t0 : ℕ → ℤ := fun z => ⌈-(mixedNegativeSlopeConstant S * (z : ℝ))⌉;
    let lMax : ℕ → ℕ := fun z => ⌊2 * ((z : ℝ) / den) / S.fastLower⌋₊;
    let emin : ℕ → ℤ := fun z => -((lMax z + 1 : ℕ) : ℤ) - (w : ℤ);
    let lo : ℕ → ℤ := fun _ => -(2 * (w : ℤ));
    let hi : ℕ → ℤ := fun z => (lMax z : ℤ);
    let rL := geom.primaryIndex 0;
    let rW := geom.primaryIndex 1;
    let gS := exponentOfCoordinates m ((1 / den) • (A.primary rW).coefficient);
    let gR := exponentOfCoordinates m (F.coefficient geom.ratioNode);
    let EL := smallCorrectionAlphabet
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rL)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rL));
    let EW := smallCorrectionAlphabet
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rW)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rW));
    let core : ℕ → ℤ → Hilbert16.Retest.FlagExponent m := fun z l' =>
      z • exponentOfCoordinates m ((1 / den) • (A.primary rL).coefficient) +
        exponentOfCoordinates m ((((t0 z : ℤ) : ℝ) / den) • (A.primary rW).coefficient) +
        (-l') • exponentOfCoordinates m (F.coefficient (geom.leadingNode 0)) +
        emin z • gR;
    let box : ℕ → Set (Hilbert16.Retest.FlagExponent m) := fun z =>
      ⋃ l' ∈ Set.Icc (lo z) (hi z),
        ({core z l'} : Set (Hilbert16.Retest.FlagExponent m)) +
          ({x | ∃ n : ℕ, x = n • gS} +
            ({x | ∃ n : ℕ, x = n • gR} +
              (AddSubmonoid.closure (EL ∪ EW) : Set (Hilbert16.Retest.FlagExponent m))));
    Hilbert16.Retest.PrefixLeftFinite (⋃ z ∈ (Set.univ : Set ℕ), box z) := by
  intro den t0 lMax emin lo hi rL rW gS gR EL EW core box
  simpa [den, rL, rW, gS, gR, EL, EW, core, box, t0, emin, lo, hi] using
    small_chargeBoxes_prefixLeftFinite J A geom t0 emin lo hi

/-- Projecting the separated recipe exposes the numbering branch. -/
private theorem small_recipe_coeff_branch (sign : Bool) (q : ℕ) :
    (mixedSeparatedRecipe C (0 : ℝ)).coefficient sign q =
      @dite (Space a → ℝ → ℝ → ℂ) (∃ i, mixedSeparatedNumbering S (0 : ℝ) i = q)
        (Classical.propDecidable _)
        (fun h => mixedSeparatedCoefficientFun C (0 : ℝ) h.choose)
        (fun _ => fun _ _ _ => (0 : ℂ)) := by
  rfl

/-- Projecting the separated recipe exposes the monomial branch. -/
private theorem small_recipe_monomial_branch (sign : Bool) (q : ℕ) :
    (mixedSeparatedRecipe C (0 : ℝ)).monomial sign q =
      @dite MixedMonomial (∃ i, mixedSeparatedNumbering S (0 : ℝ) i = q)
        (Classical.propDecidable _)
        (fun h => mixedSeparatedMonomial (S := S) (0 : ℝ) h.choose)
        (fun _ => mixedSeparatedMonomial (S := S) (0 : ℝ) none) := by
  rfl

/-- A numbered index supplies the separated coefficient. -/
private theorem small_recipe_coeff_of_mem (sign : Bool) (q : ℕ)
    (hex : ∃ i, mixedSeparatedNumbering S (0 : ℝ) i = q) :
    (mixedSeparatedRecipe C (0 : ℝ)).coefficient sign q =
      mixedSeparatedCoefficientFun C (0 : ℝ) hex.choose :=
  (small_recipe_coeff_branch sign q).trans
    (dite_eq_left (h := Classical.propDecidable _) hex)

/-- A numbered index supplies the separated monomial. -/
private theorem small_recipe_monomial_of_mem (sign : Bool) (q : ℕ)
    (hex : ∃ i, mixedSeparatedNumbering S (0 : ℝ) i = q) :
    (mixedSeparatedRecipe C (0 : ℝ)).monomial sign q =
      mixedSeparatedMonomial (S := S) (0 : ℝ) hex.choose :=
  (small_recipe_monomial_branch sign q).trans
    (dite_eq_left (h := Classical.propDecidable _) hex)

/-- An unnumbered place has coefficient zero. -/
private theorem small_recipe_coeff_zero_of_not_mem (sign : Bool) (q : ℕ)
    (hex : ¬ ∃ i, mixedSeparatedNumbering S (0 : ℝ) i = q) :
    (mixedSeparatedRecipe C (0 : ℝ)).coefficient sign q = fun _ _ _ => (0 : ℂ) :=
  (small_recipe_coeff_branch sign q).trans
    (dite_eq_right (h := Classical.propDecidable _) hex)

/-- The coefficient function of a separated index is nonzero only for a live index. -/
private theorem small_indexLive_of_fun (idx : MixedSeparatedIndex S (0 : ℝ))
    (h : ¬ ∀ xb oL oW, mixedSeparatedCoefficientFun C (0 : ℝ) idx xb oL oW = 0) :
    smallIndexLive idx := by
  cases idx with
  | none =>
      dsimp [smallIndexLive]
  | some val =>
      obtain ⟨ν, B, l, ei⟩ := val
      dsimp [smallIndexLive]
      by_contra hbad
      apply h
      intro xb oL oW
      dsimp [mixedSeparatedCoefficientFun]
      exact small_treeSum_zero_of_not_live ν B l ei hbad (mixedKernelPoint C xb)

/-- A nonzero separated coefficient is the coefficient of its numbered index, and that index is live. -/
private theorem small_separated_index_of_coeff (sign : Bool) (q : ℕ)
    (h : ¬ ∀ xb oL oW,
      (mixedSeparatedRecipe C (0 : ℝ)).coefficient sign q xb oL oW = 0) :
    ∃ idx : MixedSeparatedIndex S (0 : ℝ),
      mixedSeparatedNumbering S (0 : ℝ) idx = q ∧ smallIndexLive idx ∧
        (mixedSeparatedRecipe C (0 : ℝ)).monomial sign q =
          mixedSeparatedMonomial (S := S) (0 : ℝ) idx := by
  classical
  by_cases hex : ∃ i, mixedSeparatedNumbering S (0 : ℝ) i = q
  · refine ⟨hex.choose, hex.choose_spec, ?_, small_recipe_monomial_of_mem sign q hex⟩
    apply small_indexLive_of_fun
    intro hall
    apply h
    intro xb oL oW
    exact (congrFun (congrFun (congrFun (small_recipe_coeff_of_mem sign q hex) xb) oL) oW).trans
      (hall xb oL oW)
  · exfalso
    apply h
    intro xb oL oW
    exact congrFun (congrFun (congrFun (small_recipe_coeff_zero_of_not_mem sign q hex) xb) oL) oW

/-- Equal monomials have the same formal support. -/
private theorem small_monomialArray_support_congr
    (A : PrimitiveFlagMap (.mixed S C) D) (μ ν : MixedMonomial) (h : μ = ν)
    {e : Hilbert16.Retest.FlagExponent m}
    (he : e ∈ Function.support (mixedMonomialArray A μ).coeff) :
    e ∈ Function.support (mixedMonomialArray A ν).coeff := by
  subst h
  exact he

/-- A term's support lies in the support of its monomial array. -/
private theorem small_term_mem_monomial_support
    (ρ : MixedTerminalRecipe a) (A : PrimitiveFlagMap (.mixed S C) D)
    (sign : Bool) (p : ℕ) {e : Hilbert16.Retest.FlagExponent m}
    (he : e ∈ Function.support (mixedTerm ρ A sign p).coeff) :
    e ∈ Function.support (mixedMonomialArray A (ρ.monomial sign p)).coeff := by
  rw [mixedTerm] at he
  exact small_constMul_support (mixedTermFunction ρ A sign p)
    (mixedMonomialArray A (ρ.monomial sign p)) he

/-- An identically zero coefficient makes the term coefficient vanish. -/
private theorem small_term_coeff_at_of_zero
    (ρ : MixedTerminalRecipe a) (A : PrimitiveFlagMap (.mixed S C) D)
    (sign : Bool) (p : ℕ)
    (h : ∀ xb oL oW, ρ.coefficient sign p xb oL oW = 0)
    (e : Hilbert16.Retest.FlagExponent m) :
    (mixedTerm ρ A sign p).coeff e = 0 := by
  rw [small_term_of_zero_coeff ρ A sign p h, Hilbert16.Retest.CoefficientArray.coeff_zero]
  rfl

/-- A live or free separated index, after shifts, lies in the charge boxes. -/
private theorem small_index_shifted_in_chargeBoxes
    (J : MixedSmallCostControl S)
    (A : PrimitiveFlagMap (.mixed S C) D) (geom : MixedUnbalancedGeometry A 0)
    (w p : ℕ) (idx : MixedSeparatedIndex S (0 : ℝ)) (hlive : smallIndexLive idx) :
    let base := mixedSeparatedMonomial (S := S) (0 : ℝ) idx;
    let μ := smallShiftAll base w p;
    let den : ℝ := (mixedRateDenominator S : ℝ);
    let t0 : ℕ → ℤ := fun z => ⌈-(mixedNegativeSlopeConstant S * (z : ℝ))⌉;
    let lMax : ℕ → ℕ := fun z => ⌊2 * ((z : ℝ) / den) / S.fastLower⌋₊;
    let emin : ℕ → ℤ := fun z => -((lMax z + 1 : ℕ) : ℤ) - (w : ℤ);
    let lo : ℕ → ℤ := fun _ => -(2 * (w : ℤ));
    let hi : ℕ → ℤ := fun z => (lMax z : ℤ);
    let rL := geom.primaryIndex 0;
    let rW := geom.primaryIndex 1;
    let gS := exponentOfCoordinates m ((1 / den) • (A.primary rW).coefficient);
    let gR := exponentOfCoordinates m (F.coefficient geom.ratioNode);
    let EL := smallCorrectionAlphabet
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rL)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rL));
    let EW := smallCorrectionAlphabet
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rW)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rW));
    let core : ℕ → ℤ → Hilbert16.Retest.FlagExponent m := fun z l' =>
      z • exponentOfCoordinates m ((1 / den) • (A.primary rL).coefficient) +
        exponentOfCoordinates m ((((t0 z : ℤ) : ℝ) / den) • (A.primary rW).coefficient) +
        (-l') • exponentOfCoordinates m (F.coefficient (geom.leadingNode 0)) +
        emin z • gR;
    let box : ℕ → Set (Hilbert16.Retest.FlagExponent m) := fun z =>
      ⋃ l' ∈ Set.Icc (lo z) (hi z),
        ({core z l'} : Set (Hilbert16.Retest.FlagExponent m)) +
          ({x | ∃ n : ℕ, x = n • gS} +
            ({x | ∃ n : ℕ, x = n • gR} +
              (AddSubmonoid.closure (EL ∪ EW) : Set (Hilbert16.Retest.FlagExponent m))));
    Function.support (mixedMonomialArray A μ).coeff ⊆ ⋃ z ∈ (Set.univ : Set ℕ), box z := by
  intro base μ den t0 lMax emin lo hi rL rW gS gR EL EW core box
  cases idx with
  | none =>
      have hsub := small_none_shifted_in_chargeBoxes J A geom w p
      dsimp only [] at hsub
      exact hsub
  | some val =>
      obtain ⟨ν, B, l, ei⟩ := val
      dsimp [smallIndexLive] at hlive
      have hsub := small_live_shifted_in_chargeBoxes J A geom w p ν B l ei hlive
      dsimp only [] at hsub
      exact hsub

/-- The shifted monomial of a nonzero separated coefficient lies in the charge boxes. -/
private theorem small_pack_shift_in_boxes
    (J : MixedSmallCostControl S)
    (A : PrimitiveFlagMap (.mixed S C) D) (geom : MixedUnbalancedGeometry A 0)
    (w p : ℕ) (sign : Bool) (q : ℕ) (e : Hilbert16.Retest.FlagExponent m)
    (pack : ∃ idx : MixedSeparatedIndex S (0 : ℝ),
      mixedSeparatedNumbering S (0 : ℝ) idx = q ∧ smallIndexLive idx ∧
        (mixedSeparatedRecipe C (0 : ℝ)).monomial sign q =
          mixedSeparatedMonomial (S := S) (0 : ℝ) idx)
    (he : e ∈ Function.support (mixedMonomialArray A
      (smallShiftAll ((mixedSeparatedRecipe C (0 : ℝ)).monomial sign q) w p)).coeff) :
    let den : ℝ := (mixedRateDenominator S : ℝ);
    let t0 : ℕ → ℤ := fun z => ⌈-(mixedNegativeSlopeConstant S * (z : ℝ))⌉;
    let lMax : ℕ → ℕ := fun z => ⌊2 * ((z : ℝ) / den) / S.fastLower⌋₊;
    let emin : ℕ → ℤ := fun z => -((lMax z + 1 : ℕ) : ℤ) - (w : ℤ);
    let lo : ℕ → ℤ := fun _ => -(2 * (w : ℤ));
    let hi : ℕ → ℤ := fun z => (lMax z : ℤ);
    let rL := geom.primaryIndex 0;
    let rW := geom.primaryIndex 1;
    let gS := exponentOfCoordinates m ((1 / den) • (A.primary rW).coefficient);
    let gR := exponentOfCoordinates m (F.coefficient geom.ratioNode);
    let EL := smallCorrectionAlphabet
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rL)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rL));
    let EW := smallCorrectionAlphabet
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rW)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rW));
    let core : ℕ → ℤ → Hilbert16.Retest.FlagExponent m := fun z l' =>
      z • exponentOfCoordinates m ((1 / den) • (A.primary rL).coefficient) +
        exponentOfCoordinates m ((((t0 z : ℤ) : ℝ) / den) • (A.primary rW).coefficient) +
        (-l') • exponentOfCoordinates m (F.coefficient (geom.leadingNode 0)) +
        emin z • gR;
    let box : ℕ → Set (Hilbert16.Retest.FlagExponent m) := fun z =>
      ⋃ l' ∈ Set.Icc (lo z) (hi z),
        ({core z l'} : Set (Hilbert16.Retest.FlagExponent m)) +
          ({x | ∃ n : ℕ, x = n • gS} +
            ({x | ∃ n : ℕ, x = n • gR} +
              (AddSubmonoid.closure (EL ∪ EW) : Set (Hilbert16.Retest.FlagExponent m))));
    e ∈ ⋃ z ∈ (Set.univ : Set ℕ), box z := by
  intro den t0 lMax emin lo hi rL rW gS gR EL EW core box
  obtain ⟨idx, -, hlive, hmon⟩ := pack
  have he' : e ∈ Function.support (mixedMonomialArray A
      (smallShiftAll (mixedSeparatedMonomial (S := S) (0 : ℝ) idx) w p)).coeff :=
    small_monomialArray_support_congr A _ _
      (congrArg (fun μ : MixedMonomial => smallShiftAll μ w p) hmon) he
  have hsub := small_index_shifted_in_chargeBoxes J A geom w p idx hlive
  dsimp only [] at hsub
  exact hsub he'

/-- One jet term of a nonzero separated coefficient lies in the shifted charge boxes. -/
private theorem small_one_term_in_shifted_boxes
    (J : MixedSmallCostControl S)
    (A : PrimitiveFlagMap (.mixed S C) D) (geom : MixedUnbalancedGeometry A 0)
    (word : List (Fin a)) (sign : Bool) (p : ℕ) (e : Hilbert16.Retest.FlagExponent m)
    (he : e ∈ Function.support
      (mixedTerm (mixedRecipeJet C.layout word (mixedSeparatedRecipe C (0 : ℝ))) A sign p).coeff) :
    let den : ℝ := (mixedRateDenominator S : ℝ);
    let t0 : ℕ → ℤ := fun z => ⌈-(mixedNegativeSlopeConstant S * (z : ℝ))⌉;
    let lMax : ℕ → ℕ := fun z => ⌊2 * ((z : ℝ) / den) / S.fastLower⌋₊;
    let emin : ℕ → ℤ := fun z => -((lMax z + 1 : ℕ) : ℤ) - (word.length : ℤ);
    let lo : ℕ → ℤ := fun _ => -(2 * (word.length : ℤ));
    let hi : ℕ → ℤ := fun z => (lMax z : ℤ);
    let rL := geom.primaryIndex 0;
    let rW := geom.primaryIndex 1;
    let gS := exponentOfCoordinates m ((1 / den) • (A.primary rW).coefficient);
    let gR := exponentOfCoordinates m (F.coefficient geom.ratioNode);
    let EL := smallCorrectionAlphabet
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rL)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rL));
    let EW := smallCorrectionAlphabet
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rW)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rW));
    let core : ℕ → ℤ → Hilbert16.Retest.FlagExponent m := fun z l' =>
      z • exponentOfCoordinates m ((1 / den) • (A.primary rL).coefficient) +
        exponentOfCoordinates m ((((t0 z : ℤ) : ℝ) / den) • (A.primary rW).coefficient) +
        (-l') • exponentOfCoordinates m (F.coefficient (geom.leadingNode 0)) +
        emin z • gR;
    let box : ℕ → Set (Hilbert16.Retest.FlagExponent m) := fun z =>
      ⋃ l' ∈ Set.Icc (lo z) (hi z),
        ({core z l'} : Set (Hilbert16.Retest.FlagExponent m)) +
          ({x | ∃ n : ℕ, x = n • gS} +
            ({x | ∃ n : ℕ, x = n • gR} +
              (AddSubmonoid.closure (EL ∪ EW) : Set (Hilbert16.Retest.FlagExponent m))));
    e ∈ ⋃ z ∈ (Set.univ : Set ℕ), box z := by
  let ρ := mixedRecipeJet C.layout word (mixedSeparatedRecipe C (0 : ℝ))
  have hcoeff : ¬ ∀ xb oL oW, ρ.coefficient sign p xb oL oW = 0 := by
    intro hall
    exact he (small_term_coeff_at_of_zero ρ A sign p hall e)
  have hbase : ¬ ∀ xb oL oW,
      (mixedSeparatedRecipe C (0 : ℝ)).coefficient sign (p / 11 ^ word.length) xb oL oW = 0 := by
    intro hall
    exact hcoeff
      (small_jet_coeff_zero C.layout word (mixedSeparatedRecipe C (0 : ℝ)) sign p hall)
  have hmon : e ∈ Function.support (mixedMonomialArray A (ρ.monomial sign p)).coeff :=
    small_term_mem_monomial_support ρ A sign p he
  have hshift : e ∈ Function.support (mixedMonomialArray A
      (smallShiftAll ((mixedSeparatedRecipe C (0 : ℝ)).monomial sign (p / 11 ^ word.length))
        word.length p)).coeff :=
    small_monomialArray_support_congr A _ _
      (small_jet_monomial C.layout word (mixedSeparatedRecipe C (0 : ℝ)) sign p) hmon
  exact small_pack_shift_in_boxes J A geom word.length p sign (p / 11 ^ word.length) e
    (small_separated_index_of_coeff sign (p / 11 ^ word.length) hbase) hshift

/-- Nonzero jet terms are supported in the shifted charge boxes. -/
private theorem small_jet_term_support_prefixLeftFinite
    (reg : MixedRegime) (hreg : reg.order = .lt)
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg)
    (word : List (Fin a)) (sign : Bool) :
    Hilbert16.Retest.PrefixLeftFinite
      (⋃ p, Function.support
        (mixedTerm (mixedRecipeJet C.layout word (mixedSeparatedRecipe C (0 : ℝ))) A sign p).coeff) := by
  have hord : reg.order = unbalancedMixedOrder 0 := by
    simpa [unbalancedMixedOrder] using hreg
  obtain ⟨geom⟩ := nonempty_mixedUnbalancedGeometry A 0 reg hord hA
  let J := mixedSmallCostControl (mixedSmall_rateData_of_geometry geom)
  have hbox := small_shifted_chargeBoxes_prefixLeftFinite J A geom word.length
  dsimp only [] at hbox
  refine Hilbert16.Retest.PrefixLeftFinite.mono hbox ?_
  intro e he
  obtain ⟨p, hp⟩ := Set.mem_iUnion.mp he
  have hin := small_one_term_in_shifted_boxes J A geom word sign p e hp
  dsimp only [] at hin
  exact hin

/-- The leading coordinate `(z / den) * c_L(i)` determines the numerator `z`. -/
private theorem small_numerator_unique
    (J : MixedSmallCostControl S)
    (A : PrimitiveFlagMap (.mixed S C) D) (geom : MixedUnbalancedGeometry A 0)
    {z z' : ℕ}
    (h : ((z : ℝ) / (mixedRateDenominator S : ℝ)) *
        (A.primary (geom.primaryIndex 0)).coefficient (geom.leadingNode 0) =
      ((z' : ℝ) / (mixedRateDenominator S : ℝ)) *
        (A.primary (geom.primaryIndex 0)).coefficient (geom.leadingNode 0)) :
    z = z' := by
  have hc : 0 < (A.primary (geom.primaryIndex 0)).coefficient (geom.leadingNode 0) :=
    geom.leading_pos 0
  have hq : (0 : ℝ) < (mixedRateDenominator S : ℝ) := by
    exact_mod_cast J.denominator_positive
  have hdiv : ((z : ℝ) / (mixedRateDenominator S : ℝ)) =
      ((z' : ℝ) / (mixedRateDenominator S : ℝ)) :=
    mul_right_cancel₀ (ne_of_gt hc) h
  have hz : (z : ℝ) = (z' : ℝ) := (div_left_inj' (ne_of_gt hq)).mp hdiv
  exact Nat.cast_injective hz

/-- A fixed core plus two positive rays and a prefix-left-finite monoid meets one exponent finitely often. -/
private theorem small_twoRay_closure_fiber
    {gS gR : Hilbert16.Retest.FlagExponent m}
    (hgS : 0 < gS) (hgR : 0 < gR)
    (closure : Set (Hilbert16.Retest.FlagExponent m))
    (hC : Hilbert16.Retest.PrefixLeftFinite closure)
    (core e : Hilbert16.Retest.FlagExponent m) :
    {p : ((Unit × ℕ) × ℕ) × {c : Hilbert16.Retest.FlagExponent m // c ∈ closure} |
      core + p.1.1.2 • gS + p.1.2 • gR + p.2.1 = e}.Finite := by
  let f : Unit → Hilbert16.Retest.FlagExponent m := fun _ => core
  let g : ℕ → Hilbert16.Retest.FlagExponent m := fun s => s • gS
  let h : ℕ → Hilbert16.Retest.FlagExponent m := fun u => u • gR
  let k : {c : Hilbert16.Retest.FlagExponent m // c ∈ closure} →
      Hilbert16.Retest.FlagExponent m := fun c => c.1
  have hA : Hilbert16.Retest.PrefixLeftFinite
      ({core} : Set (Hilbert16.Retest.FlagExponent m)) :=
    Hilbert16.Retest.PrefixLeftFinite.of_finite (Set.finite_singleton core)
  have hB := small_ray_prefixLeftFinite hgS
  have hR := small_ray_prefixLeftFinite hgR
  have hf : ∀ i, f i ∈ ({core} : Set _) := fun _ => rfl
  have hg : ∀ s, g s ∈ {x | ∃ n : ℕ, x = n • gS} := fun s => ⟨s, rfl⟩
  have hh : ∀ u, h u ∈ {x | ∃ n : ℕ, x = n • gR} := fun u => ⟨u, rfl⟩
  have hk : ∀ c, k c ∈ closure := fun c => c.2
  have hfi : ∀ x, {i : Unit | f i = x}.Finite := by
    intro x
    exact (Set.finite_univ : (Set.univ : Set Unit).Finite).subset (fun _ _ => trivial)
  have hgj : ∀ x, {s : ℕ | g s = x}.Finite := fun x => small_nsmul_fiber hgS x
  have hhl : ∀ x, {u : ℕ | h u = x}.Finite := fun x => small_nsmul_fiber hgR x
  have hkm : ∀ x, {c : {c : Hilbert16.Retest.FlagExponent m // c ∈ closure} |
      k c = x}.Finite := by
    intro x
    have hset : {c : {c : Hilbert16.Retest.FlagExponent m // c ∈ closure} | k c = x} =
        Subtype.val ⁻¹' ({x} : Set _) := by
      ext c
      rfl
    rw [hset]
    exact (Set.finite_singleton x).preimage Subtype.val_injective.injOn
  simpa [f, g, h, k] using
    small_finite_quadSum_fiber hA hB hR hC f g h k hf hg hh hk hfi hgj hhl hkm e

/-- A clock-sum interval of cores, plus two positive rays and a monoid, meets one exponent finitely often. -/
private theorem small_clockInterval_fiber
    {gS gR : Hilbert16.Retest.FlagExponent m}
    (hgS : 0 < gS) (hgR : 0 < gR)
    (closure : Set (Hilbert16.Retest.FlagExponent m))
    (hC : Hilbert16.Retest.PrefixLeftFinite closure)
    (core : ℤ → Hilbert16.Retest.FlagExponent m)
    (lo hi : ℤ) (e : Hilbert16.Retest.FlagExponent m) :
    {p : {l' : ℤ // l' ∈ Set.Icc lo hi} ×
        (((Unit × ℕ) × ℕ) × {c : Hilbert16.Retest.FlagExponent m // c ∈ closure}) |
      core p.1.1 + p.2.1.1.2 • gS + p.2.1.2 • gR + p.2.2.1 = e}.Finite := by
  let ι := {l' : ℤ // l' ∈ Set.Icc lo hi}
  let β := ((Unit × ℕ) × ℕ) × {c : Hilbert16.Retest.FlagExponent m // c ∈ closure}
  let slice : ι → Set β := fun l' =>
    {q : β | core l'.1 + q.1.1.2 • gS + q.1.2 • gR + q.2.1 = e}
  have hι : Finite ι := (Set.finite_Icc lo hi).to_subtype
  have hslice : ∀ l', (slice l').Finite := fun l' =>
    small_twoRay_closure_fiber hgS hgR closure hC (core l'.1) e
  have hU : (⋃ l' : ι, (fun q : β => (l', q)) '' slice l').Finite :=
    @Set.finite_iUnion (ι × β) ι hι _
      (fun l' => (hslice l').image (fun q => (l', q)))
  refine hU.subset ?_
  intro p hp
  exact Set.mem_iUnion.mpr ⟨p.1, ⟨p.2, hp, rfl⟩⟩

/-- One charge box meets one exponent in finitely many ray representations. -/
private theorem small_clockBox_rep_fiber
    (J : MixedSmallCostControl S)
    (A : PrimitiveFlagMap (.mixed S C) D) (geom : MixedUnbalancedGeometry A 0)
    (z : ℕ) (t0 emin lo hi : ℤ) (e : Hilbert16.Retest.FlagExponent m) :
    let rL := geom.primaryIndex 0
    let rW := geom.primaryIndex 1
    let gS := exponentOfCoordinates m ((1 / (mixedRateDenominator S : ℝ)) •
      (A.primary rW).coefficient)
    let gR := exponentOfCoordinates m (F.coefficient geom.ratioNode)
    let EL := smallCorrectionAlphabet
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rL)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rL))
    let EW := smallCorrectionAlphabet
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rW)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rW))
    let closure :=
      (AddSubmonoid.closure (EL ∪ EW) : Set (Hilbert16.Retest.FlagExponent m))
    let core : ℤ → Hilbert16.Retest.FlagExponent m := fun l' =>
      z • exponentOfCoordinates m ((1 / (mixedRateDenominator S : ℝ)) •
          (A.primary rL).coefficient) +
        exponentOfCoordinates m ((((t0 : ℤ) : ℝ) / (mixedRateDenominator S : ℝ)) •
          (A.primary rW).coefficient) +
        (-l') • exponentOfCoordinates m (F.coefficient (geom.leadingNode 0)) +
        emin • gR
    {p : {l' : ℤ // l' ∈ Set.Icc lo hi} ×
        (((Unit × ℕ) × ℕ) × {c : Hilbert16.Retest.FlagExponent m // c ∈ closure}) |
      core p.1.1 + p.2.1.1.2 • gS + p.2.1.2 • gR + p.2.2.1 = e}.Finite := by
  intro rL rW gS gR EL EW closure core
  have hgS : 0 < gS := by
    simpa [gS, rW] using small_primary_generator_pos J A geom 1
  have hgR : 0 < gR := by
    simpa [gR] using small_ratio_row_exponent_pos A geom
  have hC : Hilbert16.Retest.PrefixLeftFinite closure := by
    simpa [closure, EL, EW, rL, rW] using small_twoClock_closure_prefixLeftFinite A geom
  exact small_clockInterval_fiber hgS hgR closure hC core lo hi e

/-- An exponent lies in the clock box of at most one charge numerator. -/
private theorem small_box_numerator_unique
    (J : MixedSmallCostControl S)
    (A : PrimitiveFlagMap (.mixed S C) D) (geom : MixedUnbalancedGeometry A 0)
    (t0 emin lo hi : ℕ → ℤ) {z z' : ℕ}
    (e : Hilbert16.Retest.FlagExponent m) :
    let rL := geom.primaryIndex 0
    let rW := geom.primaryIndex 1
    let gS := exponentOfCoordinates m ((1 / (mixedRateDenominator S : ℝ)) •
      (A.primary rW).coefficient)
    let gR := exponentOfCoordinates m (F.coefficient geom.ratioNode)
    let EL := smallCorrectionAlphabet
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rL)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rL))
    let EW := smallCorrectionAlphabet
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rW)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rW))
    let core : ℕ → ℤ → Hilbert16.Retest.FlagExponent m := fun z l' =>
      z • exponentOfCoordinates m ((1 / (mixedRateDenominator S : ℝ)) •
          (A.primary rL).coefficient) +
        exponentOfCoordinates m ((((t0 z : ℤ) : ℝ) / (mixedRateDenominator S : ℝ)) •
          (A.primary rW).coefficient) +
        (-l') • exponentOfCoordinates m (F.coefficient (geom.leadingNode 0)) +
        emin z • gR
    let box : ℕ → Set (Hilbert16.Retest.FlagExponent m) := fun z =>
      ⋃ l' ∈ Set.Icc (lo z) (hi z),
        ({core z l'} : Set (Hilbert16.Retest.FlagExponent m)) +
          ({x | ∃ n : ℕ, x = n • gS} +
            ({x | ∃ n : ℕ, x = n • gR} +
              (AddSubmonoid.closure (EL ∪ EW) : Set (Hilbert16.Retest.FlagExponent m))))
    e ∈ box z → e ∈ box z' → z = z' := by
  intro rL rW gS gR EL EW core box hz hz'
  have hco : exponentCoordinates m e (geom.leadingNode 0) =
      ((z : ℝ) / (mixedRateDenominator S : ℝ)) *
        (A.primary (geom.primaryIndex 0)).coefficient (geom.leadingNode 0) := by
    simpa [rL, rW, gS, gR, EL, EW, core, box] using
      small_clockBox_coord A geom z (t0 z) (emin z) (lo z) (hi z) e hz
        (geom.leadingNode 0) le_rfl
  have hco' : exponentCoordinates m e (geom.leadingNode 0) =
      ((z' : ℝ) / (mixedRateDenominator S : ℝ)) *
        (A.primary (geom.primaryIndex 0)).coefficient (geom.leadingNode 0) := by
    simpa [rL, rW, gS, gR, EL, EW, core, box] using
      small_clockBox_coord A geom z' (t0 z') (emin z') (lo z') (hi z') e hz'
        (geom.leadingNode 0) le_rfl
  exact small_numerator_unique J A geom (hco.symm.trans hco')

/-- Each base index has finitely many jet parameters. -/
private theorem small_digit_fiber_finite (w q : ℕ) :
    {p : ℕ | p / 11 ^ w = q}.Finite := by
  have hd : 0 < 11 ^ w := pow_pos (by decide : 0 < 11) w
  refine (Set.finite_Ico (q * 11 ^ w) ((q + 1) * 11 ^ w)).subset ?_
  intro p hp
  have hsum : q * 11 ^ w + p % 11 ^ w = p := by
    have hdiv := Nat.div_add_mod' p (11 ^ w)
    rwa [hp] at hdiv
  refine ⟨?_, ?_⟩
  · exact (Nat.le_add_right (q * 11 ^ w) (p % 11 ^ w)).trans (le_of_eq hsum)
  · calc
      p = q * 11 ^ w + p % 11 ^ w := hsum.symm
      _ < q * 11 ^ w + 11 ^ w := Nat.add_lt_add_left (Nat.mod_lt p hd) _
      _ = (q + 1) * 11 ^ w := by rw [add_mul, one_mul]

/-- Clock powers whose nets lie in fixed integer windows form a finite set. -/
private theorem small_net_window_finite (loL hiL loW hiW : ℤ) :
    {t : ℕ × ℤ | loW ≤ t.2 ∧ t.2 ≤ hiW ∧
      loL ≤ (t.1 : ℤ) - t.2 ∧ (t.1 : ℤ) - t.2 ≤ hiL}.Finite := by
  have hL : {l : ℕ | l ≤ (hiL + hiW).toNat}.Finite := by
    refine (Finset.finite_toSet (Finset.range ((hiL + hiW).toNat + 1))).subset ?_
    intro l hl
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hl)
  refine (hL.prod (Set.finite_Icc loW hiW)).subset ?_
  intro t ht
  refine ⟨?_, ht.1, ht.2.1⟩
  have hle : (t.1 : ℤ) ≤ hiL + hiW := by
    linarith [ht.2.1, ht.2.2.2]
  have hnn : 0 ≤ hiL + hiW := le_trans (Int.natCast_nonneg t.1) hle
  have hcast : (t.1 : ℤ) ≤ (((hiL + hiW).toNat : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg hnn]
    exact hle
  exact_mod_cast hcast

/-- At most one tree charge has a given real value. -/
private theorem small_charge_real_fiber (r : ℝ) :
    {ν : mixedTreeChargeSet S (0 : ℝ) | (ν : ℝ) = r}.Finite := by
  have hsub : ({ν : mixedTreeChargeSet S (0 : ℝ) | (ν : ℝ) = r}).Subsingleton := by
    intro ν hν ν' hν'
    exact Subtype.ext (hν.trans hν'.symm)
  exact hsub.finite

/-- At most one rational has a given real value. -/
private theorem small_rat_real_fiber (r : ℝ) :
    {B : ℚ | (B : ℝ) = r}.Finite := by
  have hsub : ({B : ℚ | (B : ℝ) = r}).Subsingleton := by
    intro B hB B' hB'
    exact Rat.cast_injective (hB.trans hB'.symm)
  exact hsub.finite

/-- A slope-zero lattice monomial that meets an exponent uses one closure word on its head. -/
private theorem small_slopeZero_hit_equation
    (A : PrimitiveFlagMap (.mixed S C) D) (geom : MixedUnbalancedGeometry A 0)
    (μ : MixedMonomial) (hslope : μ.slope = 0) (z : ℕ) (t0 : ℤ) (s u : ℕ)
    (l' emin : ℤ)
    (hν : μ.rate 0 = (z : ℝ) / (mixedRateDenominator S : ℝ))
    (hB : μ.rate 1 = (((t0 : ℤ) : ℝ) / (mixedRateDenominator S : ℝ) +
      (s : ℝ) / (mixedRateDenominator S : ℝ)))
    (hsum : smallNetL μ + smallNetW μ = l')
    (hNW : smallNetW μ = emin + (u : ℤ))
    {ex : Hilbert16.Retest.FlagExponent m}
    (hex : ex ∈ Function.support (mixedMonomialArray A μ).coeff) :
    let rL := geom.primaryIndex 0
    let rW := geom.primaryIndex 1
    let gS := exponentOfCoordinates m ((1 / (mixedRateDenominator S : ℝ)) •
      (A.primary rW).coefficient)
    let gR := exponentOfCoordinates m (F.coefficient geom.ratioNode)
    let EL := smallCorrectionAlphabet
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rL)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rL))
    let EW := smallCorrectionAlphabet
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rW)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rW))
    let closure :=
      (AddSubmonoid.closure (EL ∪ EW) : Set (Hilbert16.Retest.FlagExponent m))
    let core :=
      z • exponentOfCoordinates m ((1 / (mixedRateDenominator S : ℝ)) •
          (A.primary rL).coefficient) +
        exponentOfCoordinates m ((((t0 : ℤ) : ℝ) / (mixedRateDenominator S : ℝ)) •
          (A.primary rW).coefficient) +
        (-l') • exponentOfCoordinates m (F.coefficient (geom.leadingNode 0)) +
        emin • gR
    ∃ c, c ∈ closure ∧ ex = core + s • gS + u • gR + c := by
  intro rL rW gS gR EL EW closure core
  let nL : ℤ := l' - emin - (u : ℤ)
  have hNL : smallNetL μ = nL := by
    have hsum' : smallNetL μ + (emin + (u : ℤ)) = l' := by simpa [hNW] using hsum
    calc
      smallNetL μ = smallNetL μ + (emin + (u : ℤ)) - (emin + (u : ℤ)) := by ring
      _ = l' - (emin + (u : ℤ)) := by rw [hsum']
      _ = nL := by
        dsimp [nL]
        ring
  have hcancel : nL + (emin + (u : ℤ)) = l' := by
    dsimp [nL]
    ring
  let coreDep :=
    z • exponentOfCoordinates m ((1 / (mixedRateDenominator S : ℝ)) •
        (A.primary rL).coefficient) +
      exponentOfCoordinates m ((((t0 : ℤ) : ℝ) / (mixedRateDenominator S : ℝ)) •
        (A.primary rW).coefficient) +
      (-(nL + (emin + (u : ℤ)))) •
        exponentOfCoordinates m (F.coefficient (geom.leadingNode 0)) +
      emin • gR
  have hcore : coreDep = core := by
    dsimp [coreDep, core]
    rw [hcancel]
  have hsup : Function.support (mixedMonomialArray A μ).coeff ⊆
      ({coreDep + s • gS + u • gR} : Set (Hilbert16.Retest.FlagExponent m)) +
        (AddSubmonoid.closure (EL ∪ EW) : Set (Hilbert16.Retest.FlagExponent m)) := by
    simpa [rL, rW, gS, gR, EL, EW, nL, coreDep] using
      small_slopeZero_support_in_rays A geom μ hslope z t0 s u nL emin hν hB hNL hNW
  obtain ⟨head, hhead, c, hc, hse⟩ := hsup hex
  have hhead' : head = coreDep + s • gS + u • gR := Set.mem_singleton_iff.mp hhead
  refine ⟨c, ?_, ?_⟩
  · simpa [closure] using hc
  · calc
      ex = head + c := hse.symm
      _ = (coreDep + s • gS + u • gR) + c := by rw [hhead']
      _ = core + s • gS + u • gR + c := by rw [hcore]

/-- A live shifted monomial that meets an exponent carries a bounded charge representation. -/
private theorem small_live_hit_data
    (J : MixedSmallCostControl S)
    (A : PrimitiveFlagMap (.mixed S C) D) (geom : MixedUnbalancedGeometry A 0)
    (w p : ℕ) (ν : mixedTreeChargeSet S (0 : ℝ)) (B : ℚ) (l : ℕ) (ei : ℤ)
    (hlive : ∃ T : OrderedMixedTree S, (ν : ℝ) ∈ mixedMainCharges T.cost 0 ∧
      mixedSeparatedCoefficient T.cost 0 (ν : ℝ) B l ei ≠ 0)
    {ex : Hilbert16.Retest.FlagExponent m}
    (hex : ex ∈ Function.support (mixedMonomialArray A
      (smallShiftAll (mixedSeparatedMonomial (S := S) (0 : ℝ) (some (ν, B, l, ei))) w p)).coeff) :
    let base := mixedSeparatedMonomial (S := S) (0 : ℝ) (some (ν, B, l, ei))
    let μ := smallShiftAll base w p
    let den : ℝ := (mixedRateDenominator S : ℝ)
    let t0 : ℕ → ℤ := fun z => ⌈-(mixedNegativeSlopeConstant S * (z : ℝ))⌉
    let lMax : ℕ → ℕ := fun z => ⌊2 * ((z : ℝ) / den) / S.fastLower⌋₊
    let emin : ℕ → ℤ := fun z => -((lMax z + 1 : ℕ) : ℤ) - (w : ℤ)
    let lo : ℕ → ℤ := fun _ => -(2 * (w : ℤ))
    let hi : ℕ → ℤ := fun z => (lMax z : ℤ)
    let rL := geom.primaryIndex 0
    let rW := geom.primaryIndex 1
    let gS := exponentOfCoordinates m ((1 / den) • (A.primary rW).coefficient)
    let gR := exponentOfCoordinates m (F.coefficient geom.ratioNode)
    let EL := smallCorrectionAlphabet
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rL)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rL))
    let EW := smallCorrectionAlphabet
      (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rW)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rW))
    let closure :=
      (AddSubmonoid.closure (EL ∪ EW) : Set (Hilbert16.Retest.FlagExponent m))
    let core : ℕ → ℤ → Hilbert16.Retest.FlagExponent m := fun z l' =>
      z • exponentOfCoordinates m ((1 / den) • (A.primary rL).coefficient) +
        exponentOfCoordinates m ((((t0 z : ℤ) : ℝ) / den) • (A.primary rW).coefficient) +
        (-l') • exponentOfCoordinates m (F.coefficient (geom.leadingNode 0)) +
        emin z • gR
    ∃ (z : ℕ) (s : ℕ) (u : ℕ), (ν : ℝ) = (z : ℝ) / den ∧
      (B : ℝ) = (((t0 z : ℤ) : ℝ) / den + (s : ℝ) / den) ∧
      lo z ≤ smallNetL μ + smallNetW μ ∧ smallNetL μ + smallNetW μ ≤ hi z ∧
      smallNetW μ = emin z + (u : ℤ) ∧
      smallNetW μ ≤ ei ∧ ei ≤ smallNetW μ + (w : ℤ) ∧
      smallNetL μ ≤ (l : ℤ) - ei ∧ (l : ℤ) - ei ≤ smallNetL μ + (w : ℤ) ∧
      ∃ c, c ∈ closure ∧
        ex = core z (smallNetL μ + smallNetW μ) + s • gS + u • gR + c := by
  intro base μ den t0 lMax emin lo hi rL rW gS gR EL EW closure core
  obtain ⟨T, _, hcoeff⟩ := hlive
  have hliveB := small_live_bounds J T (ν : ℝ) B l ei hcoeff
  obtain ⟨j, hj⟩ := hliveB.2.2
  have hmem : j ∈ mixedCollisionCluster T.cost 0 (ν : ℝ) ∧ (T.cost j).2 = B := by
    simpa [mixedSlopeGroup] using hj
  have hmain : mixedMainCost T.cost 0 j = (ν : ℝ) := by
    simpa [mixedCollisionCluster] using hmem.1
  obtain ⟨z, hz⟩ := small_mainCost_nat J T j
  have hνz : (ν : ℝ) = (z : ℝ) / den := by
    rw [← hmain, hz]
  have hcost1 : ((T.cost j).1 : ℝ) = (z : ℝ) / den := by
    have hmain1 : mixedMainCost T.cost 0 j = ((T.cost j).1 : ℝ) := by
      simp [mixedMainCost]
    rw [← hmain1, hmain, hνz]
  obtain ⟨s, hs⟩ := small_slope_excess J T j
  have ht0 : ⌈-(mixedNegativeSlopeConstant S * ((T.cost j).1 : ℝ)) *
      (mixedRateDenominator S : ℝ)⌉ = t0 z := by
    dsimp [t0]
    exact small_slope_ceil_of_charge J z ((T.cost j).1 : ℝ) (by rw [hcost1])
  have hrawNet := small_shifted_some_net_bounds w p ν B l ei
  have hnet := by
    dsimp [base, μ] at hrawNet
    exact hrawNet
  obtain ⟨hslope, hr0, hr1, hWle, hWge, _, _⟩ := hnet
  have hlMax : l ≤ lMax z := by
    dsimp [lMax]
    rw [← hνz]
    exact hliveB.1
  have hemin0 : -((lMax z + 1 : ℕ) : ℤ) ≤ ei := by
    dsimp [lMax]
    rw [← hνz]
    exact hliveB.2.1
  have hrawClock := small_shifted_some_clock_interval w p ν B l ei (lMax z)
    (-((lMax z + 1 : ℕ) : ℤ)) hlMax hemin0
  have hclock := by
    dsimp [base, μ] at hrawClock
    exact hrawClock
  have hνμ : μ.rate 0 = (z : ℝ) / (mixedRateDenominator S : ℝ) := by
    rw [hr0, hνz]
  have hBμ : μ.rate 1 = (((t0 z : ℤ) : ℝ) / (mixedRateDenominator S : ℝ) +
      (s : ℝ) / (mixedRateDenominator S : ℝ)) := by
    rw [hr1]
    have hcast : (B : ℝ) = ((T.cost j).2 : ℝ) := by exact_mod_cast hmem.2.symm
    rw [hcast, hs, ht0]
    try rfl
  have hNW : smallNetW μ = emin z + (((smallNetW μ - emin z).toNat : ℕ) : ℤ) := hclock.2.2.2
  have hl' : lo z ≤ smallNetL μ + smallNetW μ ∧ smallNetL μ + smallNetW μ ≤ hi z := by
    dsimp [lo, hi]
    exact ⟨hclock.1, hclock.2.1⟩
  have hbase := by
    simpa [base] using small_some_base_net ν B l ei
  obtain ⟨hLnear, hLfar, _, _, _, _⟩ := smallShiftAll_net base w p
  have hLlo : smallNetL μ ≤ (l : ℤ) - ei := by
    rw [← hbase.1]
    exact hLnear
  have hLhi : (l : ℤ) - ei ≤ smallNetL μ + (w : ℤ) := by
    rw [← hbase.1]
    exact hLfar
  have hBreal : (B : ℝ) = (((t0 z : ℤ) : ℝ) / den + (s : ℝ) / den) := by
    rw [← hBμ, hr1]
  refine ⟨z, s, (smallNetW μ - emin z).toNat, hνz, hBreal, hl'.1, hl'.2, hNW, hWle, hWge,
    hLlo, hLhi, ?_⟩
  have hhit := small_slopeZero_hit_equation A geom μ hslope z (t0 z) s
    (smallNetW μ - emin z).toNat (smallNetL μ + smallNetW μ) (emin z) hνμ hBμ rfl hNW hex
  dsimp only [] at hhit
  exact hhit

/-- Parameters whose base index lies in a finite set of numerals are finite. -/
private theorem small_digit_preimage_finite (w : ℕ) {Q : Set ℕ} (hQ : Q.Finite) :
    {p : ℕ | p / 11 ^ w ∈ Q}.Finite := by
  refine (hQ.biUnion (fun q _ => small_digit_fiber_finite w q)).subset ?_
  intro p hp
  exact Set.mem_iUnion₂.mpr ⟨p / 11 ^ w, hp, rfl⟩

/-- Separated indices with a fixed charge, a fixed slope, and clock powers in a window are finite. -/
private theorem small_some_index_finite (νr Br : ℝ) (loL hiL loW hiW : ℤ) :
    {idx : MixedSeparatedIndex S (0 : ℝ) |
      ∃ (ν : mixedTreeChargeSet S (0 : ℝ)) (B : ℚ) (l : ℕ) (ei : ℤ),
        idx = some ⟨ν, B, l, ei⟩ ∧ (ν : ℝ) = νr ∧ (B : ℝ) = Br ∧
          loW ≤ ei ∧ ei ≤ hiW ∧ loL ≤ (l : ℤ) - ei ∧ (l : ℤ) - ei ≤ hiL}.Finite := by
  have hprod :
      (({ν : mixedTreeChargeSet S (0 : ℝ) | (ν : ℝ) = νr} ×ˢ {B : ℚ | (B : ℝ) = Br}) ×ˢ
        {t : ℕ × ℤ | loW ≤ t.2 ∧ t.2 ≤ hiW ∧
          loL ≤ (t.1 : ℤ) - t.2 ∧ (t.1 : ℤ) - t.2 ≤ hiL}).Finite :=
    ((small_charge_real_fiber (S := S) νr).prod (small_rat_real_fiber Br)).prod
      (small_net_window_finite loL hiL loW hiW)
  refine (hprod.image (fun x =>
      (some ⟨x.1.1, x.1.2, x.2.1, x.2.2⟩ : MixedSeparatedIndex S (0 : ℝ)))).subset ?_
  intro idx hidx
  obtain ⟨ν, B, l, ei, rfl, hν, hB, hWlo, hWhi, hLlo, hLhi⟩ := hidx
  refine ⟨((ν, B), (l, ei)), ?_, rfl⟩
  refine (Set.mem_prod).2 ⟨(Set.mem_prod).2 ⟨hν, hB⟩, ?_⟩
  exact ⟨hWlo, ⟨hWhi, ⟨hLlo, hLhi⟩⟩⟩

/-- Each exponent meets finitely many jet parameters. -/
private theorem small_jet_fiber_finite
    (reg : MixedRegime) (hreg : reg.order = .lt)
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg)
    (word : List (Fin a)) (sign : Bool) (ex : Hilbert16.Retest.FlagExponent m) :
    {p : ℕ | (mixedTerm (mixedRecipeJet C.layout word (mixedSeparatedRecipe C (0 : ℝ)))
      A sign p).coeff ex ≠ 0}.Finite := by
  classical
  have hord : reg.order = unbalancedMixedOrder 0 := by
    simpa [unbalancedMixedOrder] using hreg
  obtain ⟨geom⟩ := nonempty_mixedUnbalancedGeometry A 0 reg hord hA
  let J := mixedSmallCostControl (mixedSmall_rateData_of_geometry geom)
  let w := word.length
  let ρ := mixedRecipeJet C.layout word (mixedSeparatedRecipe C (0 : ℝ))
  let den : ℝ := (mixedRateDenominator S : ℝ)
  let t0 : ℕ → ℤ := fun z => ⌈-(mixedNegativeSlopeConstant S * (z : ℝ))⌉
  let lMax : ℕ → ℕ := fun z => ⌊2 * ((z : ℝ) / den) / S.fastLower⌋₊
  let emin : ℕ → ℤ := fun z => -((lMax z + 1 : ℕ) : ℤ) - (w : ℤ)
  let lo : ℕ → ℤ := fun _ => -(2 * (w : ℤ))
  let hi : ℕ → ℤ := fun z => (lMax z : ℤ)
  let rL := geom.primaryIndex 0
  let rW := geom.primaryIndex 1
  let gS := exponentOfCoordinates m ((1 / den) • (A.primary rW).coefficient)
  let gR := exponentOfCoordinates m (F.coefficient geom.ratioNode)
  let EL := smallCorrectionAlphabet
    (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rL)))))
    (formalClock D (ClockExpression.primary (primary := A.primary) rL))
  let EW := smallCorrectionAlphabet
    (exponentOfCoordinates m (-(F.coefficient (smallPrimaryLead (A.primary rW)))))
    (formalClock D (ClockExpression.primary (primary := A.primary) rW))
  let closure :=
    (AddSubmonoid.closure (EL ∪ EW) : Set (Hilbert16.Retest.FlagExponent m))
  let core : ℕ → ℤ → Hilbert16.Retest.FlagExponent m := fun z l' =>
    z • exponentOfCoordinates m ((1 / den) • (A.primary rL).coefficient) +
      exponentOfCoordinates m ((((t0 z : ℤ) : ℝ) / den) • (A.primary rW).coefficient) +
      (-l') • exponentOfCoordinates m (F.coefficient (geom.leadingNode 0)) +
      emin z • gR
  let box : ℕ → Set (Hilbert16.Retest.FlagExponent m) := fun z =>
    ⋃ l' ∈ Set.Icc (lo z) (hi z),
      ({core z l'} : Set (Hilbert16.Retest.FlagExponent m)) +
        ({x | ∃ n : ℕ, x = n • gS} +
          ({x | ∃ n : ℕ, x = n • gR} + closure))
  by_cases hbox : ∃ z : ℕ, ex ∈ box z
  · obtain ⟨z, hz⟩ := hbox
    let RepIdx := {l' : ℤ // l' ∈ Set.Icc (lo z) (hi z)} ×
      (((Unit × ℕ) × ℕ) × {c : Hilbert16.Retest.FlagExponent m // c ∈ closure})
    let Rep : Set RepIdx :=
      {p | core z p.1.1 + p.2.1.1.2 • gS + p.2.1.2 • gR + p.2.2.1 = ex}
    have hRep : Rep.Finite := by
      have hraw := small_clockBox_rep_fiber J A geom z (t0 z) (emin z) (lo z) (hi z) ex
      dsimp only [] at hraw
      exact hraw
    let project : RepIdx → ℕ × ℕ × ℤ := fun p => (p.2.1.1.2, p.2.1.2, p.1.1)
    have hTri : (project '' Rep).Finite := hRep.image project
    let idxOf : ℕ × ℕ × ℤ → Set (MixedSeparatedIndex S (0 : ℝ)) := fun t =>
      {idx | ∃ (ν : mixedTreeChargeSet S (0 : ℝ)) (B : ℚ) (l : ℕ) (ei : ℤ),
        idx = some ⟨ν, B, l, ei⟩ ∧ (ν : ℝ) = (z : ℝ) / den ∧
          (B : ℝ) = (((t0 z : ℤ) : ℝ) / den + ((t.1 : ℕ) : ℝ) / den) ∧
          emin z + (t.2.1 : ℤ) ≤ ei ∧ ei ≤ emin z + (t.2.1 : ℤ) + (w : ℤ) ∧
          t.2.2 - (emin z + (t.2.1 : ℤ)) ≤ (l : ℤ) - ei ∧
          (l : ℤ) - ei ≤ t.2.2 - (emin z + (t.2.1 : ℤ)) + (w : ℤ)}
    have hIdx : ∀ t, (idxOf t).Finite := fun t =>
      small_some_index_finite ((z : ℝ) / den)
        ((((t0 z : ℤ) : ℝ) / den) + ((t.1 : ℕ) : ℝ) / den)
        (t.2.2 - (emin z + (t.2.1 : ℤ)))
        (t.2.2 - (emin z + (t.2.1 : ℤ)) + (w : ℤ))
        (emin z + (t.2.1 : ℤ))
        (emin z + (t.2.1 : ℤ) + (w : ℤ))
    let Allowed : Set (MixedSeparatedIndex S (0 : ℝ)) :=
      insert none (⋃ t ∈ project '' Rep, idxOf t)
    have hAllowed : Allowed.Finite :=
      (Set.finite_singleton none).union (hTri.biUnion fun t _ => hIdx t)
    let Q : Set ℕ := mixedSeparatedNumbering S (0 : ℝ) '' Allowed
    have hQ : Q.Finite := hAllowed.image _
    refine (small_digit_preimage_finite w hQ).subset ?_
    intro p hp
    let q := p / 11 ^ w
    have he : ex ∈ Function.support (mixedTerm ρ A sign p).coeff := hp
    have hcoeff : ¬ ∀ xb oL oW, ρ.coefficient sign p xb oL oW = 0 := by
      intro hall
      exact hp (small_term_coeff_at_of_zero ρ A sign p hall ex)
    have hbase : ¬ ∀ xb oL oW,
        (mixedSeparatedRecipe C (0 : ℝ)).coefficient sign q xb oL oW = 0 := by
      intro hall
      exact hcoeff (small_jet_coeff_zero C.layout word (mixedSeparatedRecipe C (0 : ℝ)) sign p hall)
    have hmon : ex ∈ Function.support (mixedMonomialArray A (ρ.monomial sign p)).coeff :=
      small_term_mem_monomial_support ρ A sign p he
    have hjet := small_jet_monomial C.layout word (mixedSeparatedRecipe C (0 : ℝ)) sign p
    have hshift : ex ∈ Function.support (mixedMonomialArray A
        (smallShiftAll ((mixedSeparatedRecipe C (0 : ℝ)).monomial sign q) w p)).coeff :=
      small_monomialArray_support_congr A _ _ hjet hmon
    have hmem : q ∈ Q := by
      have hpack := fun
          (pack : ∃ idx : MixedSeparatedIndex S (0 : ℝ),
            mixedSeparatedNumbering S (0 : ℝ) idx = q ∧ smallIndexLive idx ∧
              (mixedSeparatedRecipe C (0 : ℝ)).monomial sign q =
                mixedSeparatedMonomial (S := S) (0 : ℝ) idx) =>
        show q ∈ Q from by
        obtain ⟨idx, hnum, hlive, heq⟩ := pack
        have hidxAllowed : idx ∈ Allowed := by
          cases idx with
          | none =>
              exact Set.mem_insert none _
          | some val =>
              obtain ⟨ν, B, l, ei⟩ := val
              dsimp [smallIndexLive] at hlive
              have hshiftEq := congrArg (fun μ => smallShiftAll μ w p) heq
              have hexμ : ex ∈ Function.support (mixedMonomialArray A
                  (smallShiftAll (mixedSeparatedMonomial (S := S) (0 : ℝ)
                    (some (ν, B, l, ei))) w p)).coeff :=
                small_monomialArray_support_congr A _ _ hshiftEq hshift
              have hdata := small_live_hit_data J A geom w p ν B l ei hlive hexμ
              dsimp only [] at hdata
              obtain ⟨z', s, u, hpackD⟩ := hdata
              obtain ⟨hνz, hBs, hlolo, hlohi, hNW, hWlo, hWhi, hLlo, hLhi, hrest⟩ := hpackD
              obtain ⟨c, hc, hse⟩ := hrest
              let μ0 := smallShiftAll
                (mixedSeparatedMonomial (S := S) (0 : ℝ) (some (ν, B, l, ei))) w p
              let l' : ℤ := smallNetL μ0 + smallNetW μ0
              have hz' : ex ∈ box z' := by
                refine Set.mem_iUnion₂.mpr ⟨l', ⟨hlolo, hlohi⟩, ?_⟩
                refine ⟨core z' l', Set.mem_singleton _, s • gS + (u • gR + c), ?_, ?_⟩
                · refine ⟨s • gS, ⟨s, rfl⟩, u • gR + c, ?_, rfl⟩
                  exact ⟨u • gR, ⟨u, rfl⟩, c, hc, rfl⟩
                · have hsum : core z' l' + (s • gS + (u • gR + c)) =
                      core z' l' + s • gS + u • gR + c := by abel
                  exact hsum.trans hse.symm
              have hzEq : z = z' :=
                small_box_numerator_unique J A geom t0 emin lo hi ex hz hz'
              rw [← hzEq] at hνz hBs hlohi hNW hse
              have htri : (s, u, l') ∈ project '' Rep := by
                refine ⟨⟨⟨l', ⟨hlolo, hlohi⟩⟩, ⟨⟨⟨(), s⟩, u⟩, ⟨c, hc⟩⟩⟩, ?_, rfl⟩
                exact hse.symm
              have hnetL : smallNetL μ0 = l' - (emin z + (u : ℤ)) := by
                have hsub : smallNetL μ0 = l' - smallNetW μ0 := by
                  dsimp [l']
                  ring
                rw [hsub, hNW]
              have hWlo' : emin z + (u : ℤ) ≤ ei := by
                rw [← hNW]
                exact hWlo
              have hWhi' : ei ≤ emin z + (u : ℤ) + (w : ℤ) := by
                rw [← hNW]
                exact hWhi
              have hLlo' : l' - (emin z + (u : ℤ)) ≤ (l : ℤ) - ei := by
                rw [← hnetL]
                exact hLlo
              have hLhi' : (l : ℤ) - ei ≤ l' - (emin z + (u : ℤ)) + (w : ℤ) := by
                rw [← hnetL]
                exact hLhi
              have hidx : some ⟨ν, B, l, ei⟩ ∈ idxOf (s, u, l') :=
                ⟨ν, B, l, ei, rfl, hνz, hBs, hWlo', hWhi', hLlo', hLhi'⟩
              exact Set.mem_insert_of_mem none
                (Set.mem_iUnion₂.mpr ⟨(s, u, l'), htri, hidx⟩)
        exact ⟨idx, hidxAllowed, hnum⟩
      exact hpack (small_separated_index_of_coeff sign q hbase)
    simpa [q] using hmem
  · refine Set.finite_empty.subset ?_
    intro p hp
    have he : ex ∈ Function.support (mixedTerm ρ A sign p).coeff := hp
    have hin := small_one_term_in_shifted_boxes J A geom word sign p ex he
    dsimp only [] at hin
    obtain ⟨z, _, hz⟩ := Set.mem_iUnion₂.mp hin
    exact hbox ⟨z, hz⟩

/- Proof sketch (sketch step (2) of `mixedSmallRecipe_admissible`, Pending/SmallAdmissible.lean; larger, split freely).
The gap slopes `B` are NOT bounded by the charge here: slow layers (intercept `0`, slope `> 0`, allowed by
`MixedSpec.zero_limit_rates`, `08-mixed.tex:21–23`) add to `B` and not to `ν`. Count through the exponents instead.
`g := (nonempty_mixedUnbalancedGeometry A 0 reg hreg hA).some` (UnbalancedGeometry.lean): leading nodes `i` of `L`, `n` of `W`
(`i < n`), ratio node `k` with `log_row_tie : F_i = F_n + F_k`; rate data `mixedSmall_rateData_of_geometry g` and
`J := mixedSmallCostControl _` (SmallCostGeometry.lean): `J.lattice` (costs in `ℤ / D`), `J.negative_slope`
(`B ≥ -K ν`), `J.main_pair` (cluster size `≤ 2ν / fastLower + 1`). A base term `e^{-νL - BW} L^{l-e} W^e = L^l (W/L)^e e^{-νL - BW}`
has its array supported on `ν c_L + B c_W - l F_i + e F_k + μ` (`W/L = (A_W/A_L) e^{b} Z_k⁻¹ · unit` by the tie; `μ` in the
monoid of the `Θ`-exponents of both clocks; `mixedMonomialArray`, `formalClock`, `formalDetuning A 0 = formalClock W`).
(1) `F` is strictly upper triangular (`FlagSignature.triangular`), so every clock-power and monoid exponent vanishes at node
`i`, and `c_W(i) = 0`: the node-`i` entry is `ν c_L(i)`, which fixes `ν`. (2) For that `ν`, `l` is bounded by the cluster size,
and `e ≥ -|J|`, `B ≥ -K ν` on the lattice: `(B + K ν) c_W + (e + |J|) F_k + μ` is a combination of the lexicographically
positive exponents `c_W / D`, `F_k` (`FlagSignature.leading` at the dependent node `k`) and the monoid generators with natural
multiplicities, so a fixed remainder has finitely many representations (the first-index induction of
`FlagPresentation.matches_finite`). Derivative pieces (`mixedRecipeDerivative`, eleven per term) shift exponents by fixed
clock powers and keep this. Model: `fastFormalFamily_summable` (Pending/FastFormalFamily.lean).
Source: `08-mixed.tex:21–23,105–127,519–560,1138–1183`. -/
/-- Summability of the formal families of the ambient jets of the separated recipe along a flag
substitution in the `lt` ratio regime. The fast-recipe analogue is `fastFormalFamily_summable`
with `fastRecipeJet_summable_of_envelopes`. -/
theorem mixedSmall_recipe_summable {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b} (C : MixedCertificate K S)
    (reg : MixedRegime) (hreg : reg.order = .lt) (A : PrimitiveFlagMap (.mixed S C) D)
    (hA : mixedRegime A = reg) (word : List (Fin a)) :
    ∀ sign, FlagFamilySummable (mixedTerm (mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)) A sign) := by
  intro sign
  constructor
  · exact small_jet_term_support_prefixLeftFinite reg hreg A hA word sign
  · intro ex
    exact small_jet_fiber_finite reg hreg A hA word sign ex

end Hilbert16.MixedLayers
