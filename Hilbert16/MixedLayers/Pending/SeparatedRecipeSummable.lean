import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.HomogeneousCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.ContourPieces
import Hilbert16.MixedLayers.Pending.MixedChartPieces
import Hilbert16.MixedLayers.Pending.RegimeFacts
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.TerminalRecipe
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
/-! # Summability of the separated recipe jets -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {D : RealFlagCoordinates F n b}

private theorem sep_exponentOfCoordinates_add (x y : Space m) :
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

private theorem sep_exponentOfCoordinates_neg (x : Space m) :
    exponentOfCoordinates m (-x) = -exponentOfCoordinates m x := by
  have hsum : exponentOfCoordinates m (-x) + exponentOfCoordinates m x = 0 := by
    rw [← sep_exponentOfCoordinates_add]
    simp [exponentOfCoordinates_zero]
  exact (eq_neg_iff_add_eq_zero).2 hsum

private theorem sep_exponentOfCoordinates_sub (x y : Space m) :
    exponentOfCoordinates m (x - y) =
      exponentOfCoordinates m x - exponentOfCoordinates m y := by
  rw [sub_eq_add_neg, sep_exponentOfCoordinates_add, sep_exponentOfCoordinates_neg,
    sub_eq_add_neg]

private theorem sep_exponentOfCoordinates_nat_smul (q : ℕ) (x : Space m) :
    exponentOfCoordinates m ((q : ℝ) • x) = q • exponentOfCoordinates m x := by
  induction q with
  | zero => simp [exponentOfCoordinates_zero]
  | succ q ih =>
      rw [Nat.cast_succ, add_smul, sep_exponentOfCoordinates_add, ih]
      simp only [one_smul]
      rw [← succ_nsmul]

private theorem sep_coordinates_add (x y : FlagExponent m) :
    exponentCoordinates m (x + y) = exponentCoordinates m x + exponentCoordinates m y := by
  apply (exponentCoordinateEquiv m).injective
  change exponentOfCoordinates m (exponentCoordinates m (x + y)) =
    exponentOfCoordinates m (exponentCoordinates m x + exponentCoordinates m y)
  rw [exponentOfCoordinates_coordinates, sep_exponentOfCoordinates_add,
    exponentOfCoordinates_coordinates, exponentOfCoordinates_coordinates]

private theorem sep_coordinates_neg (ν : FlagExponent m) :
    exponentCoordinates m (-ν) = -exponentCoordinates m ν := by
  have hleft := exponentOfCoordinates_coordinates m (-ν)
  have hright : exponentOfCoordinates m (-exponentCoordinates m ν) = -ν := by
    rw [sep_exponentOfCoordinates_neg, exponentOfCoordinates_coordinates]
  have h := congrArg (exponentCoordinates m) (hleft.trans hright.symm)
  simpa only [exponentCoordinates_ofCoordinates] using h

private theorem sep_coordinates_zero :
    exponentCoordinates m (0 : FlagExponent m) = 0 := by
  simpa only [exponentOfCoordinates_zero] using
    (exponentCoordinates_ofCoordinates m (0 : Space m))

private theorem sep_coordinates_nsmul (q : ℕ) (e : FlagExponent m) :
    exponentCoordinates m (q • e) = (q : ℝ) • exponentCoordinates m e := by
  induction q with
  | zero => simp [sep_coordinates_zero]
  | succ q ih =>
      rw [succ_nsmul, sep_coordinates_add, ih, Nat.cast_succ, add_smul, one_smul]

private theorem sep_exponentOfCoordinates_pos_of_first_positive :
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
            sep_exponentOfCoordinates_pos_of_first_positive (Fin.tail x) i
              (by change 0 < x (Fin.succ i); exact hi) (by
                intro l hl
                apply hzero (Fin.succ l)
                exact Fin.succ_lt_succ_iff.mpr hl)
          change 0 < toLex (x 0, exponentOfCoordinates m (Fin.tail x))
          rw [hx0]
          exact Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, htail⟩)

private theorem sep_exists_first_positive_of_exponent_pos :
    ∀ {m : ℕ} {ν : FlagExponent m}, 0 < ν →
      ∃ i₀ : Fin m, 0 < exponentCoordinates m ν i₀ ∧
        ∀ j : Fin m, j < i₀ → exponentCoordinates m ν j = 0
  | 0, _, hν => False.elim (lt_irrefl _ hν)
  | m + 1, ν, hν => by
      have hlex : (0 : ℝ ×ₗ FlagExponent m) < ν := hν
      rcases Prod.Lex.lt_iff.mp hlex with hhead | ⟨hhead, htail⟩
      · refine ⟨0, ?_, fun j hj => False.elim (Nat.not_lt_zero j.val hj)⟩
        simpa [exponentCoordinates] using hhead
      · obtain ⟨i₀, hi₀, hzero⟩ := sep_exists_first_positive_of_exponent_pos htail
        refine ⟨i₀.succ, ?_, ?_⟩
        · simpa [exponentCoordinates] using hi₀
        · refine Fin.cases ?_ ?_
          · intro _
            simpa [exponentCoordinates] using hhead.symm
          · intro j hj
            have hj' : j < i₀ := Fin.succ_lt_succ_iff.mp hj
            simpa [exponentCoordinates] using hzero j hj'

private theorem sep_flagSequence_tendsto_exponent_sum
    (S : FlagSequence F) {ν : FlagExponent m} (hν : 0 < ν) :
    Tendsto (fun q => ∑ i, exponentCoordinates m ν i * S.scale q i) atTop atTop := by
  obtain ⟨i₀, hi₀, hbefore⟩ := sep_exists_first_positive_of_exponent_pos hν
  let g : ℕ → ℝ := fun q =>
    ∑ i : Fin m, exponentCoordinates m ν i * (S.scale q i / S.scale q i₀)
  have hterm : ∀ i : Fin m,
      Tendsto (fun q => exponentCoordinates m ν i * (S.scale q i / S.scale q i₀))
        atTop (𝓝 (if i = i₀ then exponentCoordinates m ν i₀ else 0)) := by
    intro i
    rcases lt_trichotomy i i₀ with hlt | rfl | hgt
    · rw [if_neg hlt.ne]
      simp [hbefore i hlt]
    · rw [if_pos rfl]
      have hdiv : (fun q => exponentCoordinates m ν i * (S.scale q i / S.scale q i)) =
          fun _ => exponentCoordinates m ν i := by
        ext q
        rw [div_self (S.positive q i).ne', mul_one]
      rw [hdiv]
      exact tendsto_const_nhds
    · rw [if_neg hgt.ne']
      simpa using (S.hierarchy i₀ i hgt).const_mul (exponentCoordinates m ν i)
  have hg : Tendsto g atTop (𝓝 (exponentCoordinates m ν i₀)) := by
    simpa [g] using tendsto_finset_sum Finset.univ (fun i _ => hterm i)
  have hmul : Tendsto (fun q => S.scale q i₀ * g q) atTop atTop :=
    (S.diverges i₀).atTop_mul_pos hi₀ hg
  refine hmul.congr fun q => ?_
  dsimp [g]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hne : S.scale q i₀ ≠ 0 := (S.positive q i₀).ne'
  calc
    S.scale q i₀ * (exponentCoordinates m ν i * (S.scale q i / S.scale q i₀))
        = exponentCoordinates m ν i *
            (S.scale q i₀ * (S.scale q i / S.scale q i₀)) := by ring
    _ = exponentCoordinates m ν i * S.scale q i := by rw [mul_div_cancel₀ _ hne]

private theorem sep_reference_log_scale (q : ℕ) (i : Fin m)
    (hi : i ∉ Set.range F.freeNode) :
    Real.log (D.flag.scale q i) =
      (∑ l, F.coefficient i l * D.flag.scale q l) + D.flag.background q i := by
  let t : Space n := fun l => D.reference q (Fin.castAdd k l)
  let S : Space k := fun l => D.reference q (Fin.natAdd n l)
  have happend : Fin.append t S = D.reference q := Fin.append_castAdd_natAdd (f := D.reference q)
  have hscale (l : Fin m) : D.scale (Fin.append t S) l = D.flag.scale q l := by
    calc
      D.scale (Fin.append t S) l = D.scale (D.reference q) l := by rw [happend]
      _ = D.flag.scale q l := congrFun (D.reference_scale q).symm l
  have hbackground (l : Fin m) : D.background t l = D.flag.background q l := by
    exact congrFun (D.reference_background q).symm l
  calc
    Real.log (D.flag.scale q i) = Real.log (D.scale (Fin.append t S) i) := by
      rw [← hscale]
    _ = (∑ l, F.coefficient i l * D.scale (Fin.append t S) l) + D.background t i :=
      D.dependency t (D.reference_ordinary q) S (D.reference_free q) i hi
    _ = (∑ l, F.coefficient i l * D.flag.scale q l) + D.flag.background q i := by
      rw [hbackground]
      congr 1
      apply Finset.sum_congr rfl
      intro l _
      rw [hscale]

private theorem sep_scale_gap_positive (D : RealFlagCoordinates F n b) (i₀ j : Fin m)
    (hij : i₀ < j) (hi₀ : i₀ ∉ Set.range F.freeNode) (hj : j ∉ Set.range F.freeNode) :
    0 < exponentOfCoordinates m (F.coefficient i₀ - F.coefficient j) := by
  let ν := exponentOfCoordinates m (F.coefficient i₀ - F.coefficient j)
  let μ := -ν
  have hcoord : exponentCoordinates m ν = F.coefficient i₀ - F.coefficient j := by
    simp [ν]
  have hcoordNeg : exponentCoordinates m μ = F.coefficient j - F.coefficient i₀ := by
    dsimp [μ]
    rw [sep_coordinates_neg, hcoord]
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
            have hlogj := sep_reference_log_scale (D := D) q j hj
            have hlogi := sep_reference_log_scale (D := D) q i₀ hi₀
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
  have hμ : 0 ≤ μ := by
    dsimp [μ]
    exact neg_nonneg.mpr hνle
  have hsum_nonneg : ∀ᶠ q in atTop,
      0 ≤ ∑ l, exponentCoordinates m μ l * D.flag.scale q l := by
    by_cases hμ0 : μ = 0
    · have hcoordZero : exponentCoordinates m μ = 0 := by
        rw [hμ0]
        exact sep_coordinates_zero
      exact Eventually.of_forall fun q => by simp [hcoordZero]
    · have hμpos : 0 < μ := lt_of_le_of_ne hμ (Ne.symm hμ0)
      exact (sep_flagSequence_tendsto_exponent_sum D.flag hμpos).eventually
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

private def sepPrimaryLead (P : PrimaryCombination D) : Fin m :=
  Classical.choose P.positive_leading

private theorem sepPrimaryLead_spec (P : PrimaryCombination D) :
    0 < P.coefficient (sepPrimaryLead P) ∧
      ∀ j, j < sepPrimaryLead P → P.coefficient j = 0 :=
  Classical.choose_spec P.positive_leading

private theorem sep_leadIndex_eq_primaryLead (P : PrimaryCombination D) :
    leadIndex P.coefficient = (sepPrimaryLead P : WithTop (Fin m)) := by
  classical
  let i₀ := sepPrimaryLead P
  let s := Finset.univ.filter fun i : Fin m => P.coefficient i ≠ 0
  have hi₀ : i₀ ∈ s := by
    simp [s, i₀, ne_of_gt (sepPrimaryLead_spec P).1]
  have hLower : (i₀ : WithTop (Fin m)) ≤ s.min := by
    apply Finset.le_min
    intro i hi
    have hci : P.coefficient i ≠ 0 := (Finset.mem_filter.mp hi).2
    by_contra hnot
    have hnot' : ¬ sepPrimaryLead P ≤ i := by simpa using hnot
    exact hci ((sepPrimaryLead_spec P).2 i (lt_of_not_ge hnot'))
  have hUpper : s.min ≤ (i₀ : WithTop (Fin m)) := Finset.min_le hi₀
  unfold leadIndex
  dsimp [s, i₀] at hLower hUpper ⊢
  exact le_antisymm hUpper hLower

private theorem sep_clockExpression_primary {S : MixedSpec} {C : MixedCertificate K S}
    (A : PrimitiveFlagMap (.mixed S C) D) (j : Fin 2)
    (hprim : (A.clockExpression j).IsPrimary) :
    ∃ r, A.clockExpression j = .primary r := by
  cases hclock : A.clockExpression j with
  | primary r => exact ⟨r, rfl⟩
  | ordinary v => simp [ClockExpression.IsPrimary, hclock] at hprim

private theorem sep_mixed_leads_eq {S : MixedSpec} {C : MixedCertificate K S}
    (reg : MixedRegime) (hreg : reg.order = .eq)
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg) :
    ∃ rL rW, A.clockExpression 0 = .primary rL ∧ A.clockExpression 1 = .primary rW ∧
      sepPrimaryLead (A.primary rL) = sepPrimaryLead (A.primary rW) := by
  have hprim0 : (A.clockExpression 0).IsPrimary := A.large_clock_regime.1
  have hprim1 : (A.clockExpression 1).IsPrimary := A.large_clock_regime.2.1
  obtain ⟨rL, hrL⟩ := sep_clockExpression_primary A 0 hprim0
  obtain ⟨rW, hrW⟩ := sep_clockExpression_primary A 1 hprim1
  have hidxL : leadIndex (clockCoefficient (A.clockExpression 0)) =
      (sepPrimaryLead (A.primary rL) : WithTop (Fin m)) := by
    rw [hrL]
    exact sep_leadIndex_eq_primaryLead (A.primary rL)
  have hidxW : leadIndex (clockCoefficient (A.clockExpression 1)) =
      (sepPrimaryLead (A.primary rW) : WithTop (Fin m)) := by
    rw [hrW]
    exact sep_leadIndex_eq_primaryLead (A.primary rW)
  have hcompare : compare (leadIndex (clockCoefficient (A.clockExpression 0)))
      (leadIndex (clockCoefficient (A.clockExpression 1))) = .eq := by
    have h := congrArg MixedRegime.order hA
    change compare (leadIndex (clockCoefficient (A.clockExpression 0)))
      (leadIndex (clockCoefficient (A.clockExpression 1))) = reg.order at h
    rw [hreg] at h
    exact h
  rw [hidxL, hidxW] at hcompare
  have hnodes : sepPrimaryLead (A.primary rL) = sepPrimaryLead (A.primary rW) :=
    WithTop.coe_inj.mp (compare_eq_iff_eq.mp hcompare)
  exact ⟨rL, rW, hrL, hrW, hnodes⟩

private noncomputable def sepClockTermGerm (P : PrimaryCombination D) (i : Fin m) :
    ComplexOrdinaryGerm b :=
  ordinaryGermAt b (fun _ => ((P.coefficient i : ℝ) : ℂ)) *
    ordinaryGermAt b (fun t => (Real.exp (D.background t i) : ℂ))

private theorem sep_clockTerm_eq_single (P : PrimaryCombination D) (i : Fin m) :
    flagConstant m (fun _ => ((P.coefficient i : ℝ) : ℂ)) * formalScale D i =
      CoefficientArray.single (exponentOfCoordinates m (-(F.coefficient i)))
        (sepClockTermGerm P i) := by
  let cG : ComplexOrdinaryGerm b := ordinaryGermAt b (fun _ => ((P.coefficient i : ℝ) : ℂ))
  let bG : ComplexOrdinaryGerm b :=
    ordinaryGermAt b (fun t => (Real.exp (D.background t i) : ℂ))
  let g : FlagExponent m := exponentOfCoordinates m (-(F.coefficient i))
  change CoefficientArray.constantHom m _ cG *
      (CoefficientArray.monomial g * CoefficientArray.constantHom m _ bG) =
    CoefficientArray.single g (cG * bG)
  calc
    CoefficientArray.constantHom m _ cG *
        (CoefficientArray.monomial g * CoefficientArray.constantHom m _ bG) =
        CoefficientArray.monomial g *
          (CoefficientArray.constantHom m _ cG * CoefficientArray.constantHom m _ bG) := by ring
    _ = CoefficientArray.monomial g * CoefficientArray.constantHom m _ (cG * bG) := by
      rw [← map_mul]
    _ = CoefficientArray.single g (cG * bG) :=
      (CoefficientArray.single_eq_monomial_mul_constant g (cG * bG)).symm

private noncomputable def sepClockTerm (P : PrimaryCombination D) (i : Fin m) :
    FlagArray m n b :=
  CoefficientArray.single (exponentOfCoordinates m (-(F.coefficient i))) (sepClockTermGerm P i)

private theorem sep_primaryClock_eq_sum {r : ℕ} (primary : Fin r → PrimaryCombination D)
    (j : Fin r) :
    formalClock D (ClockExpression.primary (primary := primary) j) =
      (∑ i : Fin m, sepClockTerm (primary j) i) +
        CoefficientArray.single 0 (ordinaryGermAt b
          (fun t => (((primary j).ordinary.value t : ℝ) : ℂ))) := by
  change (∑ i : Fin m,
      flagConstant m (fun _ => (((primary j).coefficient i : ℝ) : ℂ)) * formalScale D i) +
        flagConstant m (fun t => (((primary j).ordinary.value t : ℝ) : ℂ)) =
      (∑ i : Fin m, sepClockTerm (primary j) i) +
        CoefficientArray.single 0 (ordinaryGermAt b
          (fun t => (((primary j).ordinary.value t : ℝ) : ℂ)))
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact sep_clockTerm_eq_single (primary j) i

private theorem sep_coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → FlagArray m n b)
    (e : FlagExponent m) :
    (∑ i ∈ s, f i).coeff e = ∑ i ∈ s, (f i).coeff e := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha, CoefficientArray.coeff_add, Pi.add_apply, ih]

private theorem sep_support_finset_sum_subset {ι : Type*} [Fintype ι]
    (f : ι → FlagArray m n b) :
    Function.support (∑ i, f i).coeff ⊆ ⋃ i, Function.support (f i).coeff := by
  classical
  intro e he
  have hcoeff := sep_coeff_finset_sum Finset.univ f e
  change (∑ i, f i).coeff e ≠ 0 at he
  rw [hcoeff] at he
  by_contra hnot
  simp only [Set.mem_iUnion, not_exists] at hnot
  have hzero : ∑ i, (f i).coeff e = 0 := Finset.sum_eq_zero fun i _ => by
    by_contra hne
    exact hnot i (by simpa [Function.mem_support] using hne)
  exact he hzero

private theorem sep_single_support_spec {e g : FlagExponent m} {c : ComplexOrdinaryGerm b}
    (he : e ∈ Function.support (CoefficientArray.single g c).coeff) :
    e = g ∧ c ≠ 0 := by
  change (CoefficientArray.single g c).coeff e ≠ 0 at he
  rw [CoefficientArray.coeff_single] at he
  by_cases h : e = g
  · subst e
    simp at he
    exact ⟨rfl, he⟩
  · simp [h] at he

private theorem sep_ordinaryGermAt_zero :
    ordinaryGermAt b (fun _ : Space n => (0 : ℂ)) = 0 := by
  dsimp [ordinaryGermAt]
  rw [dif_pos analyticAt_const]
  rfl

private theorem sep_primaryClock_support_lower {r : ℕ}
    (primary : Fin r → PrimaryCombination D) (j : Fin r) :
    ∀ e ∈ Function.support (formalClock D (ClockExpression.primary (primary := primary) j)).coeff,
      exponentOfCoordinates m (-(F.coefficient (sepPrimaryLead (primary j)))) ≤ e := by
  let P := primary j
  let i₀ := sepPrimaryLead P
  let g : FlagExponent m := exponentOfCoordinates m (-(F.coefficient i₀))
  have hlead := sepPrimaryLead_spec P
  have hi₀free : i₀ ∉ Set.range F.freeNode := P.primary_logs i₀ (ne_of_gt hlead.1)
  obtain ⟨l, hl, hFpos, hFzero⟩ := F.leading i₀ hi₀free
  have hFlex : 0 < exponentOfCoordinates m (F.coefficient i₀) :=
    sep_exponentOfCoordinates_pos_of_first_positive (F.coefficient i₀) l hFpos hFzero
  have hgneg : g < 0 := by
    dsimp [g]
    rw [sep_exponentOfCoordinates_neg]
    exact neg_neg_of_pos hFlex
  have hdecomp := sep_primaryClock_eq_sum primary j
  intro e he
  rw [hdecomp] at he
  have hparts : e ∈ Function.support (∑ i : Fin m, sepClockTerm P i).coeff ∪
      Function.support (CoefficientArray.single 0
        (ordinaryGermAt b (fun t => ((P.ordinary.value t : ℝ) : ℂ)))).coeff :=
    Function.support_add _ _ he
  rcases hparts with hsum | hord
  · have hsome : ∃ i : Fin m, e ∈ Function.support (sepClockTerm P i).coeff := by
      exact Set.mem_iUnion.mp ((sep_support_finset_sum_subset (sepClockTerm P)) hsum)
    rcases hsome with ⟨i, hi⟩
    have hs := sep_single_support_spec hi
    have hci : P.coefficient i ≠ 0 := by
      intro hzero
      have hc : ordinaryGermAt b (fun _ : Space n => ((P.coefficient i : ℝ) : ℂ)) = 0 := by
        have hf : (fun _ : Space n => ((P.coefficient i : ℝ) : ℂ)) = fun _ => (0 : ℂ) := by
          funext t
          simp [hzero]
        rw [hf, sep_ordinaryGermAt_zero]
      have : sepClockTermGerm P i = 0 := by
        simp [sepClockTermGerm, hc]
      exact hs.2 this
    have hleadle : i₀ ≤ i := by
      by_contra hnot
      have hlt : i < i₀ := lt_of_not_ge hnot
      exact hci (hlead.2 i hlt)
    rcases lt_or_eq_of_le hleadle with hlt | heq
    · have hgap : 0 < exponentOfCoordinates m (F.coefficient i₀ - F.coefficient i) :=
        sep_scale_gap_positive D i₀ i hlt hi₀free (P.primary_logs i hci)
      have hdiff : exponentOfCoordinates m (-(F.coefficient i)) - g =
          exponentOfCoordinates m (F.coefficient i₀ - F.coefficient i) := by
        dsimp [g]
        rw [← sep_exponentOfCoordinates_sub]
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
      exact le_of_eq (by simpa [g, sepClockTerm] using hs.1.symm)
  · have he0 : e = 0 := (sep_single_support_spec hord).1
    subst e
    exact hgneg.le

private theorem sep_primaryClock_leading_coeff {r : ℕ}
    (primary : Fin r → PrimaryCombination D) (j : Fin r) :
    (formalClock D (ClockExpression.primary (primary := primary) j)).coeff
        (exponentOfCoordinates m (-(F.coefficient (sepPrimaryLead (primary j))))) =
      sepClockTermGerm (primary j) (sepPrimaryLead (primary j)) := by
  let P := primary j
  let i₀ := sepPrimaryLead P
  let g : FlagExponent m := exponentOfCoordinates m (-(F.coefficient i₀))
  have hlead := sepPrimaryLead_spec P
  have hi₀free : i₀ ∉ Set.range F.freeNode := P.primary_logs i₀ (ne_of_gt hlead.1)
  have hdecomp := sep_primaryClock_eq_sum primary j
  have hgneg : g < 0 := by
    obtain ⟨l, _, hpos, hzero⟩ := F.leading i₀ hi₀free
    have hFpos : 0 < exponentOfCoordinates m (F.coefficient i₀) :=
      sep_exponentOfCoordinates_pos_of_first_positive (F.coefficient i₀) l hpos hzero
    dsimp [g]
    rw [sep_exponentOfCoordinates_neg]
    exact neg_neg_of_pos hFpos
  have hterm (i : Fin m) :
      (sepClockTerm P i).coeff g = if i = i₀ then sepClockTermGerm P i₀ else 0 := by
    by_cases hie : i = i₀
    · subst i
      simp [sepClockTerm, g]
    · by_cases hci : P.coefficient i = 0
      · have hc : ordinaryGermAt b (fun _ : Space n => ((P.coefficient i : ℝ) : ℂ)) = 0 := by
          have hf : (fun _ : Space n => ((P.coefficient i : ℝ) : ℂ)) = fun _ => (0 : ℂ) := by
            funext t
            simp [hci]
          rw [hf, sep_ordinaryGermAt_zero]
        have hgi : sepClockTermGerm P i = 0 := by
          simp [sepClockTermGerm, hc]
        simp [sepClockTerm, g, hie, hgi]
      · have hle : i₀ ≤ i := by
          by_contra hnot
          exact hci (hlead.2 i (lt_of_not_ge hnot))
        have hlt : i₀ < i := lt_of_le_of_ne hle (Ne.symm hie)
        have hgap : 0 < exponentOfCoordinates m (F.coefficient i₀ - F.coefficient i) :=
          sep_scale_gap_positive D i₀ i hlt hi₀free (P.primary_logs i hci)
        have hdiff : exponentOfCoordinates m (-(F.coefficient i)) - g =
            exponentOfCoordinates m (F.coefficient i₀ - F.coefficient i) := by
          dsimp [g]
          rw [← sep_exponentOfCoordinates_sub]
          congr 1
          ext l
          simp
          ring
        have hneq : g ≠ exponentOfCoordinates m (-(F.coefficient i)) := by
          intro heq
          have hz : exponentOfCoordinates m (-(F.coefficient i)) - g = 0 := by rw [heq]; simp
          rw [hdiff] at hz
          exact (ne_of_gt hgap) hz
        simp [sepClockTerm, g, hie, hneq]
  have hsumCoeff : (∑ i : Fin m, sepClockTerm P i).coeff g =
      ∑ i : Fin m, (sepClockTerm P i).coeff g :=
    sep_coeff_finset_sum Finset.univ (sepClockTerm P) g
  rw [hdecomp, CoefficientArray.coeff_add, Pi.add_apply, hsumCoeff]
  have hsumValue : (∑ i : Fin m, (sepClockTerm P i).coeff g) = sepClockTermGerm P i₀ := by
    rw [Finset.sum_eq_single i₀]
    · simp [hterm]
    · intro i _ hie
      rw [hterm i]
      simp [hie]
    · intro hnot
      exact (hnot (Finset.mem_univ i₀)).elim
  rw [hsumValue]
  simp [P, i₀, g, hgneg.ne]

private theorem sep_germ_isUnit_of_nonzero (f : Space n → ℂ) (hf : AnalyticAt ℝ f b)
    (hfb : f b ≠ 0) : IsUnit (ComplexOrdinaryGerm.ofFun f hf) := by
  let g : Space n → ℂ := fun t => (f t)⁻¹
  have hg : AnalyticAt ℝ g b := hf.inv hfb
  apply IsUnit.of_mul_eq_one (ComplexOrdinaryGerm.ofFun g hg)
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards [hf.continuousAt.eventually_ne hfb] with t ht
  simp [g, ht]

private theorem sep_ordinaryGermAt_constant_isUnit (c : ℂ) (hc : c ≠ 0) :
    IsUnit (ordinaryGermAt b (fun _ : Space n => c)) := by
  rw [ordinaryGermAt, dif_pos analyticAt_const]
  exact sep_germ_isUnit_of_nonzero _ analyticAt_const hc

private theorem sep_ordinaryGermAt_expBackground_isUnit (i : Fin m) :
    IsUnit (ordinaryGermAt b (fun t => (Real.exp (D.background t i) : ℂ))) := by
  have hbg : AnalyticAt ℝ (fun t => D.background t i) b :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).analyticAt _).comp
      (D.background_analytic b D.ordinary_contains)
  have hf : AnalyticAt ℝ (fun t => (Real.exp (D.background t i) : ℂ)) b :=
    (Complex.ofRealCLM.analyticAt _).comp hbg.rexp'
  have hfb : (fun t => (Real.exp (D.background t i) : ℂ)) b ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  rw [ordinaryGermAt, dif_pos hf]
  exact sep_germ_isUnit_of_nonzero _ hf hfb

private theorem sep_primaryClockTermGerm_isUnit (P : PrimaryCombination D) (i : Fin m)
    (hi : P.coefficient i ≠ 0) : IsUnit (sepClockTermGerm P i) := by
  apply IsUnit.mul
  · exact sep_ordinaryGermAt_constant_isUnit _ (Complex.ofReal_ne_zero.mpr hi)
  · exact sep_ordinaryGermAt_expBackground_isUnit i

private theorem sep_nonneg_of_mem_closure {A : Set (FlagExponent m)} (hA : ∀ a ∈ A, 0 < a)
    {x : FlagExponent m} (hx : x ∈ AddSubmonoid.closure A) : 0 ≤ x := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx => exact (hA x hx).le
  | zero => exact le_rfl
  | add x y _ _ ihx ihy => exact add_nonneg ihx ihy

/-- One recursive step of the geometric series for a strictly positive Hahn series. -/
private noncomputable def sep_positiveGeometricStep
    {Γ R : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ]
    [CommRing R] {S : Set Γ} (hS : S.IsPWO)
    (x : HahnSeries Γ R) (hpos : ∀ g ∈ x.support, 0 < g)
    (e : {g // g ∈ S}) (read : ∀ b : {g // g ∈ S}, b.val < e.val → R) : R := by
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

/-- Coefficients of that geometric series, defined by well-founded recursion on the support monoid. -/
private noncomputable def sep_positiveGeometricCoeffOn
    {Γ R : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ]
    [CommRing R] {S : Set Γ} (hS : S.IsPWO)
    (x : HahnSeries Γ R) (hpos : ∀ g ∈ x.support, 0 < g) :
    {g // g ∈ S} → R :=
  hS.isWF.fix (sep_positiveGeometricStep hS x hpos)

private theorem sep_positiveGeometricCoeffOn_eq
    {Γ R : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ]
    [CommRing R] {S : Set Γ} (hS : S.IsPWO)
    (x : HahnSeries Γ R) (hpos : ∀ g ∈ x.support, 0 < g)
    (e : {g // g ∈ S}) :
    sep_positiveGeometricCoeffOn hS x hpos e =
      sep_positiveGeometricStep hS x hpos e
        (fun b _ => sep_positiveGeometricCoeffOn hS x hpos b) :=
  hS.isWF.fix_eq (sep_positiveGeometricStep hS x hpos) e

/-- A series whose lowest term is a unit germ, with every other term at least that low,
is a unit, and the support of its inverse lies at or above the opposite exponent. -/
private theorem sep_unit_inverse_lower (q : FlagArray m n b) (g : FlagExponent m)
    (a : ComplexOrdinaryGerm b) (hlower : ∀ e ∈ Function.support q.coeff, g ≤ e)
    (hlead : q.coeff g = a) (ha : IsUnit a) :
    IsUnit q ∧ ∀ e ∈ Function.support (Ring.inverse q).coeff, -g ≤ e := by
  classical
  let qH : HahnSeries (FlagExponent m) (ComplexOrdinaryGerm b) := q.toHahnSeries
  let u : HahnSeries (FlagExponent m) (ComplexOrdinaryGerm b) :=
    HahnSeries.single (-g) (Ring.inverse a)
  let x : HahnSeries (FlagExponent m) (ComplexOrdinaryGerm b) := 1 - u * qH
  have hcancel : (u * qH).coeff 0 = 1 := by
    rw [HahnSeries.coeff_single_mul]
    have hcoeff : qH.coeff g = a := by
      simpa [qH, CoefficientArray.toHahnSeries] using hlead
    have heq : (0 : FlagExponent m) - (-g) = g := by simp
    rw [heq, hcoeff, Ring.inverse_mul_cancel a ha]
  have hxzero : x.coeff 0 = 0 := by
    simp [x, hcancel]
  have huSupport : u.support ⊆ {-g} := by
    dsimp [u]
    exact HahnSeries.support_single_subset
  have huPF : PrefixLeftFinite u.support :=
    (PrefixLeftFinite.of_finite (Set.finite_singleton (-g))).mono huSupport
  have hqPF : PrefixLeftFinite qH.support := by
    dsimp [qH]
    exact q.prefixLeftFinite
  have honeSupport : (1 : HahnSeries (FlagExponent m) (ComplexOrdinaryGerm b)).support ⊆ {0} := by
    intro e he
    by_cases he0 : e = 0
    · exact he0
    · exact (he (by simp [he0])).elim
  have honePF : PrefixLeftFinite
      (1 : HahnSeries (FlagExponent m) (ComplexOrdinaryGerm b)).support :=
    (PrefixLeftFinite.of_finite (Set.finite_singleton (0 : FlagExponent m))).mono honeSupport
  have hprodPF : PrefixLeftFinite (u * qH).support :=
    (huPF.add hqPF).mono (HahnSeries.support_mul_subset (x := u) (y := qH))
  have hnegProdPF : PrefixLeftFinite (-(u * qH)).support := by
    simpa using hprodPF
  have hxSupportSubset : x.support ⊆
      (1 : HahnSeries (FlagExponent m) (ComplexOrdinaryGerm b)).support ∪ (-(u * qH)).support := by
    intro e he
    have he' : e ∈ (1 + -(u * qH)).support := by simpa [x, sub_eq_add_neg] using he
    exact HahnSeries.support_add_subset (1 : HahnSeries _ _) (-(u * qH)) he'
  have hxPF : PrefixLeftFinite x.support :=
    (honePF.union hnegProdPF).mono hxSupportSubset
  have hxPositive : ∀ e ∈ x.support, 0 < e := by
    intro e he
    have he' : e ∈ (1 : HahnSeries (FlagExponent m) (ComplexOrdinaryGerm b)).support ∪
        (-(u * qH)).support := hxSupportSubset he
    rcases he' with hOne | hProdNeg
    · have he0 : e = 0 := Set.mem_singleton_iff.mp (honeSupport hOne)
      subst e
      exact (he (by simpa using hxzero)).elim
    · have hProd : e ∈ (u * qH).support := by simpa using hProdNeg
      obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := HahnSeries.support_mul_subset hProd
      have he₁val : e₁ = -g := Set.mem_singleton_iff.mp (huSupport he₁)
      subst e₁
      have heNonneg : 0 ≤ -g + e₂ := by
        have he₂lower := hlower e₂ he₂
        simpa [sub_eq_add_neg, add_comm] using (sub_nonneg.mpr he₂lower)
      have heNe : -g + e₂ ≠ 0 := by
        intro heZero
        apply he
        simpa [x, heZero] using hxzero
      exact lt_of_le_of_ne heNonneg heNe.symm
  let S : Set (FlagExponent m) := AddSubmonoid.closure x.support
  have hSPF : PrefixLeftFinite S := PrefixLeftFinite.addSubmonoid_closure hxPF hxPositive
  have hSPWO : S.IsPWO := hSPF.isPWO
  let pOn : {e // e ∈ S} → ComplexOrdinaryGerm b :=
    sep_positiveGeometricCoeffOn hSPWO x hxPositive
  let pCoeff : FlagExponent m → ComplexOrdinaryGerm b := fun e =>
    if he : e ∈ S then pOn ⟨e, he⟩ else 0
  have hpSupport : Function.support pCoeff ⊆ S := by
    intro e he
    by_cases heS : e ∈ S
    · exact heS
    · change pCoeff e ≠ 0 at he
      simp [pCoeff, heS] at he
  let pH : HahnSeries (FlagExponent m) (ComplexOrdinaryGerm b) := {
    coeff := pCoeff
    isPWO_support' := hSPWO.mono hpSupport
  }
  have hpPF : PrefixLeftFinite pH.support := hSPF.mono hpSupport
  have hpOnEq (e : {e // e ∈ S}) :
      pOn e = sep_positiveGeometricStep hSPWO x hxPositive e (fun q _ => pOn q) :=
    sep_positiveGeometricCoeffOn_eq hSPWO x hxPositive e
  have hprodCoeff (e : FlagExponent m) :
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
  have hrec (e : FlagExponent m) (heS : e ∈ S) (he0 : e ≠ 0) :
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
      _ = sep_positiveGeometricStep hSPWO x hxPositive eS (fun q _ => pOn q) := hpOnEq eS
      _ = (Finset.antidiagonal x.isPWO_support hSPWO e).attach.sum
          (fun p => x.coeff p.1.1 * pH.coeff p.1.2) := by
        have heS0 : eS.val ≠ 0 := by simpa [eS] using he0
        simp [sep_positiveGeometricStep, eS, heS0]
        apply Finset.sum_congr rfl
        intro p hp
        have hp' := Finset.mem_antidiagonal.mp p.2
        simp [pH, pCoeff, hp'.2.1]
  have hzeroS : (0 : FlagExponent m) ∈ S := by simp [S]
  let eZero : {g // g ∈ S} := ⟨0, hzeroS⟩
  have hpOnZero : pOn eZero = 1 := by
    calc
      pOn eZero = sep_positiveGeometricStep hSPWO x hxPositive eZero (fun q _ => pOn q) :=
        hpOnEq eZero
      _ = 1 := by simp [sep_positiveGeometricStep, eZero]
  have hpZero : pH.coeff 0 = 1 := by
    change pCoeff 0 = 1
    change (if he : (0 : FlagExponent m) ∈ S then pOn ⟨0, he⟩ else 0) = 1
    rw [dif_pos hzeroS]
    simpa [eZero] using hpOnZero
  have hTzero :
      Finset.antidiagonal x.isPWO_support hSPWO (0 : FlagExponent m) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hp' : p.1 ∈ x.support ∧ p.2 ∈ S ∧ p.1 + p.2 = 0 :=
      Finset.mem_antidiagonal.mp hp
    have hpPos := hxPositive p.1 hp'.1
    have hpNonneg := sep_nonneg_of_mem_closure hxPositive hp'.2.1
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
  have hvPF : PrefixLeftFinite vH.support :=
    (huPF.add hpPF).mono (HahnSeries.support_mul_subset (x := u) (y := p))
  have hdiff : 1 - x = u * qH := by
    dsimp [x]
    abel
  have huqp : (u * qH) * p = 1 := by
    rw [← hdiff]
    simpa [p] using hgeom
  have hqvH : qH * vH = 1 := by
    calc
      qH * vH = (u * qH) * p := by dsimp [vH]; ring
      _ = 1 := huqp
  let v : FlagArray m n b := ⟨vH.coeff, hvPF⟩
  have hqv : q * v = 1 := by
    apply CoefficientArray.toHahnSeries_injective
    rw [CoefficientArray.toHahnSeries_mul, CoefficientArray.toHahnSeries_one]
    have hvT : v.toHahnSeries = vH := by
      apply HahnSeries.ext
      rfl
    rw [hvT]
    exact hqvH
  have hqUnit : IsUnit q := IsUnit.of_mul_eq_one v hqv
  have hinv : Ring.inverse q = v := by
    rcases hqUnit with ⟨uQ, huQ⟩
    have hqv' : (uQ : FlagArray m n b) * v = 1 := by simpa [huQ] using hqv
    let uInv : FlagArray m n b := ((uQ⁻¹ : (FlagArray m n b)ˣ) : FlagArray m n b)
    have hvEq : v = uInv := by
      calc
        v = 1 * v := by simp
        _ = (uInv * (uQ : FlagArray m n b)) * v := by simp [uInv]
        _ = uInv * ((uQ : FlagArray m n b) * v) := by ring
        _ = uInv := by rw [hqv']; simp [uInv]
    calc
      Ring.inverse q = Ring.inverse (uQ : FlagArray m n b) := by rw [← huQ]
      _ = uInv := Ring.inverse_unit uQ
      _ = v := hvEq.symm
  refine ⟨hqUnit, ?_⟩
  intro e he
  rw [hinv] at he
  obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ :=
    HahnSeries.support_mul_subset (x := u) (y := p) (by simpa [v, vH] using he)
  have he₁val : e₁ = -g := Set.mem_singleton_iff.mp (huSupport he₁)
  subst e₁
  have he₂nonneg := sep_nonneg_of_mem_closure hxPositive (hpSupport he₂)
  exact le_add_of_nonneg_right he₂nonneg

private theorem sep_primaryClock_inverse_lower {r : ℕ}
    (primary : Fin r → PrimaryCombination D) (j : Fin r) :
    IsUnit (formalClock D (ClockExpression.primary (primary := primary) j)) ∧
      ∀ e ∈ Function.support (Ring.inverse (formalClock D
        (ClockExpression.primary (primary := primary) j))).coeff,
        exponentOfCoordinates m (F.coefficient (sepPrimaryLead (primary j))) ≤ e := by
  let P := primary j
  let i₀ := sepPrimaryLead P
  let g : FlagExponent m := exponentOfCoordinates m (-(F.coefficient i₀))
  have hlower : ∀ e ∈ Function.support
      (formalClock D (ClockExpression.primary (primary := primary) j)).coeff, g ≤ e := by
    intro e he
    simpa [g, i₀, P] using sep_primaryClock_support_lower primary j e he
  have hlead := sep_primaryClock_leading_coeff primary j
  have ha := sep_primaryClockTermGerm_isUnit P i₀ (ne_of_gt (sepPrimaryLead_spec P).1)
  have hunit := sep_unit_inverse_lower
    (formalClock D (ClockExpression.primary (primary := primary) j)) g
    (sepClockTermGerm P i₀) hlower (by simpa [g, i₀, P] using hlead) ha
  refine ⟨hunit.1, ?_⟩
  intro e he
  have hneg : -g = exponentOfCoordinates m (F.coefficient i₀) := by
    dsimp [g]
    rw [sep_exponentOfCoordinates_neg]
    simp
  simpa [hneg, i₀, P] using hunit.2 e he

private theorem sep_formalDecayRate_eq_single {r : ℕ}
    {primary : Fin r → PrimaryCombination D} (i : Fin r) (rho : ℝ) :
    formalDecayRate D (ClockExpression.primary (primary := primary) i) rho =
      CoefficientArray.single (exponentOfCoordinates m (rho • (primary i).coefficient))
        (ordinaryGermAt b (fun t => (Real.exp (-(rho * (primary i).ordinary.value t)) : ℂ))) := by
  change CoefficientArray.monomial (exponentOfCoordinates m (rho • (primary i).coefficient)) *
      CoefficientArray.constantHom m _ (ordinaryGermAt b
        (fun t => (Real.exp (-(rho * (primary i).ordinary.value t)) : ℂ))) = _
  exact (CoefficientArray.single_eq_monomial_mul_constant _ _).symm

private theorem sep_formalDecayRate_support {r : ℕ}
    {primary : Fin r → PrimaryCombination D} (i : Fin r) (rho : ℝ) :
    Function.support (formalDecayRate D (ClockExpression.primary (primary := primary) i) rho).coeff ⊆
      {exponentOfCoordinates m (rho • (primary i).coefficient)} := by
  rw [sep_formalDecayRate_eq_single]
  exact CoefficientArray.support_single_subset _ _

private theorem sep_support_pow_subset_closure {x : FlagArray m n b}
    {E : Set (FlagExponent m)}
    (hx : Function.support x.coeff ⊆ (AddSubmonoid.closure E : Set (FlagExponent m))) :
    ∀ q, Function.support (x ^ q).coeff ⊆
      (AddSubmonoid.closure E : Set (FlagExponent m)) := by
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
      obtain ⟨e₁, he₁, e₂, he₂, hsum⟩ := CoefficientArray.support_mul_subset (x ^ q) x he
      change e₁ + e₂ = e at hsum
      rw [← hsum]
      exact AddSubmonoid.add_mem _ (ih he₁) (hx he₂)

private theorem sep_monomial_pow (g : FlagExponent m) (q : ℕ) :
    (CoefficientArray.monomial g : FlagArray m n b) ^ q =
      CoefficientArray.monomial (q • g) := by
  induction q with
  | zero => simp [CoefficientArray.monomial_zero]
  | succ q ih =>
      rw [pow_succ, ih, CoefficientArray.monomial_mul]
      simp [succ_nsmul, add_comm]

private theorem sep_monomial_shift_cancel (g : FlagExponent m) (x : FlagArray m n b) :
    CoefficientArray.monomial g * (CoefficientArray.monomial (-g) * x) = x := by
  calc
    CoefficientArray.monomial g * (CoefficientArray.monomial (-g) * x) =
        (CoefficientArray.monomial g * CoefficientArray.monomial (-g)) * x := by ring
    _ = (1 : FlagArray m n b) * x := by
      rw [CoefficientArray.monomial_mul, add_neg_cancel, CoefficientArray.monomial_zero]
    _ = x := one_mul _

private def sepClockCorrection (g : FlagExponent m) (x : FlagArray m n b) : FlagArray m n b :=
  CoefficientArray.monomial (-g) * x

private def sepCorrectionAlphabet (g : FlagExponent m) (x : FlagArray m n b) :
    Set (FlagExponent m) :=
  Function.support (sepClockCorrection g x).coeff \ {0}

private theorem sep_power_shifted_support {x y : FlagArray m n b} {E : Set (FlagExponent m)}
    (g : FlagExponent m) (hfactor : x = CoefficientArray.monomial g * y)
    (hy : Function.support y.coeff ⊆ (AddSubmonoid.closure E : Set (FlagExponent m))) (q : ℕ) :
    Function.support (x ^ q).coeff ⊆
      ({q • g} : Set (FlagExponent m)) + (AddSubmonoid.closure E : Set (FlagExponent m)) := by
  intro e he
  rw [hfactor, mul_pow, sep_monomial_pow] at he
  obtain ⟨e₁, he₁, e₂, he₂, hsum⟩ := CoefficientArray.support_mul_subset _ _ he
  have he₁' : e₁ = q • g := by
    exact Set.mem_singleton_iff.mp (CoefficientArray.support_single_subset _ _ he₁)
  refine ⟨q • g, Set.mem_singleton _, e₂, sep_support_pow_subset_closure hy q he₂, ?_⟩
  rw [← he₁']
  exact hsum

private theorem sep_shifted_support_nonneg {x : FlagArray m n b} {g : FlagExponent m}
    (hfloor : ∀ e ∈ Function.support x.coeff, g ≤ e) :
    ∀ e ∈ Function.support (sepClockCorrection g x).coeff, 0 ≤ e := by
  intro e he
  obtain ⟨a, ha, e₂, he₂, hsum⟩ := CoefficientArray.support_mul_subset
    (CoefficientArray.monomial (-g)) x he
  have ha' : a = -g := Set.mem_singleton_iff.mp
    (CoefficientArray.support_single_subset _ _ ha)
  have hnonneg : 0 ≤ -g + e₂ := by
    calc
      0 ≤ e₂ - g := sub_nonneg.mpr (hfloor e₂ he₂)
      _ = -g + e₂ := by abel
  rw [← hsum, ha']
  exact hnonneg

private theorem sep_clockCorrection_data (g : FlagExponent m) (x : FlagArray m n b)
    (hfloor : ∀ e ∈ Function.support x.coeff, g ≤ e) :
    PrefixLeftFinite (sepCorrectionAlphabet g x) ∧
      (∀ e ∈ sepCorrectionAlphabet g x, 0 < e) ∧
      Function.support (sepClockCorrection g x).coeff ⊆
        (AddSubmonoid.closure (sepCorrectionAlphabet g x) : Set (FlagExponent m)) := by
  let E := sepCorrectionAlphabet g x
  have hPF : PrefixLeftFinite E :=
    (sepClockCorrection g x).prefixLeftFinite.mono Set.diff_subset
  have hpos : ∀ e ∈ E, 0 < e := by
    intro e he
    exact lt_of_le_of_ne (sep_shifted_support_nonneg hfloor e he.1) (Ne.symm he.2)
  have hclosure : Function.support (sepClockCorrection g x).coeff ⊆
      (AddSubmonoid.closure E : Set (FlagExponent m)) := by
    intro e he
    by_cases he0 : e = 0
    · subst e
      exact AddSubmonoid.zero_mem _
    · exact AddSubmonoid.subset_closure ⟨he, he0⟩
  exact ⟨hPF, hpos, hclosure⟩

private theorem sep_ordinaryGermAt_const_mul (x y : ℂ) :
    ordinaryGermAt b (fun _ => x) * ordinaryGermAt b (fun _ => y) =
      ordinaryGermAt b (fun _ => x * y) := by
  unfold ordinaryGermAt
  rw [dif_pos analyticAt_const, dif_pos analyticAt_const, dif_pos analyticAt_const]
  apply Subtype.ext
  exact (Germ.coe_mul _ _).symm.trans (Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => rfl))

private theorem sep_ordinaryGermAt_const_sub (x y : ℂ) :
    ordinaryGermAt b (fun _ => x) - ordinaryGermAt b (fun _ => y) =
      ordinaryGermAt b (fun _ => x - y) := by
  unfold ordinaryGermAt
  rw [dif_pos analyticAt_const, dif_pos analyticAt_const, dif_pos analyticAt_const]
  apply Subtype.ext
  exact (Germ.coe_sub _ _).symm.trans (Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => rfl))

private theorem sep_flagConstant_const_mul (x y : ℂ) :
    flagConstant (b := b) m (fun _ : Space n => x) *
        flagConstant (b := b) m (fun _ : Space n => y) =
      flagConstant (b := b) m (fun _ : Space n => x * y) := by
  unfold flagConstant
  rw [← map_mul, sep_ordinaryGermAt_const_mul]

private theorem sep_flagConstant_const_sub (x y : ℂ) :
    flagConstant (b := b) m (fun _ : Space n => x) -
        flagConstant (b := b) m (fun _ : Space n => y) =
      flagConstant (b := b) m (fun _ : Space n => x - y) := by
  unfold flagConstant
  rw [← map_sub, sep_ordinaryGermAt_const_sub]

private theorem sep_const_mul_single (c : ℂ) (g : FlagExponent m) (r : ComplexOrdinaryGerm b) :
    flagConstant m (fun _ => c) * CoefficientArray.single g r =
      CoefficientArray.single g (ordinaryGermAt b (fun _ => c) * r) := by
  rw [show flagConstant m (fun _ => c) = CoefficientArray.single 0
      (ordinaryGermAt b (fun _ => c)) by
        simp [flagConstant, CoefficientArray.single_zero_exponent],
    CoefficientArray.single_mul_single, zero_add]

private theorem sep_formalClock_sub {r : ℕ} (primary : Fin r → PrimaryCombination D)
    (i j : Fin r) (c : ℝ) :
    formalClock D (ClockExpression.primary (primary := primary) i) -
        flagConstant m (fun _ => (c : ℂ)) *
          formalClock D (ClockExpression.primary (primary := primary) j) =
      (∑ t, flagConstant m (fun _ => ((((primary i).coefficient t -
          c * (primary j).coefficient t : ℝ) : ℂ))) * formalScale D t) +
        (flagConstant m (fun t => (((primary i).ordinary.value t : ℝ) : ℂ)) -
          flagConstant m (fun _ => (c : ℂ)) *
            flagConstant m (fun t => (((primary j).ordinary.value t : ℝ) : ℂ))) := by
  have hterm (t : Fin m) :
      flagConstant m (fun _ => (((primary i).coefficient t : ℝ) : ℂ)) * formalScale D t -
        flagConstant m (fun _ => (c : ℂ)) *
          (flagConstant m (fun _ => (((primary j).coefficient t : ℝ) : ℂ)) * formalScale D t) =
      flagConstant m (fun _ => ((((primary i).coefficient t -
          c * (primary j).coefficient t : ℝ) : ℂ))) * formalScale D t := by
    have h : flagConstant (b := b) m (fun _ : Space n => ((((primary i).coefficient t -
          c * (primary j).coefficient t : ℝ) : ℂ))) =
        flagConstant (b := b) m (fun _ : Space n => (((primary i).coefficient t : ℝ) : ℂ)) -
          flagConstant (b := b) m (fun _ : Space n => (c : ℂ)) *
            flagConstant (b := b) m (fun _ : Space n => (((primary j).coefficient t : ℝ) : ℂ)) := by
      rw [sep_flagConstant_const_mul, sep_flagConstant_const_sub]
      congr 1
      funext _
      simp only [Complex.ofReal_sub, Complex.ofReal_mul]
    rw [h, sub_mul, mul_assoc]
  have hsum :
      (∑ t, flagConstant m (fun _ => (((primary i).coefficient t : ℝ) : ℂ)) * formalScale D t) -
        flagConstant m (fun _ => (c : ℂ)) *
          (∑ t, flagConstant m (fun _ => (((primary j).coefficient t : ℝ) : ℂ)) * formalScale D t) =
      ∑ t, flagConstant m (fun _ => ((((primary i).coefficient t -
          c * (primary j).coefficient t : ℝ) : ℂ))) * formalScale D t := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ => hterm t
  simp only [formalClock]
  rw [mul_add, ← hsum]
  ring

/-- A node coordinate of a flag scale vanishes at every column up to that node. -/
private theorem sep_scale_coord_vanish (i j : Fin m) (hji : j ≤ i) :
    exponentCoordinates m (exponentOfCoordinates m (-(F.coefficient i))) j = 0 := by
  rw [exponentCoordinates_ofCoordinates]
  simp [F.triangular i j hji]

private theorem sep_card_le_of_spread {r : ℕ} (s : Finset (Fin (r + 1))) {t : ℝ}
    (h : ∀ j ∈ s, ∀ j' ∈ s, (j : ℝ) - (j' : ℝ) ≤ t) : s.card ≤ ⌊t⌋₊ + 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  set a := s.min' hne
  have hsub : s.map Fin.valEmbedding ⊆ Finset.Icc (a : ℕ) (a + ⌊t⌋₊) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx
    have h1 : (a : ℕ) ≤ j := s.min'_le j hj
    have h2 : ((j : ℕ) : ℝ) - ((a : ℕ) : ℝ) ≤ t := h j hj a (s.min'_mem hne)
    have h3 : (j : ℕ) - (a : ℕ) ≤ ⌊t⌋₊ := by
      apply Nat.le_floor
      rw [Nat.cast_sub h1]
      exact h2
    simp only [Finset.mem_Icc, Fin.valEmbedding_apply]
    omega
  have := Finset.card_le_card hsub
  rw [Finset.card_map, Nat.card_Icc] at this
  omega

private theorem sep_cluster_card_le {S : MixedSpec} {c₀ ν lam : ℝ} (hlam : 0 < lam)
    (T : OrderedMixedTree S)
    (hpair : ∀ j j' : Fin (T.eventCount + 1), lam * |(j : ℝ) - (j' : ℝ)| ≤
      mixedMainCost T.cost c₀ j + mixedMainCost T.cost c₀ j') :
    (mixedCollisionCluster T.cost c₀ ν).card ≤ ⌊2 * ν / lam⌋₊ + 1 := by
  apply sep_card_le_of_spread
  intro j hj j' hj'
  have hjν : mixedMainCost T.cost c₀ j = ν := by simpa [mixedCollisionCluster] using hj
  have hj'ν : mixedMainCost T.cost c₀ j' = ν := by simpa [mixedCollisionCluster] using hj'
  have h := hpair j j'
  rw [hjν, hj'ν] at h
  rw [le_div_iff₀ hlam]
  nlinarith [le_abs_self ((j : ℝ) - (j' : ℝ))]

private theorem sep_separatedCoefficient_bounds {rr : ℕ} (cost : MixedCostList rr)
    (c₀ ν : ℝ) (B : ℚ) (l : ℕ) (e : ℤ)
    (hne : mixedSeparatedCoefficient cost c₀ ν B l e ≠ 0) :
    l < (mixedCollisionCluster cost c₀ ν).card ∧
      -(mixedCollisionCluster cost c₀ ν).card ≤ e ∧
      ∃ j ∈ mixedCollisionCluster cost c₀ ν, (cost j).2 = B := by
  classical
  let slope := mixedSlopeGroup cost c₀ ν B
  let cluster := mixedCollisionCluster cost c₀ ν
  let other := cluster \ slope
  let term : ℕ → ℂ := fun t =>
    if 0 ≤ e + (other.card : ℤ) + t then
      iteratedDeriv t (mixedInnerFactor cost c₀ ν B) 0 / (t.factorial : ℂ) *
        taylorCoeffTwo (mixedOuterFactor cost c₀ ν B)
          (slope.card - 1 - l - t) (e + (other.card : ℤ) + t).toNat / (l.factorial : ℂ)
    else 0
  have hsum : ∑ t ∈ Finset.range (slope.card - l), term t ≠ 0 := by
    simpa [mixedSeparatedCoefficient, term, slope, other, cluster] using hne
  have hex : ∃ t ∈ Finset.range (slope.card - l), term t ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hsum (Finset.sum_eq_zero hall)
  obtain ⟨k, hk, hkne⟩ := hex
  have hklt : k < slope.card - l := Finset.mem_range.mp hk
  have hcond : 0 ≤ e + (other.card : ℤ) + k := by
    by_contra hlt
    have : term k = 0 := by simp [term, hlt]
    exact hkne this
  have hslope_subset : slope ⊆ cluster := Finset.filter_subset _ _
  have hother_card : other.card + slope.card = cluster.card := by
    have hdisj : Disjoint other slope := by
      rw [Finset.disjoint_left]
      intro x hx ho
      exact (Finset.mem_sdiff.mp hx).2 ho
    have hunion : other ∪ slope = cluster := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact (Finset.mem_sdiff.mp hx).1
        · exact hslope_subset hx
      · intro hx
        by_cases hb : x ∈ slope
        · exact Finset.mem_union.mpr (Or.inr hb)
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hx, hb⟩))
    have hcard := (Finset.card_union_of_disjoint hdisj).symm
    rw [hunion] at hcard
    exact hcard
  have hl : l < slope.card := by omega
  have hlcluster : l < cluster.card := lt_of_lt_of_le hl (Finset.card_le_card hslope_subset)
  have hotherk : other.card + k ≤ cluster.card := by
    have hkbound : k ≤ slope.card - 1 := by omega
    have hspos : 0 < slope.card := by omega
    omega
  have he : -(cluster.card : ℤ) ≤ e := by
    have hcast : (other.card : ℤ) + (k : ℤ) ≤ (cluster.card : ℤ) := by exact_mod_cast hotherk
    linarith
  have hspos : 0 < slope.card := by omega
  have hneSlope : slope.Nonempty := Finset.card_pos.mp hspos
  refine ⟨hlcluster, he, ?_⟩
  refine ⟨slope.min' hneSlope, hslope_subset (slope.min'_mem hneSlope), ?_⟩
  simpa [slope, mixedSlopeGroup] using
    (Finset.mem_filter.mp (slope.min'_mem hneSlope)).2

private noncomputable def sepScaleGerm (c : ℝ) (i : Fin m) : ComplexOrdinaryGerm b :=
  ordinaryGermAt b (fun _ => ((c : ℝ) : ℂ)) *
    ordinaryGermAt b (fun t => (Real.exp (D.background t i) : ℂ))

private theorem sep_scaleTerm_eq_single (c : ℝ) (i : Fin m) :
    flagConstant m (fun _ => ((c : ℝ) : ℂ)) * formalScale D i =
      CoefficientArray.single (exponentOfCoordinates m (-(F.coefficient i))) (sepScaleGerm (D := D) c i) := by
  let cG : ComplexOrdinaryGerm b := ordinaryGermAt b (fun _ => ((c : ℝ) : ℂ))
  let bG : ComplexOrdinaryGerm b := ordinaryGermAt b (fun t => (Real.exp (D.background t i) : ℂ))
  let g : FlagExponent m := exponentOfCoordinates m (-(F.coefficient i))
  change CoefficientArray.constantHom m _ cG *
      (CoefficientArray.monomial g * CoefficientArray.constantHom m _ bG) =
    CoefficientArray.single g (cG * bG)
  calc
    CoefficientArray.constantHom m _ cG *
        (CoefficientArray.monomial g * CoefficientArray.constantHom m _ bG) =
        CoefficientArray.monomial g *
          (CoefficientArray.constantHom m _ cG * CoefficientArray.constantHom m _ bG) := by ring
    _ = CoefficientArray.monomial g * CoefficientArray.constantHom m _ (cG * bG) := by
      rw [← map_mul]
    _ = CoefficientArray.single g (cG * bG) :=
      (CoefficientArray.single_eq_monomial_mul_constant g (cG * bG)).symm

private theorem sep_scaleGerm_isUnit (c : ℝ) (i : Fin m) (hc : c ≠ 0) :
    IsUnit (sepScaleGerm (D := D) c i) := by
  apply IsUnit.mul
  · exact sep_ordinaryGermAt_constant_isUnit _ (Complex.ofReal_ne_zero.mpr hc)
  · exact sep_ordinaryGermAt_expBackground_isUnit i

private theorem sep_exists_first_nonzero (d : Space m) (hd : d ≠ 0) :
    ∃ i₀ : Fin m, d i₀ ≠ 0 ∧ ∀ j, j < i₀ → d j = 0 := by
  classical
  let T : Finset (Fin m) := Finset.univ.filter fun i => d i ≠ 0
  have hT : T.Nonempty := by
    by_contra hempty
    apply hd
    funext i
    by_contra hi
    exact hempty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  refine ⟨T.min' hT, (Finset.mem_filter.mp (T.min'_mem hT)).2, ?_⟩
  intro j hj
  by_contra hne
  exact (not_le.mpr hj) (T.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))

private def sepDetuningCoeff (P Q : PrimaryCombination D) (c₀ : ℝ) : Space m :=
  fun t => P.coefficient t - c₀ * Q.coefficient t

private theorem sep_flagConstant_combination_support (f g : Space n → ℂ) (c : ℂ) :
    Function.support (flagConstant (b := b) m f -
        flagConstant (b := b) m (fun _ : Space n => c) * flagConstant (b := b) m g).coeff ⊆
      {0} := by
  unfold flagConstant
  rw [← map_mul, ← map_sub]
  exact CoefficientArray.support_constantHom_subset _

/-- The formal detuning of two primary clocks with the same leading node, cancelled there by `c₀`,
is supported at or above the scale of the first later node of `c_W - c₀ c_L`. -/
private theorem sep_detuning_support_lower {r : ℕ} (primary : Fin r → PrimaryCombination D)
    (iW iL : Fin r) (c₀ : ℝ)
    (hd : sepDetuningCoeff (primary iW) (primary iL) c₀ ≠ 0) :
    let d := sepDetuningCoeff (primary iW) (primary iL) c₀
    let iH := Classical.choose (sep_exists_first_nonzero d hd)
    ∀ e ∈ Function.support (formalClock D (ClockExpression.primary (primary := primary) iW) -
        flagConstant m (fun _ => (c₀ : ℂ)) *
          formalClock D (ClockExpression.primary (primary := primary) iL)).coeff,
      exponentOfCoordinates m (-(F.coefficient iH)) ≤ e := by
  intro d iH e he
  have hH := Classical.choose_spec (sep_exists_first_nonzero d hd)
  have hfree : iH ∉ Set.range F.freeNode := by
    have hdisj : (primary iW).coefficient iH ≠ 0 ∨ (primary iL).coefficient iH ≠ 0 := by
      by_contra hboth
      push_neg at hboth
      have hzero : d iH = 0 := by simp [d, sepDetuningCoeff, hboth.1, hboth.2]
      exact hH.1 (by simpa [iH] using hzero)
    rcases hdisj with h | h
    · exact (primary iW).primary_logs iH h
    · exact (primary iL).primary_logs iH h
  obtain ⟨l, _, hFpos, hFzero⟩ := F.leading iH hfree
  have hgneg : exponentOfCoordinates m (-(F.coefficient iH)) < 0 := by
    rw [sep_exponentOfCoordinates_neg]
    exact neg_neg_of_pos
      (sep_exponentOfCoordinates_pos_of_first_positive (F.coefficient iH) l hFpos hFzero)
  have hdecomp := sep_formalClock_sub primary iW iL c₀
  rw [hdecomp] at he
  have hparts := Function.support_add _ _ he
  rcases hparts with hsum | hord
  · have hsome : ∃ t : Fin m, e ∈ Function.support
        (flagConstant m (fun _ => (((d t : ℝ) : ℂ))) * formalScale D t).coeff := by
      have hsub := sep_support_finset_sum_subset
        (fun t => flagConstant m (fun _ => (((d t : ℝ) : ℂ))) * formalScale D t) hsum
      exact Set.mem_iUnion.mp hsub
    rcases hsome with ⟨t, ht⟩
    have hs := sep_single_support_spec (by
      rw [sep_scaleTerm_eq_single] at ht
      exact ht)
    have hdt : d t ≠ 0 := by
      intro hzero
      have hc : sepScaleGerm (D := D) (d t) t = 0 := by
        simp [sepScaleGerm, hzero, sep_ordinaryGermAt_zero]
      exact hs.2 hc
    have hle : iH ≤ t := by
      by_contra hnot
      exact hdt (hH.2 t (lt_of_not_ge hnot))
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hgap : 0 < exponentOfCoordinates m (F.coefficient iH - F.coefficient t) :=
        sep_scale_gap_positive D iH t hlt hfree (by
          have hdisj : (primary iW).coefficient t ≠ 0 ∨ (primary iL).coefficient t ≠ 0 := by
            by_contra hboth
            push_neg at hboth
            apply hdt
            simp [d, sepDetuningCoeff, hboth.1, hboth.2]
          rcases hdisj with h | h
          · exact (primary iW).primary_logs t h
          · exact (primary iL).primary_logs t h)
      have hdiff : exponentOfCoordinates m (-(F.coefficient t)) -
          exponentOfCoordinates m (-(F.coefficient iH)) =
          exponentOfCoordinates m (F.coefficient iH - F.coefficient t) := by
        rw [← sep_exponentOfCoordinates_sub]
        congr 1
        ext u
        simp
        ring
      have hgt : exponentOfCoordinates m (-(F.coefficient iH)) <
          exponentOfCoordinates m (-(F.coefficient t)) := by
        apply sub_pos.mp
        rw [hdiff]
        exact hgap
      rw [hs.1]
      exact hgt.le
    · subst t
      exact le_of_eq hs.1.symm
  · have he0 : e = 0 := by
      have hsup := sep_flagConstant_combination_support
        (fun t => (((primary iW).ordinary.value t : ℝ) : ℂ))
        (fun t => (((primary iL).ordinary.value t : ℝ) : ℂ)) (c₀ : ℂ) hord
      exact Set.mem_singleton_iff.mp hsup
    subst e
    exact hgneg.le

/-- The lowest term of a cancelled primary detuning is the scale germ of its first later node. -/
private theorem sep_detuning_leading_coeff {r : ℕ} (primary : Fin r → PrimaryCombination D)
    (iW iL : Fin r) (c₀ : ℝ) (hd : sepDetuningCoeff (primary iW) (primary iL) c₀ ≠ 0) :
    let d := sepDetuningCoeff (primary iW) (primary iL) c₀
    let iH := Classical.choose (sep_exists_first_nonzero d hd)
    (formalClock D (ClockExpression.primary (primary := primary) iW) -
        flagConstant m (fun _ => (c₀ : ℂ)) *
          formalClock D (ClockExpression.primary (primary := primary) iL)).coeff
        (exponentOfCoordinates m (-(F.coefficient iH))) = sepScaleGerm (D := D) (d iH) iH := by
  intro d iH
  have hH := Classical.choose_spec (sep_exists_first_nonzero d hd)
  let g : FlagExponent m := exponentOfCoordinates m (-(F.coefficient iH))
  have hfree : iH ∉ Set.range F.freeNode := by
    have hdisj : (primary iW).coefficient iH ≠ 0 ∨ (primary iL).coefficient iH ≠ 0 := by
      by_contra hboth
      push_neg at hboth
      exact hH.1 (by
        have hzero : d iH = 0 := by simp [d, sepDetuningCoeff, hboth.1, hboth.2]
        simpa [iH] using hzero)
    rcases hdisj with h | h
    · exact (primary iW).primary_logs iH h
    · exact (primary iL).primary_logs iH h
  obtain ⟨l, _, hFpos, hFzero⟩ := F.leading iH hfree
  have hgneg : g < 0 := by
    dsimp [g]
    rw [sep_exponentOfCoordinates_neg]
    exact neg_neg_of_pos
      (sep_exponentOfCoordinates_pos_of_first_positive (F.coefficient iH) l hFpos hFzero)
  have hdecomp := sep_formalClock_sub primary iW iL c₀
  have hterm (t : Fin m) :
      (flagConstant m (fun _ => (((d t : ℝ) : ℂ))) * formalScale D t).coeff g =
        if t = iH then sepScaleGerm (D := D) (d iH) iH else 0 := by
    by_cases ht : t = iH
    · subst t
      rw [sep_scaleTerm_eq_single]
      simp [g]
    · by_cases hdt : d t = 0
      · have hgerm : sepScaleGerm (D := D) (d t) t = 0 := by
          simp [sepScaleGerm, hdt, sep_ordinaryGermAt_zero]
        rw [sep_scaleTerm_eq_single]
        simp [hgerm, ht]
      · have hle : iH ≤ t := by
          by_contra hnot
          exact hdt (hH.2 t (lt_of_not_ge hnot))
        have hlt : iH < t := lt_of_le_of_ne hle (Ne.symm ht)
        have htfree : t ∉ Set.range F.freeNode := by
          have hdisj : (primary iW).coefficient t ≠ 0 ∨ (primary iL).coefficient t ≠ 0 := by
            by_contra hboth
            push_neg at hboth
            exact hdt (by simp [d, sepDetuningCoeff, hboth.1, hboth.2])
          rcases hdisj with h | h
          · exact (primary iW).primary_logs t h
          · exact (primary iL).primary_logs t h
        have hgap : 0 < exponentOfCoordinates m (F.coefficient iH - F.coefficient t) :=
          sep_scale_gap_positive D iH t hlt hfree htfree
        have hneq : g ≠ exponentOfCoordinates m (-(F.coefficient t)) := by
          intro heq
          have hdiff : exponentOfCoordinates m (-(F.coefficient t)) - g =
              exponentOfCoordinates m (F.coefficient iH - F.coefficient t) := by
            dsimp [g]
            rw [← sep_exponentOfCoordinates_sub]
            congr 1
            ext u
            simp
            ring
          have hz : exponentOfCoordinates m (F.coefficient iH - F.coefficient t) = 0 := by
            rw [← hdiff, heq]
            simp
          exact (ne_of_gt hgap) hz
        rw [sep_scaleTerm_eq_single]
        simp [hneq, ht]
  have hsum : (∑ t : Fin m, flagConstant m (fun _ => (((d t : ℝ) : ℂ))) * formalScale D t).coeff g =
      sepScaleGerm (D := D) (d iH) iH := by
    rw [sep_coeff_finset_sum]
    rw [Finset.sum_eq_single iH]
    · simp [hterm]
    · intro t _ ht
      rw [hterm t]
      simp [ht]
    · intro hnot
      exact (hnot (Finset.mem_univ iH)).elim
  have hord : (flagConstant (b := b) m (fun t => (((primary iW).ordinary.value t : ℝ) : ℂ)) -
      flagConstant (b := b) m (fun _ : Space n => (c₀ : ℂ)) *
        flagConstant (b := b) m (fun t => (((primary iL).ordinary.value t : ℝ) : ℂ))).coeff g = 0 := by
    by_contra hne
    have hmem : g ∈ Function.support (flagConstant (b := b) m
        (fun t => (((primary iW).ordinary.value t : ℝ) : ℂ)) -
        flagConstant (b := b) m (fun _ : Space n => (c₀ : ℂ)) *
          flagConstant (b := b) m (fun t => (((primary iL).ordinary.value t : ℝ) : ℂ))).coeff := by
      simpa [Function.mem_support] using hne
    have hg0 : g = 0 := Set.mem_singleton_iff.mp
      (sep_flagConstant_combination_support _ _ _ hmem)
    exact hgneg.ne hg0
  dsimp [d, sepDetuningCoeff, g] at hsum hord ⊢
  rw [hdecomp, CoefficientArray.coeff_add, Pi.add_apply, hsum, hord, add_zero]

/-- A cancelled primary detuning is a unit, and the support of its inverse lies at or above the
opposite of its first later scale. -/
private theorem sep_detuning_inverse_lower {r : ℕ} (primary : Fin r → PrimaryCombination D)
    (iW iL : Fin r) (c₀ : ℝ) (hd : sepDetuningCoeff (primary iW) (primary iL) c₀ ≠ 0) :
    let series := formalClock D (ClockExpression.primary (primary := primary) iW) -
      flagConstant m (fun _ => (c₀ : ℂ)) *
        formalClock D (ClockExpression.primary (primary := primary) iL)
    let iH := Classical.choose (sep_exists_first_nonzero
      (sepDetuningCoeff (primary iW) (primary iL) c₀) hd)
    IsUnit series ∧ ∀ e ∈ Function.support (Ring.inverse series).coeff,
      exponentOfCoordinates m (F.coefficient iH) ≤ e := by
  intro series iH
  let d := sepDetuningCoeff (primary iW) (primary iL) c₀
  have hH := Classical.choose_spec (sep_exists_first_nonzero d hd)
  let g : FlagExponent m := exponentOfCoordinates m (-(F.coefficient iH))
  have hlower : ∀ e ∈ Function.support series.coeff, g ≤ e := by
    intro e he
    simpa [series, g, iH, d] using sep_detuning_support_lower primary iW iL c₀ hd e he
  have hlead : series.coeff g = sepScaleGerm (D := D) (d iH) iH := by
    simpa [series, g, iH, d] using sep_detuning_leading_coeff primary iW iL c₀ hd
  have ha : IsUnit (sepScaleGerm (D := D) (d iH) iH) :=
    sep_scaleGerm_isUnit (d iH) iH hH.1
  have hunit := sep_unit_inverse_lower series g (sepScaleGerm (D := D) (d iH) iH) hlower hlead ha
  refine ⟨hunit.1, ?_⟩
  intro e he
  have hneg : -g = exponentOfCoordinates m (F.coefficient iH) := by
    dsimp [g]
    rw [sep_exponentOfCoordinates_neg]
    simp
  simpa [hneg] using hunit.2 e he

private theorem sep_leadValue_eq_primary (P : PrimaryCombination D) :
    leadValue P.coefficient = P.coefficient (sepPrimaryLead P) := by
  rw [leadValue, sep_leadIndex_eq_primaryLead]
  rfl

private theorem sep_coordinates_zsmul (z : ℤ) (e : FlagExponent m) :
    exponentCoordinates m (z • e) = (z : ℝ) • exponentCoordinates m e := by
  cases z with
  | ofNat q =>
      rw [Int.ofNat_eq_coe, natCast_zsmul]
      exact sep_coordinates_nsmul q e
  | negSucc q =>
      rw [negSucc_zsmul, sep_coordinates_neg, sep_coordinates_nsmul]
      ext j
      simp
      push_cast
      ring

private theorem sep_closure_coord_zero {A : Set (FlagExponent m)} {j : Fin m}
    (hA : ∀ a ∈ A, exponentCoordinates m a j = 0) {x : FlagExponent m}
    (hx : x ∈ AddSubmonoid.closure A) : exponentCoordinates m x j = 0 := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx => exact hA x hx
  | zero => simp [sep_coordinates_zero]
  | add x y _ _ ihx ihy =>
      rw [sep_coordinates_add, Pi.add_apply, ihx, ihy, add_zero]

private theorem sep_nsmul_neg_add (g : FlagExponent m) (p q : ℕ) :
    p • g + q • (-g) = ((p : ℤ) - (q : ℤ)) • g := by
  rw [← natCast_zsmul g p, ← natCast_zsmul (-g) q, zsmul_neg,
    ← sub_zsmul g (p : ℤ) (q : ℤ)]

private theorem sep_gapLeftCost_rate {S : MixedSpec} (c₀ : ℝ) (μ : MixedFastIndex S) :
    ((mixedLeftCost S false μ : ℚ) : ℝ) + c₀ * ((mixedLeftCost S true μ : ℚ) : ℝ) =
      ∑ j : Fin S.left.count, S.left.rate c₀ j * (μ (Fin.castAdd S.right.count j) : ℝ) := by
  unfold mixedLeftCost MixedRateList.rate
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [if_true, if_false, Bool.false_eq_true]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem sep_gapRightCost_rate {S : MixedSpec} (c₀ : ℝ) (μ : MixedFastIndex S) :
    ((mixedRightCost S false μ : ℚ) : ℝ) + c₀ * ((mixedRightCost S true μ : ℚ) : ℝ) =
      ∑ j : Fin S.right.count, S.right.rate c₀ j * (μ (Fin.natAdd S.left.count j) : ℝ) := by
  unfold mixedRightCost MixedRateList.rate
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [if_true, if_false, Bool.false_eq_true]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem sep_gapMainCost_decomp {S : MixedSpec} {c₀ : ℝ} (T : OrderedMixedTree S)
    (g : Fin (T.eventCount + 1)) :
    mixedMainCost T.cost c₀ g =
      (∑ p : Fin T.eventCount,
        if g.val ≤ p.val then
          ∑ j : Fin S.left.count, S.left.rate c₀ j * (T.index p (Fin.castAdd S.right.count j) : ℝ)
        else
          ∑ j : Fin S.right.count, S.right.rate c₀ j * (T.index p (Fin.natAdd S.left.count j) : ℝ)) +
      (if S.damped then c₀ * (T.homogeneousCost g : ℝ) else 0) := by
  classical
  unfold mixedMainCost OrderedMixedTree.cost
  have hpt : ∀ p : Fin T.eventCount,
      ((if g.val ≤ p.val then mixedLeftCost S false (T.index p)
        else mixedRightCost S false (T.index p) : ℚ) : ℝ) +
        c₀ * ((if g.val ≤ p.val then mixedLeftCost S true (T.index p)
          else mixedRightCost S true (T.index p) : ℚ) : ℝ) =
      if g.val ≤ p.val then
        ∑ j : Fin S.left.count, S.left.rate c₀ j * (T.index p (Fin.castAdd S.right.count j) : ℝ)
      else
        ∑ j : Fin S.right.count, S.right.rate c₀ j * (T.index p (Fin.natAdd S.left.count j) : ℝ) := by
    intro p
    split_ifs
    · exact sep_gapLeftCost_rate c₀ (T.index p)
    · exact sep_gapRightCost_rate c₀ (T.index p)
  push_cast
  rw [mul_add, Finset.mul_sum, ← add_assoc, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun p _ => hpt p]
  congr 1
  split_ifs <;> simp

private theorem sep_optionPiece_nat {N : ℕ} (gapVal parentVal : ℕ) (child : Option (Fin N)) :
    ∃ k : ℕ,
      ((match child with
        | none => if gapVal ≤ parentVal then (1 : ℚ) else (0 : ℚ)
        | some i => if i.val < gapVal ∧ gapVal ≤ parentVal then (1 : ℚ) else (0 : ℚ)) : ℚ) =
        (k : ℚ) := by
  cases child with
  | none =>
      by_cases h : gapVal ≤ parentVal
      · exact ⟨1, by simp [h]⟩
      · exact ⟨0, by simp [h]⟩
  | some i =>
      by_cases h : i.val < gapVal ∧ gapVal ≤ parentVal
      · exact ⟨1, by simp [h]⟩
      · exact ⟨0, by simp [h]⟩

private theorem sep_list_nat (l : List ℚ) (hl : ∀ a ∈ l, ∃ k : ℕ, a = (k : ℚ)) :
    ∃ k : ℕ, l.sum = (k : ℚ) := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a t ih =>
      obtain ⟨ka, ha⟩ := hl a (by simp)
      obtain ⟨kt, ht⟩ := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
      refine ⟨ka + kt, ?_⟩
      simp [ha, ht]

private theorem sep_finset_nat {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, ∃ k : ℕ, f i = (k : ℚ)) : ∃ k : ℕ, ∑ i ∈ s, f i = (k : ℚ) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
      obtain ⟨ka, hka⟩ := hf a (Finset.mem_insert_self a s)
      obtain ⟨ks, hks⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      refine ⟨ka + ks, ?_⟩
      rw [Finset.sum_insert ha, hka, hks]
      norm_cast

private theorem sep_homogeneousCost_nat {S : MixedSpec} (T : OrderedMixedTree S)
    (g : Fin (T.eventCount + 1)) : ∃ k : ℕ, T.homogeneousCost g = (k : ℚ) := by
  classical
  have hpar : ∀ parent : Fin T.eventCount,
      ∃ n : ℕ, ((T.children parent).map (fun child => match child with
        | none => if g.val ≤ parent.val then (1 : ℚ) else 0
        | some i => if i.val < g.val ∧ g.val ≤ parent.val then 1 else 0)).sum = (n : ℚ) := by
    intro parent
    refine sep_list_nat _ ?_
    intro a ha
    obtain ⟨child, _, rfl⟩ := List.mem_map.mp ha
    cases child with
    | none =>
        by_cases h : g.val ≤ parent.val
        · exact ⟨1, by simp [h]⟩
        · exact ⟨0, by simp [h]⟩
    | some i =>
        by_cases h : i.val < g.val ∧ g.val ≤ parent.val
        · exact ⟨1, by simp [h]⟩
        · exact ⟨0, by simp [h]⟩
  choose m hm using hpar
  refine ⟨(if g.val = T.eventCount then 1 else 0) + ∑ parent, m parent, ?_⟩
  unfold OrderedMixedTree.homogeneousCost
  rw [Nat.cast_add, Nat.cast_sum]
  congr 1
  · split_ifs <;> norm_num
  · exact Finset.sum_congr rfl fun parent _ => hm parent

private def sepSlopeDenom (S : MixedSpec) : ℕ :=
  Nat.lcm
    ((Finset.univ : Finset (Fin S.left.count)).lcm fun j => (S.left.slope j).den)
    ((Finset.univ : Finset (Fin S.right.count)).lcm fun j => (S.right.slope j).den)

private theorem sepSlopeDenom_pos (S : MixedSpec) : 0 < sepSlopeDenom S := by
  have hleft : ((Finset.univ : Finset (Fin S.left.count)).lcm fun j => (S.left.slope j).den) ≠ 0 := by
    rw [Finset.lcm_ne_zero_iff]
    intro j _
    exact (Rat.den_pos _).ne'
  have hright : ((Finset.univ : Finset (Fin S.right.count)).lcm fun j => (S.right.slope j).den) ≠ 0 := by
    rw [Finset.lcm_ne_zero_iff]
    intro j _
    exact (Rat.den_pos _).ne'
  have hne : sepSlopeDenom S ≠ 0 := by
    rw [sepSlopeDenom]
    intro hzero
    set a := (Finset.univ : Finset (Fin S.left.count)).lcm fun j => (S.left.slope j).den
    set b := (Finset.univ : Finset (Fin S.right.count)).lcm fun j => (S.right.slope j).den
    have hmul : a.gcd b * a.lcm b = a * b := Nat.gcd_mul_lcm a b
    rw [hzero, mul_zero] at hmul
    rcases Nat.mul_eq_zero.mp hmul.symm with h | h
    · exact hleft h
    · exact hright h
  exact Nat.pos_of_ne_zero hne

private theorem sep_leftDen_dvd (S : MixedSpec) (j : Fin S.left.count) :
    (S.left.slope j).den ∣ sepSlopeDenom S := by
  refine Nat.dvd_trans
    (Finset.dvd_lcm (s := (Finset.univ : Finset (Fin S.left.count)))
      (f := fun j => (S.left.slope j).den) (Finset.mem_univ j)) ?_
  exact Nat.dvd_lcm_left _ _

private theorem sep_rightDen_dvd (S : MixedSpec) (j : Fin S.right.count) :
    (S.right.slope j).den ∣ sepSlopeDenom S := by
  refine Nat.dvd_trans
    (Finset.dvd_lcm (s := (Finset.univ : Finset (Fin S.right.count)))
      (f := fun j => (S.right.slope j).den) (Finset.mem_univ j)) ?_
  exact Nat.dvd_lcm_right _ _

private theorem sep_rat_mul_denom_int (q : ℚ) {d : ℕ} (hd : q.den ∣ d) :
    ∃ z : ℤ, q * (d : ℚ) = z := by
  obtain ⟨k, hk⟩ := hd
  refine ⟨q.num * (k : ℤ), ?_⟩
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_pos q).ne'
  have hqd : q * (q.den : ℚ) = (q.num : ℚ) := by
    nth_rw 1 [← q.num_div_den]
    exact div_mul_cancel₀ _ hden
  have hdcast : (d : ℚ) = (q.den : ℚ) * (k : ℚ) := by exact_mod_cast hk
  calc
    q * (d : ℚ) = q * ((q.den : ℚ) * (k : ℚ)) := by rw [hdcast]
    _ = (q * (q.den : ℚ)) * (k : ℚ) := by rw [mul_assoc]
    _ = (q.num : ℚ) * (k : ℚ) := by rw [hqd]
    _ = ((q.num * (k : ℤ) : ℤ) : ℚ) := by norm_cast

private theorem sep_nat_mul_int (k : ℕ) {q : ℚ} (hq : ∃ z : ℤ, q = z) : ∃ z : ℤ, (k : ℚ) * q = z := by
  obtain ⟨z, hz⟩ := hq
  refine ⟨(k : ℤ) * z, ?_⟩
  rw [hz]
  norm_cast

private theorem sep_sum_int {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, ∃ z : ℤ, f i = z) : ∃ z : ℤ, ∑ i ∈ s, f i = z := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
      obtain ⟨za, hza⟩ := hf a (Finset.mem_insert_self a s)
      obtain ⟨zs, hzs⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      refine ⟨za + zs, ?_⟩
      rw [Finset.sum_insert ha, hza, hzs]
      norm_cast

private theorem sep_leftSlope_integral {S : MixedSpec} (μ : MixedFastIndex S) :
    ∃ z : ℤ, mixedLeftCost S true μ * (sepSlopeDenom S : ℚ) = z := by
  unfold mixedLeftCost
  obtain ⟨z, hz⟩ := sep_sum_int Finset.univ
    (fun j => (S.left.slope j) * (μ (Fin.castAdd S.right.count j) : ℚ) * (sepSlopeDenom S : ℚ))
    (fun j _ => by
      obtain ⟨z, hz⟩ := sep_rat_mul_denom_int (S.left.slope j) (sep_leftDen_dvd S j)
      obtain ⟨w, hw⟩ := sep_nat_mul_int (μ (Fin.castAdd S.right.count j)) ⟨z, hz⟩
      exact ⟨w, by
        calc
          S.left.slope j * (μ (Fin.castAdd S.right.count j) : ℚ) * (sepSlopeDenom S : ℚ) =
              (μ (Fin.castAdd S.right.count j) : ℚ) *
                (S.left.slope j * (sepSlopeDenom S : ℚ)) := by ring
          _ = w := hw⟩)
  refine ⟨z, ?_⟩
  rw [Finset.sum_mul]
  exact hz

private theorem sep_rightSlope_integral {S : MixedSpec} (μ : MixedFastIndex S) :
    ∃ z : ℤ, mixedRightCost S true μ * (sepSlopeDenom S : ℚ) = z := by
  unfold mixedRightCost
  obtain ⟨z, hz⟩ := sep_sum_int Finset.univ
    (fun j => (S.right.slope j) * (μ (Fin.natAdd S.left.count j) : ℚ) * (sepSlopeDenom S : ℚ))
    (fun j _ => by
      obtain ⟨z, hz⟩ := sep_rat_mul_denom_int (S.right.slope j) (sep_rightDen_dvd S j)
      obtain ⟨w, hw⟩ := sep_nat_mul_int (μ (Fin.natAdd S.left.count j)) ⟨z, hz⟩
      exact ⟨w, by
        calc
          S.right.slope j * (μ (Fin.natAdd S.left.count j) : ℚ) * (sepSlopeDenom S : ℚ) =
              (μ (Fin.natAdd S.left.count j) : ℚ) *
                (S.right.slope j * (sepSlopeDenom S : ℚ)) := by ring
          _ = w := hw⟩)
  refine ⟨z, ?_⟩
  rw [Finset.sum_mul]
  exact hz

private theorem sep_costSlope_integral {S : MixedSpec} (T : OrderedMixedTree S)
    (g : Fin (T.eventCount + 1)) :
    ∃ z : ℤ, (T.cost g).2 * (sepSlopeDenom S : ℚ) = z := by
  classical
  have hparent (p : Fin T.eventCount) :
      ∃ z : ℤ, (if g.val ≤ p.val then mixedLeftCost S true (T.index p)
        else mixedRightCost S true (T.index p)) * (sepSlopeDenom S : ℚ) = z := by
    split_ifs
    · exact sep_leftSlope_integral (T.index p)
    · exact sep_rightSlope_integral (T.index p)
  obtain ⟨zsum, hsum⟩ := sep_sum_int Finset.univ
    (fun p => (if g.val ≤ p.val then mixedLeftCost S true (T.index p)
      else mixedRightCost S true (T.index p)) * (sepSlopeDenom S : ℚ)) (fun p _ => hparent p)
  obtain ⟨k, hk⟩ := sep_homogeneousCost_nat T g
  refine ⟨zsum + if S.damped then (k : ℤ) * sepSlopeDenom S else 0, ?_⟩
  simp only [OrderedMixedTree.cost]
  rw [add_mul]
  have hmul := Finset.sum_mul Finset.univ
    (fun parent : Fin T.eventCount =>
      if g.val ≤ parent.val then mixedLeftCost S true (T.index parent)
        else mixedRightCost S true (T.index parent))
    (sepSlopeDenom S : ℚ)
  rw [hmul, hsum, hk]
  split_ifs with hd
  · norm_cast
  · simp

private def sepSlopeBall (S : MixedSpec) (K₀ ν : ℝ) : Set ℚ :=
  {B | ∃ z : ℤ, B * (sepSlopeDenom S : ℚ) = (z : ℚ) ∧ |(B : ℝ)| ≤ K₀ * ν}

private theorem sep_slopeBall_finite (S : MixedSpec) (K₀ ν : ℝ) : (sepSlopeBall S K₀ ν).Finite := by
  by_cases hM : K₀ * ν < 0
  · refine Set.Finite.subset (Set.finite_empty) ?_
    intro B hB
    obtain ⟨_, _, habs⟩ := hB
    exact absurd (lt_of_le_of_lt habs hM) (not_lt.mpr (abs_nonneg _))
  · push_neg at hM
    let D := sepSlopeDenom S
    let N : ℕ := Nat.ceil ((K₀ * ν) * (D : ℝ))
    have hsub : sepSlopeBall S K₀ ν ⊆ (fun z : ℤ => (z : ℚ) / (D : ℚ)) '' Set.Icc (-(N : ℤ)) N := by
      intro B hB
      obtain ⟨z, hz, habs⟩ := hB
      have hzabs : |(z : ℝ)| ≤ (K₀ * ν) * (D : ℝ) := by
        have hcast : (B : ℝ) * (D : ℝ) = (z : ℝ) := by exact_mod_cast hz
        rw [← hcast, abs_mul, abs_of_nonneg (a := (D : ℝ)) (Nat.cast_nonneg D)]
        exact mul_le_mul_of_nonneg_right habs (Nat.cast_nonneg _)
      have hN : |(z : ℝ)| ≤ (N : ℝ) := hzabs.trans (Nat.le_ceil _)
      have hI : z ∈ Set.Icc (-(N : ℤ)) (N : ℤ) := by
        rw [abs_le] at hN
        rw [Set.mem_Icc]
        exact_mod_cast hN
      refine ⟨z, hI, ?_⟩
      have hD : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (sepSlopeDenom_pos S).ne'
      rw [div_eq_iff hD]
      exact hz.symm
    exact ((Set.finite_Icc (-(N : ℤ)) (N : ℤ)).image _).subset hsub

private theorem sep_mainCost_combination {S : MixedSpec} {c₀ : ℝ}
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j) (hc₀ : 0 ≤ c₀)
    (T : OrderedMixedTree S) (g : Fin (T.eventCount + 1)) :
    ∃ (nL : Fin S.left.count → ℕ) (nR : Fin S.right.count → ℕ) (h : ℕ),
      mixedMainCost T.cost c₀ g =
        (∑ j, (nL j : ℝ) * S.left.rate c₀ j) + (∑ j, (nR j : ℝ) * S.right.rate c₀ j) +
          (if S.damped then c₀ * (h : ℝ) else 0) ∧
      (if S.damped then (h : ℚ) = T.homogeneousCost g else h = 0) := by
  classical
  let leftP := Finset.univ.filter (fun p : Fin T.eventCount => g.val ≤ p.val)
  let rightP := Finset.univ.filter (fun p : Fin T.eventCount => ¬ g.val ≤ p.val)
  let nL : Fin S.left.count → ℕ := fun j =>
    ∑ p ∈ leftP, T.index p (Fin.castAdd S.right.count j)
  let nR : Fin S.right.count → ℕ := fun j =>
    ∑ p ∈ rightP, T.index p (Fin.natAdd S.left.count j)
  obtain ⟨k, hk⟩ := sep_homogeneousCost_nat T g
  refine ⟨nL, nR, if S.damped then k else 0, ?_, ?_⟩
  · rw [sep_gapMainCost_decomp]
    have hsplit : (∑ p : Fin T.eventCount,
        if g.val ≤ p.val then
          ∑ j : Fin S.left.count, S.left.rate c₀ j * (T.index p (Fin.castAdd S.right.count j) : ℝ)
        else
          ∑ j : Fin S.right.count, S.right.rate c₀ j *
            (T.index p (Fin.natAdd S.left.count j) : ℝ)) =
        (∑ p ∈ leftP, ∑ j, S.left.rate c₀ j * (T.index p (Fin.castAdd S.right.count j) : ℝ)) +
          (∑ p ∈ rightP, ∑ j, S.right.rate c₀ j * (T.index p (Fin.natAdd S.left.count j) : ℝ)) := by
      simpa [leftP, rightP] using Finset.sum_ite (s := Finset.univ)
        (p := fun p : Fin T.eventCount => g.val ≤ p.val)
        (f := fun p => ∑ j, S.left.rate c₀ j * (T.index p (Fin.castAdd S.right.count j) : ℝ))
        (g := fun p => ∑ j, S.right.rate c₀ j * (T.index p (Fin.natAdd S.left.count j) : ℝ))
    rw [hsplit]
    have hL : (∑ p ∈ leftP, ∑ j, S.left.rate c₀ j * (T.index p (Fin.castAdd S.right.count j) : ℝ)) =
        ∑ j, (nL j : ℝ) * S.left.rate c₀ j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum, mul_comm]
      congr 1
      simp [nL, Nat.cast_sum]
    have hR : (∑ p ∈ rightP, ∑ j, S.right.rate c₀ j * (T.index p (Fin.natAdd S.left.count j) : ℝ)) =
        ∑ j, (nR j : ℝ) * S.right.rate c₀ j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum, mul_comm]
      congr 1
      simp [nR, Nat.cast_sum]
    rw [hL, hR, hk]
    split_ifs <;> simp
  · split_ifs with hd
    · simpa [hd] using hk.symm
    · rfl

private theorem sep_mainCost_nonneg {S : MixedSpec} {c₀ : ℝ}
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j) (hc₀ : 0 ≤ c₀)
    (T : OrderedMixedTree S) (g : Fin (T.eventCount + 1)) : 0 ≤ mixedMainCost T.cost c₀ g := by
  obtain ⟨nL, nR, h, heq, _⟩ := sep_mainCost_combination hrates hc₀ T g
  rw [heq]
  have hL : 0 ≤ ∑ j, (nL j : ℝ) * S.left.rate c₀ j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hrates.1 j).le
  have hR : 0 ≤ ∑ j, (nR j : ℝ) * S.right.rate c₀ j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hrates.2 j).le
  have hH : 0 ≤ if S.damped then c₀ * (h : ℝ) else 0 := by
    split_ifs
    · exact mul_nonneg hc₀ (Nat.cast_nonneg _)
    · exact le_rfl
  linarith

private theorem sep_bounded_fun_finite {ι : Type*} [Fintype ι] (N : ℕ) :
    {n : ι → ℕ | ∀ i, n i ≤ N}.Finite := by
  classical
  let φ : {n : ι → ℕ // ∀ i, n i ≤ N} → (ι → Fin (N + 1)) :=
    fun n i => ⟨n.1 i, Nat.lt_succ_of_le (n.2 i)⟩
  have hinj : Function.Injective φ := by
    intro a b h
    ext i
    exact congrArg Fin.val (congrFun h i)
  haveI : Finite {n : ι → ℕ // ∀ i, n i ≤ N} := Finite.of_injective φ hinj
  exact (Set.finite_univ.image (Subtype.val : {n : ι → ℕ // ∀ i, n i ≤ N} → ι → ℕ)).subset
    (by
      intro n hn
      exact ⟨⟨n, hn⟩, Set.mem_univ _, rfl⟩)

private theorem sep_charge_below_finite {S : MixedSpec} {c₀ : ℝ}
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j) (hc₀ : 0 < c₀) (M : ℝ) :
    {ν : ℝ | ν ≤ M ∧ ν ∈ mixedTreeChargeSet S c₀}.Finite := by
  by_cases hM : M < 0
  · refine Set.Finite.subset (Set.finite_empty) ?_
    intro ν hν
    rcases hν.2 with ⟨T, hT⟩
    simp only [mixedMainCharges, Finset.mem_image] at hT
    obtain ⟨g, -, hg⟩ := hT
    have hnn := sep_mainCost_nonneg hrates hc₀.le T g
    rw [hg] at hnn
    exact absurd (lt_of_le_of_lt (hnn.trans hν.1) hM) (lt_irrefl (0 : ℝ))
  · push_neg at hM
    let NL : ℕ := Finset.univ.sup fun j : Fin S.left.count => Nat.floor (M / S.left.rate c₀ j)
    let NR : ℕ := Finset.univ.sup fun j : Fin S.right.count => Nat.floor (M / S.right.rate c₀ j)
    let NH : ℕ := Nat.floor (M / c₀)
    let value : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) × ℕ → ℝ := fun p =>
      (∑ j, (p.1 j : ℝ) * S.left.rate c₀ j) + (∑ j, (p.2.1 j : ℝ) * S.right.rate c₀ j) +
        (if S.damped then c₀ * (p.2.2 : ℝ) else 0)
    have hLfin := sep_bounded_fun_finite (ι := Fin S.left.count) NL
    have hRfin := sep_bounded_fun_finite (ι := Fin S.right.count) NR
    have hHfin : {h : ℕ | h ≤ NH}.Finite := (Finset.range (NH + 1)).finite_toSet.subset
      (by
        intro h hh
        rw [Finset.mem_coe, Finset.mem_range]
        exact Nat.lt_succ_of_le hh)
    have himage : (value '' (({n : Fin S.left.count → ℕ | ∀ j, n j ≤ NL}) ×ˢ
        (({n : Fin S.right.count → ℕ | ∀ j, n j ≤ NR}) ×ˢ {h : ℕ | h ≤ NH}))).Finite :=
      ((hLfin.prod (hRfin.prod hHfin)).image value)
    refine himage.subset ?_
    intro ν hν
    rcases hν.2 with ⟨T, hT⟩
    simp only [mixedMainCharges, Finset.mem_image] at hT
    obtain ⟨g, -, hg⟩ := hT
    obtain ⟨nL, nR, h, heq, hcond⟩ := sep_mainCost_combination hrates hc₀.le T g
    have hleL : ∀ j, nL j ≤ NL := by
      intro j
      have hterm : (nL j : ℝ) * S.left.rate c₀ j ≤ mixedMainCost T.cost c₀ g := by
        rw [heq]
        have hs : (nL j : ℝ) * S.left.rate c₀ j ≤ ∑ i, (nL i : ℝ) * S.left.rate c₀ i :=
          Finset.single_le_sum (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hrates.1 i).le)
            (Finset.mem_univ j)
        have hrest : 0 ≤ (∑ i, (nR i : ℝ) * S.right.rate c₀ i) +
            (if S.damped then c₀ * (h : ℝ) else 0) := by
          have hR : 0 ≤ ∑ i, (nR i : ℝ) * S.right.rate c₀ i :=
            Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hrates.2 i).le
          have hH : 0 ≤ if S.damped then c₀ * (h : ℝ) else 0 := by
            split_ifs <;> try exact mul_nonneg hc₀.le (Nat.cast_nonneg _)
            exact le_rfl
          linarith
        linarith
      rw [hg] at hterm
      have hdiv : (nL j : ℝ) ≤ M / S.left.rate c₀ j :=
        (le_div_iff₀ (hrates.1 j)).mpr (hterm.trans hν.1)
      have hfloor : nL j ≤ Nat.floor (M / S.left.rate c₀ j) := Nat.le_floor hdiv
      have hsup : Nat.floor (M / S.left.rate c₀ j) ≤ NL := by
        dsimp [NL]
        exact Finset.le_sup (f := fun j => Nat.floor (M / S.left.rate c₀ j)) (Finset.mem_univ j)
      exact le_trans hfloor hsup
    have hleR : ∀ j, nR j ≤ NR := by
      intro j
      have hterm : (nR j : ℝ) * S.right.rate c₀ j ≤ mixedMainCost T.cost c₀ g := by
        rw [heq]
        have hs : (nR j : ℝ) * S.right.rate c₀ j ≤ ∑ i, (nR i : ℝ) * S.right.rate c₀ i :=
          Finset.single_le_sum (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hrates.2 i).le)
            (Finset.mem_univ j)
        have hrest : 0 ≤ (∑ i, (nL i : ℝ) * S.left.rate c₀ i) +
            (if S.damped then c₀ * (h : ℝ) else 0) := by
          have hL0 : 0 ≤ ∑ i, (nL i : ℝ) * S.left.rate c₀ i :=
            Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hrates.1 i).le
          have hH : 0 ≤ if S.damped then c₀ * (h : ℝ) else 0 := by
            split_ifs <;> try exact mul_nonneg hc₀.le (Nat.cast_nonneg _)
            exact le_rfl
          linarith
        linarith
      rw [hg] at hterm
      have hdiv : (nR j : ℝ) ≤ M / S.right.rate c₀ j :=
        (le_div_iff₀ (hrates.2 j)).mpr (hterm.trans hν.1)
      have hsup : Nat.floor (M / S.right.rate c₀ j) ≤ NR := by
        dsimp [NR]
        exact Finset.le_sup (f := fun j => Nat.floor (M / S.right.rate c₀ j)) (Finset.mem_univ j)
      exact le_trans (Nat.le_floor hdiv) hsup
    have hleH : h ≤ NH := by
      by_cases hd : S.damped
      · have hterm : c₀ * (h : ℝ) ≤ mixedMainCost T.cost c₀ g := by
          rw [heq, hd]
          have hL0 : 0 ≤ ∑ j, (nL j : ℝ) * S.left.rate c₀ j :=
            Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hrates.1 j).le
          have hR0 : 0 ≤ ∑ j, (nR j : ℝ) * S.right.rate c₀ j :=
            Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hrates.2 j).le
          simp only [hd, if_true]
          linarith
        rw [hg] at hterm
        exact Nat.le_floor ((le_div_iff₀ hc₀).mpr (by
          rw [mul_comm]
          exact hterm.trans hν.1))
      · have hdf : S.damped = false := Bool.bool_iff_false.mp hd
        simp only [hdf, if_false] at hcond
        rw [hcond]
        exact Nat.zero_le _
    refine ⟨(nL, nR, h), ?_, ?_⟩
    · rw [Set.mem_prod, Set.mem_prod]
      exact ⟨hleL, hleR, hleH⟩
    · rw [← hg, heq]

private theorem sep_reg_leading {S : MixedSpec} {C : MixedCertificate K S}
    (reg : MixedRegime) (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg) :
    reg.leading 0 = leadValue (clockCoefficient (A.clockExpression 0)) ∧
      reg.leading 1 = leadValue (clockCoefficient (A.clockExpression 1)) := by
  constructor
  · have h := congrArg (fun r : MixedRegime => r.leading 0) hA
    change leadValue (clockCoefficient (A.clockExpression 0)) = reg.leading 0 at h
    exact h.symm
  · have h := congrArg (fun r : MixedRegime => r.leading 1) hA
    change leadValue (clockCoefficient (A.clockExpression 1)) = reg.leading 1 at h
    exact h.symm

private theorem sep_ratio_as_leads {S : MixedSpec} {C : MixedCertificate K S}
    (reg : MixedRegime) (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg) :
    reg.ratio = leadValue (clockCoefficient (A.clockExpression 1)) /
      leadValue (clockCoefficient (A.clockExpression 0)) := by
  rw [← hA]
  rfl

/-- Non-proportional clocks are not scalar multiples by the leading ratio. -/
private theorem sep_clocks_not_proportional {S : MixedSpec} {C : MixedCertificate K S}
    (reg : MixedRegime) (hprop : reg.proportional = false)
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg) :
    clockCoefficient (A.clockExpression 1) ≠
      reg.ratio • clockCoefficient (A.clockExpression 0) := by
  intro heq
  have hdec : decide (clockCoefficient (A.clockExpression 1) =
      (leadValue (clockCoefficient (A.clockExpression 1)) /
        leadValue (clockCoefficient (A.clockExpression 0))) •
          clockCoefficient (A.clockExpression 0)) = false := by
    rw [← hA] at hprop
    change decide (clockCoefficient (A.clockExpression 1) =
      (leadValue (clockCoefficient (A.clockExpression 1)) /
        leadValue (clockCoefficient (A.clockExpression 0))) •
          clockCoefficient (A.clockExpression 0)) = false at hprop
    exact hprop
  apply of_decide_eq_false hdec
  rw [← sep_ratio_as_leads reg A hA]
  exact heq

/-- At the common leading node the second clock is the ratio times the first, and the
detuning `c_W - c₀ c_L` vanishes on every node up to that one. -/
private theorem sep_detuning_lead {S : MixedSpec} {C : MixedCertificate K S}
    (reg : MixedRegime) (hprop : reg.proportional = false)
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg)
    {rL rW : Fin A.primaryCount}
    (hrL : A.clockExpression 0 = .primary rL) (hrW : A.clockExpression 1 = .primary rW)
    (hnodes : sepPrimaryLead (A.primary rL) = sepPrimaryLead (A.primary rW)) :
    let i₀ := sepPrimaryLead (A.primary rL)
    let c₀ := reg.ratio
    let d := sepDetuningCoeff (A.primary rW) (A.primary rL) c₀
    (A.primary rL).coefficient i₀ = reg.leading 0 ∧
      (A.primary rW).coefficient i₀ = reg.leading 1 ∧
      (A.primary rW).coefficient i₀ = c₀ * (A.primary rL).coefficient i₀ ∧
      (∀ j, j ≤ i₀ → d j = 0) ∧ d ≠ 0 := by
  intro i₀ c₀ d
  have hlead := sep_reg_leading reg A hA
  have hcL : clockCoefficient (A.clockExpression 0) = (A.primary rL).coefficient := by
    rw [hrL]; rfl
  have hcW : clockCoefficient (A.clockExpression 1) = (A.primary rW).coefficient := by
    rw [hrW]; rfl
  have hLval : reg.leading 0 = (A.primary rL).coefficient i₀ := by
    rw [hlead.1, hcL, sep_leadValue_eq_primary]
  have hWval : reg.leading 1 = (A.primary rW).coefficient i₀ := by
    rw [hlead.2, hcW, sep_leadValue_eq_primary, ← hnodes]
  have hpos : reg.leading 0 ≠ 0 := by
    rw [hLval]
    exact (ne_of_gt (sepPrimaryLead_spec (A.primary rL)).1)
  have hratio : (A.primary rW).coefficient i₀ = c₀ * (A.primary rL).coefficient i₀ := by
    rw [← hWval, ← hLval]
    dsimp [c₀]
    unfold MixedRegime.ratio
    exact (div_mul_cancel₀ _ hpos).symm
  have hvanish : ∀ j, j ≤ i₀ → d j = 0 := by
    intro j hj
    by_cases hlt : j < i₀
    · have hLz := (sepPrimaryLead_spec (A.primary rL)).2 j hlt
      have hWz := (sepPrimaryLead_spec (A.primary rW)).2 j (by
        rw [← hnodes]
        exact hlt)
      simp [d, sepDetuningCoeff, hLz, hWz]
    · have hjEq : j = i₀ := le_antisymm hj (not_lt.mp hlt)
      subst j
      simp [d, sepDetuningCoeff, hratio]
  have hd : d ≠ 0 := by
    intro hz
    apply sep_clocks_not_proportional reg hprop A hA
    rw [hcL, hcW]
    ext j
    have hj : (A.primary rW).coefficient j - c₀ * (A.primary rL).coefficient j = 0 := by
      simpa [d, sepDetuningCoeff] using congrFun hz j
    have hpt : (A.primary rW).coefficient j = c₀ * (A.primary rL).coefficient j := by
      linarith
    simpa [Pi.smul_apply, smul_eq_mul] using hpt
  exact ⟨hLval.symm, hWval.symm, hratio, hvanish, hd⟩

private theorem sep_detuning_node_gt {r : ℕ} {primary : Fin r → PrimaryCombination D}
    {iW iL : Fin r} {c₀ : ℝ} {i₀ : Fin m}
    (hd : sepDetuningCoeff (primary iW) (primary iL) c₀ ≠ 0)
    (hvanish : ∀ j, j ≤ i₀ → sepDetuningCoeff (primary iW) (primary iL) c₀ j = 0) :
    i₀ < Classical.choose (sep_exists_first_nonzero
      (sepDetuningCoeff (primary iW) (primary iL) c₀) hd) := by
  by_contra hle
  exact (Classical.choose_spec (sep_exists_first_nonzero _ hd)).1 (hvanish _ (not_lt.mp hle))

/-- The scale gap from the common clock node to the first later detuning node is positive. -/
private theorem sep_ratio_exponent_pos {S : MixedSpec} {C : MixedCertificate K S}
    (A : PrimitiveFlagMap (.mixed S C) D) {rL rW : Fin A.primaryCount} (i₀ iH : Fin m)
    (hgt : i₀ < iH) (hLpos : (A.primary rL).coefficient i₀ ≠ 0)
    (hdH : (A.primary rW).coefficient iH ≠ 0 ∨ (A.primary rL).coefficient iH ≠ 0) :
    0 < exponentOfCoordinates m (F.coefficient i₀ - F.coefficient iH) := by
  have hi₀free : i₀ ∉ Set.range F.freeNode := (A.primary rL).primary_logs i₀ hLpos
  have hiHfree : iH ∉ Set.range F.freeNode := by
    rcases hdH with h | h
    · exact (A.primary rW).primary_logs iH h
    · exact (A.primary rL).primary_logs iH h
  exact sep_scale_gap_positive D i₀ iH hgt hi₀free hiHfree

private theorem sep_gap_coord_zero (i₀ iH j : Fin m) (hj : j ≤ i₀) (hle : i₀ ≤ iH) :
    exponentCoordinates m (exponentOfCoordinates m (F.coefficient i₀ - F.coefficient iH)) j = 0 := by
  rw [exponentCoordinates_ofCoordinates]
  simp [F.triangular i₀ j hj, F.triangular iH j (le_trans hj hle)]

private theorem sep_scale_zsmul_coord_zero (i j : Fin m) (hji : j ≤ i) (z : ℤ) :
    exponentCoordinates m (z • exponentOfCoordinates m (-(F.coefficient i))) j = 0 := by
  rw [sep_coordinates_zsmul, Pi.smul_apply, sep_scale_coord_vanish i j hji, smul_zero]

private def sepNetL (μ : MixedMonomial) : ℤ :=
  (μ.clockPower 0 : ℤ) - (μ.inversePower 0 : ℤ)

private def sepNetW (μ : MixedMonomial) : ℤ :=
  (μ.clockPower 1 : ℤ) - (μ.inversePower 1 : ℤ)

private def sepNetH (μ : MixedMonomial) : ℤ :=
  (μ.detuningPower : ℤ) - (μ.inverseDetuningPower : ℤ)

private theorem sep_cast_pred (a : ℕ) :
    (a : ℤ) - 1 ≤ ((a - 1 : ℕ) : ℤ) ∧ ((a - 1 : ℕ) : ℤ) ≤ (a : ℤ) := by
  cases a <;> simp <;> omega

private theorem sep_shift_rate (μ : MixedMonomial) (t : ℕ) :
    (mixedMonomialShift μ t).rate = μ.rate ∧ (mixedMonomialShift μ t).slope = μ.slope := by
  unfold mixedMonomialShift
  split <;> exact ⟨rfl, rfl⟩

private theorem sep_shift_keeps_netL {μ : MixedMonomial} {t : ℕ} (h2 : t ≠ 2) (h3 : t ≠ 3) :
    (mixedMonomialShift μ t).clockPower 0 = μ.clockPower 0 ∧
      (mixedMonomialShift μ t).inversePower 0 = μ.inversePower 0 := by
  match t with
  | 0 => simp [mixedMonomialShift]
  | 1 => simp [mixedMonomialShift]
  | 2 => exact (h2 rfl).elim
  | 3 => exact (h3 rfl).elim
  | 4 => simp [mixedMonomialShift]
  | 5 => simp [mixedMonomialShift]
  | 6 => simp [mixedMonomialShift]
  | 7 => simp [mixedMonomialShift, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  | 8 => simp [mixedMonomialShift, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  | 9 => simp [mixedMonomialShift]
  | 10 => simp [mixedMonomialShift]
  | n + 11 => simp [mixedMonomialShift]

private theorem sep_shift_keeps_netW {μ : MixedMonomial} {t : ℕ} (h7 : t ≠ 7) (h8 : t ≠ 8) :
    (mixedMonomialShift μ t).clockPower 1 = μ.clockPower 1 ∧
      (mixedMonomialShift μ t).inversePower 1 = μ.inversePower 1 := by
  match t with
  | 0 => simp [mixedMonomialShift]
  | 1 => simp [mixedMonomialShift]
  | 2 => simp [mixedMonomialShift, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  | 3 => simp [mixedMonomialShift, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  | 4 => simp [mixedMonomialShift]
  | 5 => simp [mixedMonomialShift]
  | 6 => simp [mixedMonomialShift]
  | 7 => exact (h7 rfl).elim
  | 8 => exact (h8 rfl).elim
  | 9 => simp [mixedMonomialShift]
  | 10 => simp [mixedMonomialShift]
  | n + 11 => simp [mixedMonomialShift]

private theorem sep_shift_keeps_netH {μ : MixedMonomial} {t : ℕ}
    (h4 : t ≠ 4) (h5 : t ≠ 5) (h9 : t ≠ 9) (h10 : t ≠ 10) :
    (mixedMonomialShift μ t).detuningPower = μ.detuningPower ∧
      (mixedMonomialShift μ t).inverseDetuningPower = μ.inverseDetuningPower := by
  match t with
  | 0 => simp [mixedMonomialShift]
  | 1 => simp [mixedMonomialShift]
  | 2 => simp [mixedMonomialShift]
  | 3 => simp [mixedMonomialShift]
  | 4 => exact (h4 rfl).elim
  | 5 => exact (h5 rfl).elim
  | 6 => simp [mixedMonomialShift]
  | 7 => simp [mixedMonomialShift]
  | 8 => simp [mixedMonomialShift]
  | 9 => exact (h9 rfl).elim
  | 10 => exact (h10 rfl).elim
  | n + 11 => simp [mixedMonomialShift]

private theorem sep_shift_netL (μ : MixedMonomial) (t : ℕ) :
    sepNetL μ - 1 ≤ sepNetL (mixedMonomialShift μ t) ∧
      sepNetL (mixedMonomialShift μ t) ≤ sepNetL μ := by
  by_cases h2 : t = 2
  · subst t
    simp only [sepNetL, mixedMonomialShift, Function.update_self]
    have h := sep_cast_pred (μ.clockPower 0)
    constructor <;> omega
  by_cases h3 : t = 3
  · subst t
    simp only [sepNetL, mixedMonomialShift, Function.update_self]
    have hcast : ((μ.inversePower 0 + 1 : ℕ) : ℤ) = (μ.inversePower 0 : ℤ) + 1 := by simp
    rw [hcast]
    constructor <;> omega
  obtain ⟨hcp, hip⟩ := sep_shift_keeps_netL (μ := μ) h2 h3
  simp only [sepNetL, hcp, hip]
  constructor <;> omega

private theorem sep_shift_netW (μ : MixedMonomial) (t : ℕ) :
    sepNetW μ - 1 ≤ sepNetW (mixedMonomialShift μ t) ∧
      sepNetW (mixedMonomialShift μ t) ≤ sepNetW μ := by
  by_cases h7 : t = 7
  · subst t
    simp only [sepNetW, mixedMonomialShift, Function.update_self]
    have h := sep_cast_pred (μ.clockPower 1)
    constructor <;> omega
  by_cases h8 : t = 8
  · subst t
    simp only [sepNetW, mixedMonomialShift, Function.update_self]
    have hcast : ((μ.inversePower 1 + 1 : ℕ) : ℤ) = (μ.inversePower 1 : ℤ) + 1 := by simp
    rw [hcast]
    constructor <;> omega
  obtain ⟨hcp, hip⟩ := sep_shift_keeps_netW (μ := μ) h7 h8
  simp only [sepNetW, hcp, hip]
  constructor <;> omega

private theorem sep_shift_netH (μ : MixedMonomial) (t : ℕ) :
    sepNetH μ - 1 ≤ sepNetH (mixedMonomialShift μ t) ∧
      sepNetH (mixedMonomialShift μ t) ≤ sepNetH μ := by
  by_cases h4 : t = 4
  · subst t
    simp only [sepNetH, mixedMonomialShift]
    have h := sep_cast_pred μ.detuningPower
    constructor <;> omega
  by_cases h5 : t = 5
  · subst t
    simp only [sepNetH, mixedMonomialShift]
    have hcast : ((μ.inverseDetuningPower + 1 : ℕ) : ℤ) =
        (μ.inverseDetuningPower : ℤ) + 1 := by simp
    rw [hcast]
    constructor <;> omega
  by_cases h9 : t = 9
  · subst t
    simp only [sepNetH, mixedMonomialShift]
    have h := sep_cast_pred μ.detuningPower
    constructor <;> omega
  by_cases h10 : t = 10
  · subst t
    simp only [sepNetH, mixedMonomialShift]
    have hcast : ((μ.inverseDetuningPower + 1 : ℕ) : ℤ) =
        (μ.inverseDetuningPower : ℤ) + 1 := by simp
    rw [hcast]
    constructor <;> omega
  obtain ⟨hdp, hip⟩ := sep_shift_keeps_netH (μ := μ) h4 h5 h9 h10
  simp only [sepNetH, hdp, hip]
  constructor <;> omega

private theorem sep_jet_index (n p : ℕ) (rest : ℕ) :
    (p / 11) / 11 ^ rest = p / 11 ^ (rest + 1) := by
  rw [Nat.div_div_eq_div_mul]
  congr 1
  rw [Nat.pow_succ, Nat.mul_comm]

private theorem sep_jet_net_bounds {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    (C : MixedCertificate K S) (word : List (Fin a)) (R : MixedComplexRecipe S) (p : ℕ) :
    let base := R.monomial (p / 11 ^ word.length)
    let jet := (MixedComplexRecipe.jet C word R).monomial p
    (sepNetL base - (word.length : ℤ) ≤ sepNetL jet ∧ sepNetL jet ≤ sepNetL base) ∧
      (sepNetW base - (word.length : ℤ) ≤ sepNetW jet ∧ sepNetW jet ≤ sepNetW base) ∧
      (sepNetH base - (word.length : ℤ) ≤ sepNetH jet ∧ sepNetH jet ≤ sepNetH base) ∧
      jet.rate = base.rate ∧ jet.slope = base.slope := by
  induction word generalizing p with
  | nil =>
      simp [MixedComplexRecipe.jet]
  | cons j rest ih =>
      simp only [List.length_cons]
      have hmon : (MixedComplexRecipe.jet C (j :: rest) R).monomial p =
          mixedMonomialShift ((MixedComplexRecipe.jet C rest R).monomial (p / 11)) (p % 11) := rfl
      have hdiv := sep_jet_index (p := p) rest.length
      have hih := ih (p / 11)
      simp only [List.length_cons, hdiv] at hih
      rw [hmon]
      obtain ⟨hL, hW, hH, hr, hs⟩ := hih
      obtain ⟨hL1, hL2⟩ := sep_shift_netL
        ((MixedComplexRecipe.jet C rest R).monomial (p / 11)) (p % 11)
      obtain ⟨hW1, hW2⟩ := sep_shift_netW
        ((MixedComplexRecipe.jet C rest R).monomial (p / 11)) (p % 11)
      obtain ⟨hH1, hH2⟩ := sep_shift_netH
        ((MixedComplexRecipe.jet C rest R).monomial (p / 11)) (p % 11)
      obtain ⟨hrS, hsS⟩ := sep_shift_rate
        ((MixedComplexRecipe.jet C rest R).monomial (p / 11)) (p % 11)
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · rw [hrS, hr]
      · rw [hsS, hs]

private theorem sep_toNat_sub (z : ℤ) : (z.toNat : ℤ) - ((-z).toNat : ℤ) = z := by
  cases z with
  | ofNat n => simp
  | negSucc n => simp [Int.negSucc_eq]

private theorem sep_separated_nets {S : MixedSpec} (c₀ : ℝ)
    (ν : mixedTreeChargeSet S c₀) (B : ℚ) (l : ℕ) (e : ℤ) :
    let μ := mixedSeparatedMonomial c₀ (some ⟨ν, B, l, e⟩)
    sepNetL μ = (l : ℤ) - e ∧ sepNetW μ = 0 ∧ sepNetH μ = e ∧
      μ.rate 0 = (ν : ℝ) - (B : ℝ) * c₀ ∧ μ.rate 1 = (B : ℝ) ∧ μ.slope = c₀ := by
  have hL : sepNetL (mixedSeparatedMonomial c₀ (some ⟨ν, B, l, e⟩)) = (l : ℤ) - e := by
    have hneg : -((l : ℤ) - e) = e - (l : ℤ) := by ring
    simpa [mixedSeparatedMonomial, sepNetL, Matrix.cons_val_zero, Matrix.cons_val_one, hneg]
      using sep_toNat_sub ((l : ℤ) - e)
  refine ⟨hL, ?_, ?_, ?_, ?_, ?_⟩
  · simp [mixedSeparatedMonomial, sepNetW, Matrix.cons_val_one, Matrix.head_cons]
  · simp [mixedSeparatedMonomial, sepNetH]
  · simp [mixedSeparatedMonomial, Matrix.cons_val_zero]
  · simp [mixedSeparatedMonomial, Matrix.cons_val_one, Matrix.head_cons]
  · simp [mixedSeparatedMonomial]

private theorem sep_derivative_coeff_zero {S : MixedSpec} (R : MixedComplexRecipe S)
    (v : (ℂ × ℂ) × MixedCoefficientPoint S) (vL vW : ℝ) {q : ℕ}
    (h : ∀ x oL oW, R.coefficient q x oL oW = 0) (p : ℕ) (hp : p / 11 = q) :
    ∀ x oL oW, (R.derivative v vL vW).coefficient p x oL oW = 0 := by
  intro x oL oW
  simp only [MixedComplexRecipe.derivative, hp]
  by_cases hmod : p % 11 = 0
  · simp only [hmod, if_true]
    have hfun : (fun y => R.coefficient q y oL oW) = fun _ => (0 : ℂ) := by
      funext y
      exact h y oL oW
    have hL : (fun s => R.coefficient q x s oW) = fun _ => (0 : ℂ) := by
      funext s
      exact h x s oW
    have hW : (fun s => R.coefficient q x oL s) = fun _ => (0 : ℂ) := by
      funext s
      exact h x oL s
    rw [hfun, hL, hW, fderiv_const_apply, deriv_const, deriv_const]
    simp
  · simp only [hmod, if_false, h]
    ring

private theorem sep_jet_coeff_zero {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    (C : MixedCertificate K S) (word : List (Fin a)) (R : MixedComplexRecipe S) {p : ℕ}
    (h : ∀ x oL oW, R.coefficient (p / 11 ^ word.length) x oL oW = 0) :
    ∀ x oL oW, (MixedComplexRecipe.jet C word R).coefficient p x oL oW = 0 := by
  induction word generalizing p with
  | nil =>
      simpa [MixedComplexRecipe.jet] using h
  | cons j rest ih =>
      have hbase : ∀ x oL oW,
          (MixedComplexRecipe.jet C rest R).coefficient (p / 11) x oL oW = 0 := by
        intro x oL oW
        apply ih
        intro y aL aW
        simpa [sep_jet_index (p := p) rest.length, List.length_cons] using h y aL aW
      have hjet : MixedComplexRecipe.jet C (j :: rest) R =
          MixedComplexRecipe.derivative (mixedDirection (C.layout (Pi.single j 1)))
            (C.layout (Pi.single j 1)).1 (C.layout (Pi.single j 1)).2.1
            (MixedComplexRecipe.jet C rest R) := rfl
      rw [hjet]
      exact sep_derivative_coeff_zero _ _ _ _ hbase p rfl

private theorem sep_mixedTerm_of_zero_coeff {model : PrimitiveCertificate K}
    (ρ : MixedTerminalRecipe a) (A : PrimitiveFlagMap model D) (sign : Bool) (p : ℕ)
    (h : ∀ xb oL oW, ρ.coefficient sign p xb oL oW = 0) (ν : FlagExponent m) :
    (mixedTerm ρ A sign p).coeff ν = 0 := by
  have hfun : mixedTermFunction ρ A sign p = fun _ => 0 := by
    funext t
    simp [mixedTermFunction, h]
  unfold mixedTerm flagConstant
  rw [hfun, sep_ordinaryGermAt_zero, map_zero, zero_mul]
  simp

private theorem sep_base_coeff_dichotomy {S : MixedSpec} (c₀ : ℝ) (q : ℕ) :
    (∀ x oL oW, (mixedSeparatedComplexRecipe S c₀).coefficient q x oL oW = 0) ∨
      ∃ i, mixedSeparatedNumbering S c₀ i = q := by
  classical
  by_cases h : ∃ i, mixedSeparatedNumbering S c₀ i = q
  · exact Or.inr h
  · left
    intro x oL oW
    simp [mixedSeparatedComplexRecipe, h]

private theorem sep_separatedSum_witness {S : MixedSpec} (c₀ ν : ℝ) (B : ℚ) (l : ℕ) (e : ℤ)
    {x : MixedCoefficientPoint S} (hx : mixedTreeSeparatedSum c₀ ν B l e x ≠ 0) :
    ∃ T : OrderedMixedTree S, ν ∈ mixedMainCharges T.cost c₀ ∧
      mixedSeparatedCoefficient T.cost c₀ ν B l e ≠ 0 := by
  classical
  by_contra hno
  push_neg at hno
  have hzero (T : OrderedMixedTree S) :
      (if ν ∈ mixedMainCharges T.cost c₀ then
        T.weight x * mixedSeparatedCoefficient T.cost c₀ ν B l e else 0) = 0 := by
    by_cases hν : ν ∈ mixedMainCharges T.cost c₀
    · simp [hν, hno T hν]
    · simp [hν]
  have hsum : mixedTreeSeparatedSum c₀ ν B l e x = 0 := by
    unfold mixedTreeSeparatedSum
    rw [show (fun T : OrderedMixedTree S =>
        if ν ∈ mixedMainCharges T.cost c₀ then
          T.weight x * mixedSeparatedCoefficient T.cost c₀ ν B l e else 0) = fun _ => 0 from
      funext hzero]
    exact tsum_zero
  exact hx hsum

private theorem sep_live_index_bounds {S : MixedSpec} (c₀ : ℝ)
    (ν : mixedTreeChargeSet S c₀) (B : ℚ) (l : ℕ) (e : ℤ)
    (hne : ∃ x : MixedCoefficientPoint S, mixedTreeSeparatedSum c₀ (ν : ℝ) B l e x ≠ 0) :
    ∃ T : OrderedMixedTree S,
      (ν : ℝ) ∈ mixedMainCharges T.cost c₀ ∧
        l < (mixedCollisionCluster T.cost c₀ (ν : ℝ)).card ∧
        -((mixedCollisionCluster T.cost c₀ (ν : ℝ)).card : ℤ) ≤ e ∧
        ∃ j ∈ mixedCollisionCluster T.cost c₀ (ν : ℝ), (T.cost j).2 = B := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨T, hν, hcoeff⟩ := sep_separatedSum_witness c₀ (ν : ℝ) B l e hx
  obtain ⟨hl, he, hj⟩ := sep_separatedCoefficient_bounds T.cost c₀ (ν : ℝ) B l e hcoeff
  exact ⟨T, hν, hl, he, hj⟩

private theorem sep_base_fiber_finite (n q : ℕ) : {p : ℕ | p / 11 ^ n = q}.Finite := by
  have hN : 0 < 11 ^ n := Nat.pow_pos (by decide : 0 < 11)
  have hbound : (q + 1) * 11 ^ n = q * 11 ^ n + 11 ^ n := by
    rw [Nat.add_mul, Nat.one_mul]
  have hset : {p : ℕ | p / 11 ^ n = q} = Set.Ico (q * 11 ^ n) ((q + 1) * 11 ^ n) := by
    ext p
    constructor
    · intro hp
      have hpq : p / 11 ^ n = q := hp
      have hmod : p % 11 ^ n < 11 ^ n := Nat.mod_lt p hN
      have hdiv : p = q * 11 ^ n + p % 11 ^ n := by
        have h := (Nat.div_add_mod p (11 ^ n)).symm
        rw [hpq, Nat.mul_comm] at h
        exact h
      constructor
      · rw [hdiv]
        exact Nat.le_add_right _ _
      · rw [hdiv, hbound]
        exact Nat.add_lt_add_left hmod _
    · intro hp
      have hle : q * 11 ^ n ≤ p := hp.1
      have hlt : p < (q + 1) * 11 ^ n := hp.2
      have hr : p - q * 11 ^ n < 11 ^ n := by
        have hineq : q * 11 ^ n + (p - q * 11 ^ n) < q * 11 ^ n + 11 ^ n := by
          rw [Nat.add_sub_of_le hle, ← hbound]
          exact hlt
        exact (Nat.add_lt_add_iff_left (k := q * 11 ^ n) (n := p - q * 11 ^ n)
          (m := 11 ^ n)).mp hineq
      have hdecomp : p = (p - q * 11 ^ n) + 11 ^ n * q := by
        calc
          p = q * 11 ^ n + (p - q * 11 ^ n) := (Nat.add_sub_of_le hle).symm
          _ = (p - q * 11 ^ n) + q * 11 ^ n := Nat.add_comm _ _
          _ = (p - q * 11 ^ n) + 11 ^ n * q := by
            congr 1
            exact Nat.mul_comm _ _
      have hdiv : p / 11 ^ n = (p - q * 11 ^ n) / 11 ^ n + q := by
        have hquot := Nat.add_mul_div_left (p - q * 11 ^ n) q hN
        rw [← hdecomp] at hquot
        exact hquot
      simp only [Set.mem_setOf_eq]
      rw [hdiv, Nat.div_eq_of_lt hr, Nat.zero_add]
  rw [hset]
  exact Set.finite_Ico _ _

private theorem sep_power_pair_support (x inv : FlagArray m n b) (g : FlagExponent m)
    {Ex Einv : Set (FlagExponent m)}
    (hx : Function.support (sepClockCorrection g x).coeff ⊆
      (AddSubmonoid.closure Ex : Set (FlagExponent m)))
    (hinv : Function.support (sepClockCorrection (-g) inv).coeff ⊆
      (AddSubmonoid.closure Einv : Set (FlagExponent m))) (p q : ℕ) :
    Function.support (x ^ p * inv ^ q).coeff ⊆
      ({((p : ℤ) - (q : ℤ)) • g} : Set (FlagExponent m)) +
        (AddSubmonoid.closure (Ex ∪ Einv) : Set (FlagExponent m)) := by
  have hxfactor : x = CoefficientArray.monomial g * sepClockCorrection g x :=
    (sep_monomial_shift_cancel g x).symm
  have hinvfactor : inv = CoefficientArray.monomial (-g) * sepClockCorrection (-g) inv :=
    (sep_monomial_shift_cancel (-g) inv).symm
  have hxp := sep_power_shifted_support g hxfactor hx p
  have hinvq := sep_power_shifted_support (-g) hinvfactor hinv q
  intro e he
  obtain ⟨e1, he1, e2, he2, hsum⟩ := CoefficientArray.support_mul_subset (x ^ p) (inv ^ q) he
  obtain ⟨a, ha, c1, hc1, h1⟩ := hxp he1
  obtain ⟨b, hb, c2, hc2, h2⟩ := hinvq he2
  have ha' : a = p • g := Set.mem_singleton_iff.mp ha
  have hb' : b = q • (-g) := Set.mem_singleton_iff.mp hb
  refine ⟨((p : ℤ) - (q : ℤ)) • g, Set.mem_singleton _, c1 + c2, ?_, ?_⟩
  · exact AddSubmonoid.add_mem _ (AddSubmonoid.closure_mono Set.subset_union_left hc1)
      (AddSubmonoid.closure_mono Set.subset_union_right hc2)
  · change e1 + e2 = e at hsum
    change a + c1 = e1 at h1
    change b + c2 = e2 at h2
    rw [← hsum, ← h1, ← h2, ha', hb']
    symm
    calc
      p • g + c1 + (q • (-g) + c2) = (p • g + q • (-g)) + (c1 + c2) := by
        rw [add_assoc, add_left_comm c1 (q • (-g)), ← add_assoc]
      _ = ((p : ℤ) - (q : ℤ)) • g + (c1 + c2) := by rw [sep_nsmul_neg_add]

private theorem sep_finite_pairSum_fiber {I J : Type*}
    {A B : Set (FlagExponent m)} (hA : A.IsPWO) (hB : B.IsPWO)
    (f : I → FlagExponent m) (g : J → FlagExponent m)
    (hf : ∀ i, f i ∈ A) (hg : ∀ j, g j ∈ B)
    (hfi : ∀ x, {i | f i = x}.Finite) (hgj : ∀ x, {j | g j = x}.Finite)
    (z : FlagExponent m) : {p : I × J | f p.1 + g p.2 = z}.Finite := by
  let P := Set.antidiagonal A B z
  have hP : P.Finite := Set.AddAntidiagonal.finite_of_isPWO hA hB z
  have hfiber (ab : FlagExponent m × FlagExponent m) :
      {p : I × J | f p.1 = ab.1 ∧ g p.2 = ab.2}.Finite := by
    refine ((hfi ab.1).prod (hgj ab.2)).subset ?_
    intro p hp
    exact ⟨hp.1, hp.2⟩
  refine (hP.biUnion fun ab _ => hfiber ab).subset ?_
  intro p hp
  exact Set.mem_iUnion₂.mpr ⟨(f p.1, g p.2), ⟨hf p.1, hg p.2, hp⟩, ⟨rfl, rfl⟩⟩

private theorem sep_ratioRay_fiber_finite (r : FlagExponent m) (hr : 0 < r)
    (x : FlagExponent m) : {q : ℕ | q • r = x}.Finite := by
  have hmono : StrictMono (fun q : ℕ => q • r) := nsmul_left_strictMono hr
  have hf := (Set.finite_singleton x).preimage hmono.injective.injOn
  have hset : (fun q : ℕ => q • r) ⁻¹' ({x} : Set _) = {q : ℕ | q • r = x} := by
    ext q
    simp
  rw [← hset]
  exact hf

private theorem sep_finite_tripleSum_fiber {I J L : Type*}
    {A B C : Set (FlagExponent m)}
    (hA : PrefixLeftFinite A) (hB : PrefixLeftFinite B) (hC : PrefixLeftFinite C)
    (f : I → FlagExponent m) (g : J → FlagExponent m) (h : L → FlagExponent m)
    (hf : ∀ i, f i ∈ A) (hg : ∀ j, g j ∈ B) (hh : ∀ l, h l ∈ C)
    (hfi : ∀ x, {i | f i = x}.Finite) (hgj : ∀ x, {j | g j = x}.Finite)
    (hhl : ∀ x, {l | h l = x}.Finite) (z : FlagExponent m) :
    {p : (I × J) × L | f p.1.1 + g p.1.2 + h p.2 = z}.Finite := by
  let fg : I × J → FlagExponent m := fun p => f p.1 + g p.2
  have hfg : ∀ p, fg p ∈ A + B := fun p => ⟨f p.1, hf p.1, g p.2, hg p.2, rfl⟩
  have hfgfiber : ∀ x, {p : I × J | fg p = x}.Finite := fun x =>
    sep_finite_pairSum_fiber hA.isPWO hB.isPWO f g hf hg hfi hgj x
  exact sep_finite_pairSum_fiber (hA.add hB).isPWO hC.isPWO fg h hfg hh hfgfiber hhl z

private theorem sep_prefixLeftFinite_chargeSlices {α : Type*} :
    ∀ {m : ℕ} (i : Fin m) (I : Set α) (head : α → ℝ)
      (A : α → Set (FlagExponent m)),
      (∀ t, t ∈ I → PrefixLeftFinite (A t)) →
      (∀ t, t ∈ I → ∀ ν, ν ∈ A t →
        (∀ j, j < i → exponentCoordinates m ν j = 0) ∧ exponentCoordinates m ν i = head t) →
      (∀ M, {x : ℝ | x ≤ M ∧ ∃ t, t ∈ I ∧ head t = x}.Finite) →
      (∀ x, {t : α | t ∈ I ∧ head t = x}.Finite) →
      PrefixLeftFinite (⋃ t ∈ I, A t) := by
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
            have htailEq : Hilbert16.Retest.tailSupport (⋃ t ∈ I, A t) x =
                ⋃ t ∈ {t | t ∈ I ∧ head t = x}, Hilbert16.Retest.tailSupport (A t) x := by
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
            exact PrefixLeftFinite.biUnion (hFiberFinite x) (by intro t ht; exact (hA t ht.1).2 x)
      | succ i =>
          constructor
          · intro M
            refine (Set.finite_singleton (0 : ℝ)).subset ?_
            rintro x ⟨⟨ν, hν, hx⟩, hxM⟩
            rcases Set.mem_iUnion₂.mp hν with ⟨t, ht, hνt⟩
            have hzero := (hCoord t ht ν hνt).1 0 (by simp)
            have hfirst : (ofLex ν).1 = 0 := by simpa [exponentCoordinates] using hzero
            exact Set.mem_singleton_iff.mpr (hx.symm.trans hfirst)
          · intro x
            by_cases hx : x = 0
            · subst x
              let B : α → Set (FlagExponent m) := fun t => Hilbert16.Retest.tailSupport (A t) 0
              have hB : ∀ t, t ∈ I → PrefixLeftFinite (B t) := fun t ht => (hA t ht).2 0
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
                · simpa [exponentCoordinates] using hfull.2
              have htailEq : Hilbert16.Retest.tailSupport (⋃ t ∈ I, A t) 0 = ⋃ t ∈ I, B t := by
                ext ν
                constructor
                · intro hν
                  change toLex (0, ν) ∈ ⋃ t ∈ I, A t at hν
                  rcases Set.mem_iUnion₂.mp hν with ⟨t, ht, hmem⟩
                  exact Set.mem_iUnion₂.mpr ⟨t, ht, hmem⟩
                · intro hν
                  rcases Set.mem_iUnion₂.mp hν with ⟨t, ht, hνt⟩
                  exact Set.mem_iUnion₂.mpr ⟨t, ht, hνt⟩
              rw [htailEq]
              exact ih i I head B hB hCoordB hHeadFinite hFiberFinite
            · have hemp : Hilbert16.Retest.tailSupport (⋃ t ∈ I, A t) x = ∅ := by
                apply Set.eq_empty_iff_forall_notMem.mpr
                intro ν hν
                change toLex (x, ν) ∈ ⋃ t ∈ I, A t at hν
                rcases Set.mem_iUnion₂.mp hν with ⟨t, ht, hνt⟩
                have hzero := (hCoord t ht (toLex (x, ν)) hνt).1 0 (by simp)
                exact hx (by simpa [exponentCoordinates] using hzero)
              rw [hemp]
              exact PrefixLeftFinite.of_finite Set.finite_empty

/-- A product of two series supported on a point plus one monoid stays in that shape. -/
private theorem sep_pointMonoid_mul (x y : FlagArray m n b) (a b : FlagExponent m)
    {E : Set (FlagExponent m)}
    (hx : Function.support x.coeff ⊆
      ({a} : Set (FlagExponent m)) + (AddSubmonoid.closure E : Set (FlagExponent m)))
    (hy : Function.support y.coeff ⊆
      ({b} : Set (FlagExponent m)) + (AddSubmonoid.closure E : Set (FlagExponent m))) :
    Function.support (x * y).coeff ⊆
      ({a + b} : Set (FlagExponent m)) +
        (AddSubmonoid.closure E : Set (FlagExponent m)) := by
  intro e he
  obtain ⟨e1, he1, e2, he2, hsum⟩ := CoefficientArray.support_mul_subset x y he
  obtain ⟨a0, ha0, c1, hc1, h1⟩ := hx he1
  obtain ⟨b0, hb0, c2, hc2, h2⟩ := hy he2
  have ha0' : a0 = a := Set.mem_singleton_iff.mp ha0
  have hb0' : b0 = b := Set.mem_singleton_iff.mp hb0
  refine ⟨a + b, Set.mem_singleton _, c1 + c2, AddSubmonoid.add_mem _ hc1 hc2, ?_⟩
  change e1 + e2 = e at hsum
  change a0 + c1 = e1 at h1
  change b0 + c2 = e2 at h2
  rw [← hsum, ← h1, ← h2, ha0', hb0', add_assoc, add_left_comm c1 b, ← add_assoc]

/-- Support of a mixed monomial array: the two decay exponents, the net clock
and detuning powers, and one correction from the shared monoid. -/
private theorem sep_mixedArray_support {model : PrimitiveCertificate K}
    (A : PrimitiveFlagMap model D)
    {rL rW : Fin A.primaryCount}
    (hrL : A.clockExpression 0 = ClockExpression.primary rL)
    (hrW : A.clockExpression 1 = ClockExpression.primary rW)
    (μ : MixedMonomial) (gL gH : FlagExponent m) {E : Set (FlagExponent m)}
    (hLc : Function.support
      (sepClockCorrection gL (formalClock D (A.clockExpression 0))).coeff ⊆
      (AddSubmonoid.closure E : Set (FlagExponent m)))
    (hWc : Function.support
      (sepClockCorrection gL (formalClock D (A.clockExpression 1))).coeff ⊆
      (AddSubmonoid.closure E : Set (FlagExponent m)))
    (hLi : Function.support (sepClockCorrection (-gL)
      (Ring.inverse (formalClock D (A.clockExpression 0)))).coeff ⊆
      (AddSubmonoid.closure E : Set (FlagExponent m)))
    (hWi : Function.support (sepClockCorrection (-gL)
      (Ring.inverse (formalClock D (A.clockExpression 1)))).coeff ⊆
      (AddSubmonoid.closure E : Set (FlagExponent m)))
    (hHc : Function.support
      (sepClockCorrection gH (formalDetuning A μ.slope)).coeff ⊆
      (AddSubmonoid.closure E : Set (FlagExponent m)))
    (hHi : Function.support (sepClockCorrection (-gH)
      (Ring.inverse (formalDetuning A μ.slope))).coeff ⊆
      (AddSubmonoid.closure E : Set (FlagExponent m))) :
    Function.support (mixedMonomialArray A μ).coeff ⊆
      ({exponentOfCoordinates m (μ.rate 0 • (A.primary rL).coefficient) +
          exponentOfCoordinates m (μ.rate 1 • (A.primary rW).coefficient) +
          sepNetL μ • gL + sepNetW μ • gL + sepNetH μ • gH} :
            Set (FlagExponent m)) +
        (AddSubmonoid.closure E : Set (FlagExponent m)) := by
  let cL := formalClock D (A.clockExpression 0)
  let cW := formalClock D (A.clockExpression 1)
  let iL := Ring.inverse cL
  let iW := Ring.inverse cW
  let hArr := formalDetuning A μ.slope
  let hInv := Ring.inverse hArr
  let dL := formalDecayRate D (A.clockExpression 0) (μ.rate 0)
  let dW := formalDecayRate D (A.clockExpression 1) (μ.rate 1)
  let expL := exponentOfCoordinates m (μ.rate 0 • (A.primary rL).coefficient)
  let expW := exponentOfCoordinates m (μ.rate 1 • (A.primary rW).coefficient)
  have hdL : Function.support dL.coeff ⊆ {expL} := by
    dsimp [dL, expL]
    rw [hrL]
    exact sep_formalDecayRate_support rL (μ.rate 0)
  have hdW : Function.support dW.coeff ⊆ {expW} := by
    dsimp [dW, expW]
    rw [hrW]
    exact sep_formalDecayRate_support rW (μ.rate 1)
  have hdecay : Function.support (dL * dW).coeff ⊆ {expL + expW} := by
    intro e he
    obtain ⟨e1, he1, e2, he2, hsum⟩ := CoefficientArray.support_mul_subset dL dW he
    have he1' : e1 = expL := Set.mem_singleton_iff.mp (hdL he1)
    have he2' : e2 = expW := Set.mem_singleton_iff.mp (hdW he2)
    change e1 + e2 = e at hsum
    apply Set.mem_singleton_iff.mpr
    rw [← hsum, he1', he2']
  have hdecayM : Function.support (dL * dW).coeff ⊆
      ({expL + expW} : Set (FlagExponent m)) +
        (AddSubmonoid.closure E : Set (FlagExponent m)) := by
    intro e he
    refine ⟨expL + expW, Set.mem_singleton _, 0, AddSubmonoid.zero_mem _, ?_⟩
    rw [Set.mem_singleton_iff.mp (hdecay he)]
    exact add_zero (expL + expW)
  have hcp0 := sep_power_shifted_support gL (sep_monomial_shift_cancel gL cL).symm
    (by simpa [cL, sepClockCorrection] using hLc) (μ.clockPower 0)
  have hcp1 := sep_power_shifted_support gL (sep_monomial_shift_cancel gL cW).symm
    (by simpa [cW, sepClockCorrection] using hWc) (μ.clockPower 1)
  have hip0 := sep_power_shifted_support (-gL) (sep_monomial_shift_cancel (-gL) iL).symm
    (by simpa [iL, cL, sepClockCorrection] using hLi) (μ.inversePower 0)
  have hip1 := sep_power_shifted_support (-gL) (sep_monomial_shift_cancel (-gL) iW).symm
    (by simpa [iW, cW, sepClockCorrection] using hWi) (μ.inversePower 1)
  have hclocks := sep_pointMonoid_mul (cL ^ μ.clockPower 0) (cW ^ μ.clockPower 1)
    (μ.clockPower 0 • gL) (μ.clockPower 1 • gL) hcp0 hcp1
  have hinvs := sep_pointMonoid_mul (iL ^ μ.inversePower 0) (iW ^ μ.inversePower 1)
    (μ.inversePower 0 • (-gL)) (μ.inversePower 1 • (-gL)) hip0 hip1
  have hci := sep_pointMonoid_mul (cL ^ μ.clockPower 0 * cW ^ μ.clockPower 1)
    (iL ^ μ.inversePower 0 * iW ^ μ.inversePower 1)
    (μ.clockPower 0 • gL + μ.clockPower 1 • gL)
    (μ.inversePower 0 • (-gL) + μ.inversePower 1 • (-gL)) hclocks hinvs
  have hdet0 := sep_power_pair_support hArr hInv gH
    (by simpa [hArr] using hHc) (by simpa [hInv, hArr] using hHi)
    μ.detuningPower μ.inverseDetuningPower
  have hdet : Function.support (hArr ^ μ.detuningPower * hInv ^ μ.inverseDetuningPower).coeff ⊆
      ({sepNetH μ • gH} : Set (FlagExponent m)) +
        (AddSubmonoid.closure E : Set (FlagExponent m)) := by
    intro e he
    obtain ⟨b0, hb0, c, hc, hsum⟩ := hdet0 he
    refine ⟨sepNetH μ • gH, Set.mem_singleton _, c, ?_, ?_⟩
    · rw [Set.union_self] at hc
      exact hc
    · change b0 + c = e at hsum
      rw [← hsum, Set.mem_singleton_iff.mp hb0]
      simp [sepNetH]
  have hbody := sep_pointMonoid_mul (dL * dW)
    ((cL ^ μ.clockPower 0 * cW ^ μ.clockPower 1) *
      (iL ^ μ.inversePower 0 * iW ^ μ.inversePower 1))
    (expL + expW)
    ((μ.clockPower 0 • gL + μ.clockPower 1 • gL) +
      (μ.inversePower 0 • (-gL) + μ.inversePower 1 • (-gL)))
    hdecayM hci
  have hall := sep_pointMonoid_mul
    ((dL * dW) * ((cL ^ μ.clockPower 0 * cW ^ μ.clockPower 1) *
      (iL ^ μ.inversePower 0 * iW ^ μ.inversePower 1)))
    (hArr ^ μ.detuningPower * hInv ^ μ.inverseDetuningPower)
    ((expL + expW) + ((μ.clockPower 0 • gL + μ.clockPower 1 • gL) +
      (μ.inversePower 0 • (-gL) + μ.inversePower 1 • (-gL))))
    (sepNetH μ • gH) hbody hdet
  intro e he
  -- `mixedMonomialArray` multiplies on the left; the support product groups clocks with inverses.
  have hassoc :
      ((dL * dW) * ((cL ^ μ.clockPower 0 * cW ^ μ.clockPower 1) *
          (iL ^ μ.inversePower 0 * iW ^ μ.inversePower 1))) *
        (hArr ^ μ.detuningPower * hInv ^ μ.inverseDetuningPower) =
      mixedMonomialArray A μ := by
    unfold mixedMonomialArray
    dsimp only [dL, dW, cL, cW, iL, iW, hArr, hInv]
    congr 1
    rw [← mul_assoc]
  have he' := hall (by rwa [← hassoc] at he)
  obtain ⟨b0, hb0, c, hc, hsum⟩ := he'
  have hpairL : μ.clockPower 0 • gL + μ.inversePower 0 • (-gL) = sepNetL μ • gL := by
    simpa [sepNetL] using sep_nsmul_neg_add gL (μ.clockPower 0) (μ.inversePower 0)
  have hpairW : μ.clockPower 1 • gL + μ.inversePower 1 • (-gL) = sepNetW μ • gL := by
    simpa [sepNetW] using sep_nsmul_neg_add gL (μ.clockPower 1) (μ.inversePower 1)
  have hbase : b0 = expL + expW + sepNetL μ • gL + sepNetW μ • gL + sepNetH μ • gH := by
    rw [Set.mem_singleton_iff.mp hb0]
    calc
      (expL + expW) + ((μ.clockPower 0 • gL + μ.clockPower 1 • gL) +
          (μ.inversePower 0 • (-gL) + μ.inversePower 1 • (-gL))) + sepNetH μ • gH =
          (expL + expW) +
            (((μ.clockPower 0 • gL + μ.clockPower 1 • gL) + μ.inversePower 0 • (-gL)) +
              μ.inversePower 1 • (-gL)) + sepNetH μ • gH := by
        rw [← add_assoc (μ.clockPower 0 • gL + μ.clockPower 1 • gL)]
      _ = (expL + expW) +
            ((μ.clockPower 0 • gL + (μ.clockPower 1 • gL + μ.inversePower 0 • (-gL))) +
              μ.inversePower 1 • (-gL)) + sepNetH μ • gH := by
        rw [add_assoc (μ.clockPower 0 • gL)]
      _ = (expL + expW) +
            ((μ.clockPower 0 • gL + (μ.inversePower 0 • (-gL) + μ.clockPower 1 • gL)) +
              μ.inversePower 1 • (-gL)) + sepNetH μ • gH := by
        rw [add_comm (μ.clockPower 1 • gL) (μ.inversePower 0 • (-gL))]
      _ = (expL + expW) +
            (((μ.clockPower 0 • gL + μ.inversePower 0 • (-gL)) + μ.clockPower 1 • gL) +
              μ.inversePower 1 • (-gL)) + sepNetH μ • gH := by
        rw [← add_assoc (μ.clockPower 0 • gL)]
      _ = (expL + expW) +
            ((μ.clockPower 0 • gL + μ.inversePower 0 • (-gL)) +
              (μ.clockPower 1 • gL + μ.inversePower 1 • (-gL))) + sepNetH μ • gH := by
        rw [add_assoc (μ.clockPower 0 • gL + μ.inversePower 0 • (-gL))]
      _ = expL + expW + (μ.clockPower 0 • gL + μ.inversePower 0 • (-gL)) +
            (μ.clockPower 1 • gL + μ.inversePower 1 • (-gL)) + sepNetH μ • gH := by
        rw [← add_assoc (expL + expW)]
      _ = expL + expW + sepNetL μ • gL + sepNetW μ • gL + sepNetH μ • gH := by
        rw [hpairL, hpairW]
  refine ⟨expL + expW + sepNetL μ • gL + sepNetW μ • gL + sepNetH μ • gH,
    Set.mem_singleton _, c, hc, ?_⟩
  change b0 + c = e at hsum
  rw [← hsum, hbase]

/-- A nonnegative drop from a bounded integer interval is a natural number at most that bound. -/
private theorem sep_int_drop {base jet : ℤ} {n : ℕ}
    (hlo : base - (n : ℤ) ≤ jet) (hhi : jet ≤ base) :
    ∃ t : ℕ, t ≤ n ∧ jet = base - (t : ℤ) := by
  have hnn : 0 ≤ base - jet := sub_nonneg.mpr hhi
  refine ⟨(base - jet).toNat, ?_, ?_⟩
  · have hle : base - jet ≤ (n : ℤ) := by linarith
    rw [← Int.toNat_of_nonneg hnn] at hle
    exact Int.ofNat_le.mp hle
  · rw [Int.toNat_of_nonneg hnn]
    ring

/-- Coordinates of a sum of flag exponents are the sum of the coordinate vectors. -/
private theorem sep_sum_coordinates (u v : Space m) :
    exponentCoordinates m (exponentOfCoordinates m u + exponentOfCoordinates m v) = u + v := by
  rw [sep_coordinates_add, exponentCoordinates_ofCoordinates, exponentCoordinates_ofCoordinates]

/-- At a node where `c_W = c₀ c_L`, the decay exponent of rates `(ν - B c₀, B)` has coordinate `ν c_L`. -/
private theorem sep_rate_coord (cL cW : Space m) (c₀ ν B : ℝ) {j : Fin m}
    (hD : cW j = c₀ * cL j) :
    exponentCoordinates m
        (exponentOfCoordinates m ((ν - B * c₀) • cL) +
          exponentOfCoordinates m (B • cW)) j =
      ν * cL j := by
  rw [sep_sum_coordinates]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hD]
  ring

/-- A node coordinate of a primary clock vanishes at every column up to its leading node. -/
private theorem sep_primaryClock_coord_zero {r : ℕ}
    (primary : Fin r → PrimaryCombination D) (t : Fin r) {j : Fin m}
    (hj : j ≤ sepPrimaryLead (primary t)) {e : FlagExponent m}
    (he : e ∈ Function.support
      (formalClock D (ClockExpression.primary (primary := primary) t)).coeff) :
    exponentCoordinates m e j = 0 := by
  let P := primary t
  have hdecomp := sep_primaryClock_eq_sum primary t
  rw [hdecomp] at he
  rcases Function.support_add _ _ he with hsum | hord
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (sep_support_finset_sum_subset (sepClockTerm P) hsum)
    have hs := sep_single_support_spec hi
    have hci : P.coefficient i ≠ 0 := by
      intro hzero
      have hc : ordinaryGermAt b (fun _ : Space n => ((P.coefficient i : ℝ) : ℂ)) = 0 := by
        have hf : (fun _ : Space n => ((P.coefficient i : ℝ) : ℂ)) = fun _ => (0 : ℂ) := by
          funext _
          simp [hzero]
        rw [hf, sep_ordinaryGermAt_zero]
      exact hs.2 (by simp [sepClockTermGerm, hc])
    have hle : sepPrimaryLead P ≤ i := by
      by_contra hnot
      exact hci ((sepPrimaryLead_spec P).2 i (lt_of_not_ge hnot))
    rw [hs.1]
    exact sep_scale_coord_vanish i j (le_trans hj hle)
  · rw [(sep_single_support_spec hord).1]
    exact congrFun sep_coordinates_zero j

/-- A node coordinate of a cancelled detuning vanishes up through its first later node. -/
private theorem sep_detuning_coord_zero {r : ℕ}
    (primary : Fin r → PrimaryCombination D) (iW iL : Fin r) (c₀ : ℝ)
    (hd : sepDetuningCoeff (primary iW) (primary iL) c₀ ≠ 0) {j : Fin m}
    (hj : j ≤ Classical.choose (sep_exists_first_nonzero
      (sepDetuningCoeff (primary iW) (primary iL) c₀) hd))
    {e : FlagExponent m}
    (he : e ∈ Function.support
      (formalClock D (ClockExpression.primary (primary := primary) iW) -
        flagConstant m (fun _ => (c₀ : ℂ)) *
          formalClock D (ClockExpression.primary (primary := primary) iL)).coeff) :
    exponentCoordinates m e j = 0 := by
  let d := sepDetuningCoeff (primary iW) (primary iL) c₀
  let iH := Classical.choose (sep_exists_first_nonzero d hd)
  have hspec := Classical.choose_spec (sep_exists_first_nonzero d hd)
  have hdecomp := sep_formalClock_sub primary iW iL c₀
  rw [hdecomp] at he
  rcases Function.support_add _ _ he with hsum | hord
  · obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (sep_support_finset_sum_subset
      (fun t => flagConstant m (fun _ => (((d t : ℝ) : ℂ))) * formalScale D t) hsum)
    have hs := sep_single_support_spec (by
      rw [sep_scaleTerm_eq_single] at ht
      exact ht)
    have hdt : d t ≠ 0 := by
      intro hzero
      exact hs.2 (by simp [sepScaleGerm, hzero, sep_ordinaryGermAt_zero])
    have hle : iH ≤ t := by
      by_contra hnot
      exact hdt (hspec.2 t (lt_of_not_ge hnot))
    rw [hs.1]
    exact sep_scale_coord_vanish t j (le_trans hj hle)
  · have he0 : e = 0 := Set.mem_singleton_iff.mp
      (sep_flagConstant_combination_support
        (fun s => (((primary iW).ordinary.value s : ℝ) : ℂ))
        (fun s => (((primary iL).ordinary.value s : ℝ) : ℂ)) (c₀ : ℂ) hord)
    rw [he0]
    exact congrFun sep_coordinates_zero j

/-- If every exponent of a series vanishes at one node and its lowest term is a unit germ there,
the inverse vanishes at that node as well. -/
private theorem sep_inverse_coord_zero (q : FlagArray m n b) (g : FlagExponent m)
    (a : ComplexOrdinaryGerm b) (j : Fin m)
    (hlower : ∀ e ∈ Function.support q.coeff, g ≤ e)
    (hlead : q.coeff g = a) (ha : IsUnit a)
    (hg : exponentCoordinates m g j = 0)
    (hcoord : ∀ e ∈ Function.support q.coeff, exponentCoordinates m e j = 0)
    {e : FlagExponent m}
    (he : e ∈ Function.support (Ring.inverse q).coeff) :
    exponentCoordinates m e j = 0 := by
  classical
  by_contra hnz
  let S : Set (FlagExponent m) :=
    {x | (Ring.inverse q).coeff x ≠ 0 ∧ exponentCoordinates m x j ≠ 0}
  have hSne : S.Nonempty := ⟨e, he, hnz⟩
  have hSWF : S.IsWF :=
    ((Ring.inverse q).prefixLeftFinite.isPWO.isWF).mono fun x hx => hx.1
  let emin := hSWF.min hSne
  have hemin := hSWF.min_mem hSne
  have hunit := sep_unit_inverse_lower q g a hlower hlead ha
  have hmul : q * Ring.inverse q = 1 := Ring.mul_inverse_cancel q hunit.1
  have hunique {p : FlagExponent m × FlagExponent m}
      (hp : p ∈ Finset.antidiagonal q.toHahnSeries.isPWO_support
        (Ring.inverse q).toHahnSeries.isPWO_support (g + emin)) :
      p = (g, emin) := by
    have hmem : p.1 ∈ q.toHahnSeries.support ∧
        p.2 ∈ (Ring.inverse q).toHahnSeries.support ∧ p.1 + p.2 = g + emin :=
      Finset.mem_antidiagonal.mp hp
    have hgle : g ≤ p.1 := hlower p.1 hmem.1
    have hle2 : p.2 ≤ emin := by
      have hle : g + p.2 ≤ p.1 + p.2 := add_le_add_left hgle p.2
      rw [hmem.2.2] at hle
      exact le_of_add_le_add_left hle
    have hcoord2 : exponentCoordinates m p.2 j = exponentCoordinates m emin j := by
      have hcoords := congrFun (sep_coordinates_add p.1 p.2) j
      rw [hmem.2.2] at hcoords
      have hleft := congrFun (sep_coordinates_add g emin) j
      rw [hleft] at hcoords
      simp only [Pi.add_apply, hcoord p.1 hmem.1, hg, zero_add] at hcoords
      exact hcoords.symm
    rcases lt_or_eq_of_le hle2 with hlt | heq
    · have hbad : p.2 ∈ S := ⟨hmem.2.1, by
        rw [hcoord2]
        exact hemin.2⟩
      exact ((not_le.mpr hlt) (hSWF.min_le hSne hbad)).elim
    · have h1 : p.1 = g := by
        have h := hmem.2.2
        rw [heq] at h
        exact add_right_cancel h
      ext
      · exact h1
      · exact heq
  have hmem : (g, emin) ∈ Finset.antidiagonal q.toHahnSeries.isPWO_support
      (Ring.inverse q).toHahnSeries.isPWO_support (g + emin) := by
    refine Finset.mem_antidiagonal.mpr ⟨?_, ?_, rfl⟩
    · rw [HahnSeries.mem_support]
      dsimp [CoefficientArray.toHahnSeries]
      rw [hlead]
      exact ha.ne_zero
    · rw [HahnSeries.mem_support]
      dsimp [CoefficientArray.toHahnSeries]
      exact hemin.1
  have hprod : (q * Ring.inverse q).coeff (g + emin) =
      a * (Ring.inverse q).coeff emin := by
    rw [CoefficientArray.coeff_mul, Finset.sum_eq_single_of_mem (g, emin) hmem]
    · simp [hlead]
    · intro b hb hbne
      exact (hbne (hunique hb)).elim
  have hne : a * (Ring.inverse q).coeff emin ≠ 0 := by
    intro hz
    have hback : (Ring.inverse q).coeff emin =
        Ring.inverse a * (a * (Ring.inverse q).coeff emin) := by
      rw [← mul_assoc, Ring.inverse_mul_cancel a ha, one_mul]
    rw [hz, mul_zero] at hback
    exact hemin.1 hback
  have hone : (1 : FlagArray m n b).coeff (g + emin) ≠ 0 := by
    rw [← hmul, hprod]
    exact hne
  rw [CoefficientArray.coeff_one] at hone
  by_cases h0 : g + emin = 0
  · have heq : emin = -g := eq_neg_of_add_eq_zero_right h0
    have hzero : exponentCoordinates m emin j = 0 := by
      rw [heq, congrFun (sep_coordinates_neg g) j, Pi.neg_apply, hg, neg_zero]
    exact hemin.2 hzero
  · simp [h0] at hone

/-- Shifting a series by an exponent that vanishes at a node preserves that vanishing. -/
private theorem sep_correction_coord_zero (g : FlagExponent m) (x : FlagArray m n b)
    (j : Fin m) (hg : exponentCoordinates m g j = 0)
    (hx : ∀ e ∈ Function.support x.coeff, exponentCoordinates m e j = 0)
    {e : FlagExponent m} (he : e ∈ Function.support (sepClockCorrection g x).coeff) :
    exponentCoordinates m e j = 0 := by
  obtain ⟨a, ha, e₂, he₂, hsum⟩ := CoefficientArray.support_mul_subset _ _ he
  have ha' : a = -g := Set.mem_singleton_iff.mp
    (CoefficientArray.support_single_subset _ _ ha)
  change a + e₂ = e at hsum
  rw [← hsum, ha', sep_coordinates_add, sep_coordinates_neg]
  simp only [Pi.add_apply, Pi.neg_apply, hg, hx e₂ he₂, neg_zero, zero_add]

/-- The free separated monomial has vanishing clock and detuning powers and the damped second rate. -/
private theorem sep_none_nets {S : MixedSpec} (c₀ : ℝ) :
    let μ := mixedSeparatedMonomial (S := S) c₀ none
    sepNetL μ = 0 ∧ sepNetW μ = 0 ∧ sepNetH μ = 0 ∧
      μ.rate 0 = 0 ∧ μ.rate 1 = (if S.damped then (1 : ℝ) else 0) ∧ μ.slope = c₀ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [mixedSeparatedMonomial, sepNetL, Matrix.cons_val_zero, Matrix.cons_val_one]
  · simp [mixedSeparatedMonomial, sepNetW, Matrix.cons_val_one, Matrix.head_cons]
  · simp [mixedSeparatedMonomial, sepNetH]
  · simp [mixedSeparatedMonomial, Matrix.cons_val_zero]
  · simp [mixedSeparatedMonomial, Matrix.cons_val_one, Matrix.head_cons]
  · simp [mixedSeparatedMonomial]

/-- Base point of one separated jet term, after the detuning power is split off as a positive ray. -/
private def sepSliceBase (expL expW gL gH ratio : FlagExponent m)
    (l tL tW tH : ℕ) (eMin : ℤ) : FlagExponent m :=
  expL + expW + (l : ℤ) • gL + (-(tL : ℤ)) • gL + (-(tW : ℤ)) • gL +
    (-(tH : ℤ)) • gH + eMin • ratio

/-- The jet exponent, with detuning power `e = eMin + k`, is the slice base plus `k` steps of the ratio. -/
private theorem sep_jet_point_eq (expL expW gL gH : FlagExponent m) (l : ℕ) (e : ℤ)
    (tL tW tH : ℕ) (eMin : ℤ) (k : ℕ) (hk : e = eMin + (k : ℤ))
    (ratio : FlagExponent m) (hr : ratio = gH - gL) :
    expL + expW + ((l : ℤ) - e - (tL : ℤ)) • gL + (-(tW : ℤ)) • gL +
        (e - (tH : ℤ)) • gH =
      sepSliceBase expL expW gL gH ratio l tL tW tH eMin + k • ratio := by
  subst hk
  subst hr
  have hcoeL : (l : ℤ) - (eMin + (k : ℤ)) - (tL : ℤ) =
      (l : ℤ) + (-(eMin + (k : ℤ))) + (-(tL : ℤ)) := by ring
  have hL : ((l : ℤ) - (eMin + (k : ℤ)) - (tL : ℤ)) • gL =
      (l : ℤ) • gL + (-(eMin + (k : ℤ))) • gL + (-(tL : ℤ)) • gL := by
    rw [hcoeL, add_zsmul gL ((l : ℤ) + -(eMin + (k : ℤ))) (-(tL : ℤ)),
      add_zsmul gL (l : ℤ) (-(eMin + (k : ℤ)))]
  have hcoeH : (eMin + (k : ℤ)) - (tH : ℤ) = (eMin + (k : ℤ)) + (-(tH : ℤ)) := by ring
  have hH : ((eMin + (k : ℤ)) - (tH : ℤ)) • gH =
      (eMin + (k : ℤ)) • gH + (-(tH : ℤ)) • gH := by
    rw [hcoeH, add_zsmul gH (eMin + (k : ℤ)) (-(tH : ℤ))]
  have hneg : (-(eMin + (k : ℤ))) • gL = (eMin + (k : ℤ)) • (-gL) := by
    rw [neg_zsmul, ← zsmul_neg]
  have hpair : (eMin + (k : ℤ)) • gH + (eMin + (k : ℤ)) • (-gL) =
      (eMin + (k : ℤ)) • (gH - gL) := by
    rw [sub_eq_add_neg, ← smul_add]
  have hsplit : (eMin + (k : ℤ)) • (gH - gL) =
      eMin • (gH - gL) + (k : ℤ) • (gH - gL) := by
    rw [add_zsmul (gH - gL) eMin (k : ℤ)]
  have hkcast : (k : ℤ) • (gH - gL) = k • (gH - gL) := natCast_zsmul (gH - gL) k
  rw [hL, hH, hneg]
  calc
    expL + expW + ((l : ℤ) • gL + (eMin + (k : ℤ)) • (-gL) + (-(tL : ℤ)) • gL) +
          (-(tW : ℤ)) • gL + ((eMin + (k : ℤ)) • gH + (-(tH : ℤ)) • gH) =
        expL + expW + (l : ℤ) • gL + (-(tL : ℤ)) • gL + (-(tW : ℤ)) • gL +
          (-(tH : ℤ)) • gH + ((eMin + (k : ℤ)) • (-gL) + (eMin + (k : ℤ)) • gH) := by abel
    _ = expL + expW + (l : ℤ) • gL + (-(tL : ℤ)) • gL + (-(tW : ℤ)) • gL +
          (-(tH : ℤ)) • gH + (eMin + (k : ℤ)) • (gH - gL) := by
      rw [add_comm ((eMin + (k : ℤ)) • (-gL)) ((eMin + (k : ℤ)) • gH), hpair]
    _ = sepSliceBase expL expW gL gH (gH - gL) l tL tW tH eMin + k • (gH - gL) := by
      rw [hsplit, hkcast, sepSliceBase]
      abel

/-- A node coordinate of a slice base is the decay coordinate of its charge. -/
private theorem sep_slice_coord (cL cW : Space m) {c₀ ν : ℝ} {B : ℚ} {j : Fin m}
    (hD : cW j = c₀ * cL j) (gL gH ratio : FlagExponent m)
    (hgL : ∀ z : ℤ, exponentCoordinates m (z • gL) j = 0)
    (hgH : ∀ z : ℤ, exponentCoordinates m (z • gH) j = 0)
    (hratio : ∀ z : ℤ, exponentCoordinates m (z • ratio) j = 0)
    (expL expW : FlagExponent m)
    (hexpL : expL = exponentOfCoordinates m (((ν : ℝ) - (B : ℝ) * c₀) • cL))
    (hexpW : expW = exponentOfCoordinates m ((B : ℝ) • cW))
    (l tL tW tH : ℕ) (eMin : ℤ) :
    exponentCoordinates m (sepSliceBase expL expW gL gH ratio l tL tW tH eMin) j =
      ν * cL j := by
  rw [sepSliceBase, hexpL, hexpW]
  rw [sep_coordinates_add, Pi.add_apply]
  rw [sep_coordinates_add, Pi.add_apply]
  rw [sep_coordinates_add, Pi.add_apply]
  rw [sep_coordinates_add, Pi.add_apply]
  rw [sep_coordinates_add, Pi.add_apply]
  rw [sep_rate_coord cL cW c₀ ν (B : ℝ) hD, hgL, hgL, hgL, hgH, hratio]
  simp

/-- The numbered separated monomial is the monomial of its index. -/
private theorem sep_recipe_monomial_of_index {S : MixedSpec} (c₀ : ℝ)
    (i : MixedSeparatedIndex S c₀) :
    (mixedSeparatedComplexRecipe S c₀).monomial (mixedSeparatedNumbering S c₀ i) =
      mixedSeparatedMonomial c₀ i := by
  classical
  have hex : ∃ j, mixedSeparatedNumbering S c₀ j = mixedSeparatedNumbering S c₀ i := ⟨i, rfl⟩
  unfold mixedSeparatedComplexRecipe
  simp only [dif_pos hex]
  have hc : hex.choose = i :=
    (Countable.exists_injective_nat (MixedSeparatedIndex S c₀)).choose_spec hex.choose_spec
  rw [hc]

/-- The numbered separated coefficient is the tree sum, or the state coordinate, of its index. -/
private theorem sep_recipe_coeff_of_index {S : MixedSpec} (c₀ : ℝ)
    (i : MixedSeparatedIndex S c₀) (x : MixedCoefficientPoint S) (oL oW : ℂ) :
    (mixedSeparatedComplexRecipe S c₀).coefficient (mixedSeparatedNumbering S c₀ i) x oL oW =
      match i with
      | none => x.2.2.1
      | some ⟨ν, B, l, e⟩ => mixedTreeSeparatedSum c₀ (ν : ℝ) B l e x := by
  classical
  have hex : ∃ j, mixedSeparatedNumbering S c₀ j = mixedSeparatedNumbering S c₀ i := ⟨i, rfl⟩
  unfold mixedSeparatedComplexRecipe
  simp only [dif_pos hex]
  have hc : hex.choose = i :=
    (Countable.exists_injective_nat (MixedSeparatedIndex S c₀)).choose_spec hex.choose_spec
  cases i with
  | none => simp [hc]
  | some v =>
      obtain ⟨ν, B, l, e⟩ := v
      simp [hc]

/-- Support of one mixed term is contained in the support of its monomial array. -/
private theorem sep_mixedTerm_support_subset {model : PrimitiveCertificate K}
    (ρ : MixedTerminalRecipe a) (A : PrimitiveFlagMap model D) (sign : Bool) (p : ℕ) :
    Function.support (mixedTerm ρ A sign p).coeff ⊆
      Function.support (mixedMonomialArray A (ρ.monomial sign p)).coeff := by
  intro e he
  obtain ⟨e₁, he₁, e₂, he₂, hsum⟩ := CoefficientArray.support_mul_subset
    (flagConstant (b := b) m (mixedTermFunction ρ A sign p))
    (mixedMonomialArray A (ρ.monomial sign p)) (by simpa [mixedTerm] using he)
  have hconst : e₁ = 0 := by
    have hsub : e₁ ∈ ({0} : Set (FlagExponent m)) := by
      unfold flagConstant at he₁
      exact CoefficientArray.support_constantHom_subset _ he₁
    exact Set.mem_singleton_iff.mp hsub
  change e₁ + e₂ = e at hsum
  rw [← hsum, hconst, zero_add]
  exact he₂

/- Proof sketch (larger; split freely; step (2) of `mixedSeparatedRecipe_admissible`, Pending/SeparatedAdmissible.lean).
`c₀ := reg.ratio > 0` with all rates positive at `c₀` (`mixedRegime_ratio_pos`, `mixedRegime_rates_pos`,
`mixedRegime_fast_rates`). The monomials of the restricted complex jet are those of the real jet (same numbering,
`mixedMonomialShift`, eleven derivative pieces per term), so it suffices to count the base terms
`e^{-(ν - B c₀) L - B W} L^{l-e} H^e` with `H = W - c₀ L = A_H Z_{i'} (1 + Θ_H)` (`hprop`: not proportional; `i'` after the common
leading node `i` of `L` and `W`, `hreg`). Its array is supported on
`ν c_L + B c_H - (l - e) F_i - e F_{i'} + μ` with `c_H := c_W - c₀ c_L` and `μ` in the monoid of the `Θ`-exponents of both
clocks (`mixedMonomialArray`, `formalClock`, `formalDetuning`). `F` is strictly upper triangular (`FlagSignature.triangular`),
so all clock-power and monoid exponents vanish at node `i`, where `c_H` vanishes too: the node-`i` entry is `ν c_L(i)`, which fixes
`ν`. For that `ν`: `|B| ≤ K₀ ν` (`exists_mixedSlopeCost_bound`, Pending/ContourPieces.lean) on a lattice (common rate denominator),
the cluster size is at most `2 ν / fastLower + 1` (`mixedMainCost_pair_lower`), hence `l` is bounded and `e ≥ -|J|`; then
`e (F_i - F_{i'}) + μ` is a combination of lexicographically positive exponents (`H/L` is a small monomial of positive exponent)
with multiplicities bounded below, so a fixed remainder has finitely many representations (the first-index induction of
`FlagPresentation.matches_finite`). Model: `fastFormalFamily_summable` (Pending/FastFormalFamily.lean).
Source: `08-mixed.tex:453–517,1138–1225`. -/
/-- Summability of the formal families of the ambient jets of the separated recipe along a comparable substitution
without proportional clocks. -/
theorem mixedSeparated_recipe_summable {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b} (C : MixedCertificate K S)
    (word : List (Fin a)) (reg : MixedRegime) (hreg : reg.order = .eq) (hprop : reg.proportional = false)
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg) :
    ∀ sign, FlagFamilySummable
      (mixedTerm ((MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S reg.ratio)).restrict C) A sign) := by
  intro sign
  classical
  obtain ⟨rL, rW, hrL, hrW, hnodes⟩ := sep_mixed_leads_eq reg hreg A hA
  let c₀ : ℝ := reg.ratio
  have hc₀ : 0 < c₀ := mixedRegime_ratio_pos hreg (A := A) hA
  have hrates := mixedRegime_rates_pos (hreg := hreg) (A := A) hA
  have hfast := mixedRegime_fast_rates (hreg := hreg) (A := A) hA
  obtain ⟨K₀, _, hKbound⟩ := exists_mixedSlopeCost_bound (S := S) hc₀ hrates
  let i₀ : Fin m := sepPrimaryLead (A.primary rL)
  let d : Space m := sepDetuningCoeff (A.primary rW) (A.primary rL) c₀
  have hdet : (A.primary rL).coefficient i₀ = reg.leading 0 ∧
      (A.primary rW).coefficient i₀ = reg.leading 1 ∧
      (A.primary rW).coefficient i₀ = c₀ * (A.primary rL).coefficient i₀ ∧
      (∀ j, j ≤ i₀ → d j = 0) ∧ d ≠ 0 := by
    simpa [i₀, c₀, d] using sep_detuning_lead reg hprop A hA hrL hrW hnodes
  have hd : d ≠ 0 := hdet.2.2.2.2
  have hvanish : ∀ j, j ≤ i₀ → d j = 0 := hdet.2.2.2.1
  have hgt : i₀ < Classical.choose (sep_exists_first_nonzero d hd) :=
    sep_detuning_node_gt (primary := A.primary) (iW := rW) (iL := rL) (c₀ := c₀) (i₀ := i₀) hd hvanish
  let iH : Fin m := Classical.choose (sep_exists_first_nonzero d hd)
  have hiH : i₀ < iH := hgt
  let gL : FlagExponent m := exponentOfCoordinates m (-(F.coefficient i₀))
  let gH : FlagExponent m := exponentOfCoordinates m (-(F.coefficient iH))
  let ratio : FlagExponent m := gH - gL
  have hratioEq : ratio =
      exponentOfCoordinates m (F.coefficient i₀ - F.coefficient iH) := by
    dsimp [ratio, gL, gH]
    rw [← sep_exponentOfCoordinates_sub]
    congr 1
    ext j
    simp
    ring
  have hdiH : d iH ≠ 0 := (Classical.choose_spec (sep_exists_first_nonzero d hd)).1
  have hdH : (A.primary rW).coefficient iH ≠ 0 ∨ (A.primary rL).coefficient iH ≠ 0 := by
    by_contra hboth
    push_neg at hboth
    exact hdiH (by simp [d, sepDetuningCoeff, hboth.1, hboth.2])
  have hratioPos : 0 < ratio := by
    rw [hratioEq]
    exact sep_ratio_exponent_pos A i₀ iH hiH (ne_of_gt (sepPrimaryLead_spec (A.primary rL)).1) hdH
  let cL : Space m := (A.primary rL).coefficient
  let cW : Space m := (A.primary rW).coefficient
  have hDle : ∀ j, j ≤ i₀ → cW j = c₀ * cL j := by
    intro j hj
    have hdt : d j = 0 := hvanish j hj
    have hsub : cW j - c₀ * cL j = 0 := by
      simpa [d, sepDetuningCoeff, cL, cW] using hdt
    linarith
  have hLzero : ∀ j, j < i₀ → cL j = 0 := (sepPrimaryLead_spec (A.primary rL)).2
  have hcLpos : 0 < cL i₀ := (sepPrimaryLead_spec (A.primary rL)).1
  have hscaleL {j : Fin m} (hj : j ≤ i₀) (z : ℤ) :
      exponentCoordinates m (z • gL) j = 0 :=
    sep_scale_zsmul_coord_zero i₀ j hj z
  have hscaleH {j : Fin m} (hj : j ≤ i₀) (z : ℤ) :
      exponentCoordinates m (z • gH) j = 0 :=
    sep_scale_zsmul_coord_zero iH j (hj.trans hiH.le) z
  have hscaleR {j : Fin m} (hj : j ≤ i₀) (z : ℤ) :
      exponentCoordinates m (z • ratio) j = 0 := by
    rw [hratioEq, sep_coordinates_zsmul, Pi.smul_apply,
      sep_gap_coord_zero i₀ iH j hj hiH.le, smul_zero]
  let qL := formalClock D (A.clockExpression 0)
  let qW := formalClock D (A.clockExpression 1)
  let qH := formalDetuning A c₀
  have hfloorL : ∀ e ∈ Function.support qL.coeff, gL ≤ e := by
    intro e he
    dsimp [qL] at he
    rw [hrL] at he
    simpa [gL, i₀] using sep_primaryClock_support_lower A.primary rL e he
  have hfloorW : ∀ e ∈ Function.support qW.coeff, gL ≤ e := by
    intro e he
    dsimp [qW] at he
    rw [hrW] at he
    have hlow := sep_primaryClock_support_lower A.primary rW e he
    rw [← hnodes] at hlow
    simpa [gL, i₀] using hlow
  have hfloorH : ∀ e ∈ Function.support qH.coeff, gH ≤ e := by
    intro e he
    dsimp [qH, formalDetuning] at he
    rw [hrW, hrL] at he
    simpa [gH, iH, d] using sep_detuning_support_lower A.primary rW rL c₀ hd e he
  have hnegL : -gL = exponentOfCoordinates m (F.coefficient i₀) := by
    dsimp [gL]
    rw [sep_exponentOfCoordinates_neg]
    simp
  have hnegH : -gH = exponentOfCoordinates m (F.coefficient iH) := by
    dsimp [gH]
    rw [sep_exponentOfCoordinates_neg]
    simp
  have hfloorLi : ∀ e ∈ Function.support (Ring.inverse qL).coeff, -gL ≤ e := by
    intro e he
    dsimp [qL] at he
    rw [hrL] at he
    simpa [hnegL, i₀] using (sep_primaryClock_inverse_lower A.primary rL).2 e he
  have hfloorWi : ∀ e ∈ Function.support (Ring.inverse qW).coeff, -gL ≤ e := by
    intro e he
    dsimp [qW] at he
    rw [hrW] at he
    have hlow := (sep_primaryClock_inverse_lower A.primary rW).2 e he
    rw [← hnodes] at hlow
    simpa [hnegL, i₀] using hlow
  have hfloorHi : ∀ e ∈ Function.support (Ring.inverse qH).coeff, -gH ≤ e := by
    intro e he
    dsimp [qH, formalDetuning] at he
    rw [hrW, hrL] at he
    have hinv := (sep_detuning_inverse_lower A.primary rW rL c₀ hd).2 e (by
      simpa [iH, d] using he)
    simpa [hnegH, iH] using hinv
  have hLc := sep_clockCorrection_data gL qL hfloorL
  have hWc := sep_clockCorrection_data gL qW hfloorW
  have hLi := sep_clockCorrection_data (-gL) (Ring.inverse qL) hfloorLi
  have hWi := sep_clockCorrection_data (-gL) (Ring.inverse qW) hfloorWi
  have hHc := sep_clockCorrection_data gH qH hfloorH
  have hHi := sep_clockCorrection_data (-gH) (Ring.inverse qH) hfloorHi
  let ELc := sepCorrectionAlphabet gL qL
  let EWc := sepCorrectionAlphabet gL qW
  let ELi := sepCorrectionAlphabet (-gL) (Ring.inverse qL)
  let EWi := sepCorrectionAlphabet (-gL) (Ring.inverse qW)
  let EHc := sepCorrectionAlphabet gH qH
  let EHi := sepCorrectionAlphabet (-gH) (Ring.inverse qH)
  let E := ELc ∪ ELi ∪ EWc ∪ EWi ∪ EHc ∪ EHi
  have hELc : ELc ⊆ E := fun _ he => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl he))))
  have hELi : ELi ⊆ E := fun _ he => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr he))))
  have hEWc : EWc ⊆ E := fun _ he => Or.inl (Or.inl (Or.inl (Or.inr he)))
  have hEWi : EWi ⊆ E := fun _ he => Or.inl (Or.inl (Or.inr he))
  have hEHc : EHc ⊆ E := fun _ he => Or.inl (Or.inr he)
  have hEHi : EHi ⊆ E := fun _ he => Or.inr he
  have hEPF : PrefixLeftFinite E :=
    ((((hLc.1.union hLi.1).union hWc.1).union hWi.1).union hHc.1).union hHi.1
  have hEpos : ∀ e ∈ E, 0 < e := by
    intro e he
    rcases he with (((((hEL | hELi) | hEW) | hEWi) | hEH) | hEHi)
    · exact hLc.2.1 e hEL
    · exact hLi.2.1 e hELi
    · exact hWc.2.1 e hEW
    · exact hWi.2.1 e hEWi
    · exact hHc.2.1 e hEH
    · exact hHi.2.1 e hEHi
  have hClosurePF : PrefixLeftFinite (AddSubmonoid.closure E : Set (FlagExponent m)) :=
    hEPF.addSubmonoid_closure hEpos
  have hLcE : Function.support (sepClockCorrection gL qL).coeff ⊆
      (AddSubmonoid.closure E : Set _) := fun _ he =>
    AddSubmonoid.closure_mono hELc (hLc.2.2 he)
  have hWcE : Function.support (sepClockCorrection gL qW).coeff ⊆
      (AddSubmonoid.closure E : Set _) := fun _ he =>
    AddSubmonoid.closure_mono hEWc (hWc.2.2 he)
  have hLiE : Function.support (sepClockCorrection (-gL) (Ring.inverse qL)).coeff ⊆
      (AddSubmonoid.closure E : Set _) := fun _ he =>
    AddSubmonoid.closure_mono hELi (hLi.2.2 he)
  have hWiE : Function.support (sepClockCorrection (-gL) (Ring.inverse qW)).coeff ⊆
      (AddSubmonoid.closure E : Set _) := fun _ he =>
    AddSubmonoid.closure_mono hEWi (hWi.2.2 he)
  have hHcE : Function.support (sepClockCorrection gH qH).coeff ⊆
      (AddSubmonoid.closure E : Set _) := fun _ he =>
    AddSubmonoid.closure_mono hEHc (hHc.2.2 he)
  have hHiE : Function.support (sepClockCorrection (-gH) (Ring.inverse qH)).coeff ⊆
      (AddSubmonoid.closure E : Set _) := fun _ he =>
    AddSubmonoid.closure_mono hEHi (hHi.2.2 he)
  have hclockCoord {j : Fin m} (hj : j ≤ i₀) {e : FlagExponent m}
      (he : e ∈ Function.support qL.coeff ∨ e ∈ Function.support qW.coeff) :
      exponentCoordinates m e j = 0 := by
    rcases he with he | he
    · rw [show qL = formalClock D (ClockExpression.primary (primary := A.primary) rL) by
        simp [qL, hrL]] at he
      exact sep_primaryClock_coord_zero A.primary rL (by simpa [i₀] using hj) he
    · rw [show qW = formalClock D (ClockExpression.primary (primary := A.primary) rW) by
        simp [qW, hrW]] at he
      exact sep_primaryClock_coord_zero A.primary rW (by
        simpa [i₀, hnodes] using hj) he
  have hclockL {j : Fin m} (hj : j ≤ i₀) {e : FlagExponent m}
      (he : e ∈ Function.support qL.coeff) : exponentCoordinates m e j = 0 := by
    rw [show qL = formalClock D (ClockExpression.primary (primary := A.primary) rL) by
      simp [qL, hrL]] at he
    exact sep_primaryClock_coord_zero A.primary rL (by simpa [i₀] using hj) he
  have hclockW {j : Fin m} (hj : j ≤ i₀) {e : FlagExponent m}
      (he : e ∈ Function.support qW.coeff) : exponentCoordinates m e j = 0 := by
    rw [show qW = formalClock D (ClockExpression.primary (primary := A.primary) rW) by
      simp [qW, hrW]] at he
    exact sep_primaryClock_coord_zero A.primary rW (by simpa [i₀, hnodes] using hj) he
  have hdetCoord {j : Fin m} (hj : j ≤ i₀) {e : FlagExponent m}
      (he : e ∈ Function.support qH.coeff) : exponentCoordinates m e j = 0 := by
    have he' : e ∈ Function.support
        (formalClock D (ClockExpression.primary (primary := A.primary) rW) -
          flagConstant m (fun _ => (c₀ : ℂ)) *
            formalClock D (ClockExpression.primary (primary := A.primary) rL)).coeff := by
      simpa [qH, formalDetuning, hrW, hrL] using he
    exact sep_detuning_coord_zero A.primary rW rL c₀ hd
      (by simpa [iH, d] using hj.trans hiH.le) he'
  have hgL0 {j : Fin m} (hj : j ≤ i₀) : exponentCoordinates m gL j = 0 := by
    simpa [gL] using sep_scale_coord_vanish i₀ j hj
  have hgH0 {j : Fin m} (hj : j ≤ i₀) : exponentCoordinates m gH j = 0 := by
    simpa [gH] using sep_scale_coord_vanish iH j (hj.trans hiH.le)
  have hnegL0 {j : Fin m} (hj : j ≤ i₀) : exponentCoordinates m (-gL) j = 0 := by
    rw [congrFun (sep_coordinates_neg gL) j, Pi.neg_apply, hgL0 hj, neg_zero]
  have hnegH0 {j : Fin m} (hj : j ≤ i₀) : exponentCoordinates m (-gH) j = 0 := by
    rw [congrFun (sep_coordinates_neg gH) j, Pi.neg_apply, hgH0 hj, neg_zero]
  have hratio0 {j : Fin m} (hj : j ≤ i₀) : exponentCoordinates m ratio j = 0 := by
    have h := hscaleR hj (1 : ℤ)
    rwa [one_zsmul] at h
  have hleadL : qL.coeff gL = sepClockTermGerm (A.primary rL) i₀ := by
    simpa [qL, gL, i₀, hrL] using sep_primaryClock_leading_coeff A.primary rL
  have hunitL : IsUnit (sepClockTermGerm (A.primary rL) i₀) :=
    sep_primaryClockTermGerm_isUnit (A.primary rL) i₀ (ne_of_gt hcLpos)
  have hleadW : qW.coeff gL = sepClockTermGerm (A.primary rW) i₀ := by
    have h := sep_primaryClock_leading_coeff A.primary rW
    have hclock : formalClock D (ClockExpression.primary (primary := A.primary) rW) = qW := by
      simp [qW, hrW]
    rw [hclock, ← hnodes] at h
    simpa [gL, i₀] using h
  have hposW : 0 < (A.primary rW).coefficient i₀ := by
    have h := (sepPrimaryLead_spec (A.primary rW)).1
    rw [← hnodes] at h
    simpa [i₀] using h
  have hunitW : IsUnit (sepClockTermGerm (A.primary rW) i₀) :=
    sep_primaryClockTermGerm_isUnit (A.primary rW) i₀ (ne_of_gt hposW)
  have hleadH : qH.coeff gH = sepScaleGerm (D := D) (d iH) iH := by
    simpa [qH, formalDetuning, hrW, hrL, gH, iH, d] using
      sep_detuning_leading_coeff A.primary rW rL c₀ hd
  have hunitH : IsUnit (sepScaleGerm (D := D) (d iH) iH) :=
    sep_scaleGerm_isUnit (d iH) iH hdiH
  have hinvCoordL {j : Fin m} (hj : j ≤ i₀) {e : FlagExponent m}
      (he : e ∈ Function.support (Ring.inverse qL).coeff) :
      exponentCoordinates m e j = 0 :=
    sep_inverse_coord_zero qL gL (sepClockTermGerm (A.primary rL) i₀) j hfloorL hleadL
      hunitL (hgL0 hj) (fun e he => hclockL hj he) he
  have hinvCoordW {j : Fin m} (hj : j ≤ i₀) {e : FlagExponent m}
      (he : e ∈ Function.support (Ring.inverse qW).coeff) :
      exponentCoordinates m e j = 0 :=
    sep_inverse_coord_zero qW gL (sepClockTermGerm (A.primary rW) i₀) j hfloorW hleadW
      hunitW (hgL0 hj) (fun e he => hclockW hj he) he
  have hinvCoordH {j : Fin m} (hj : j ≤ i₀) {e : FlagExponent m}
      (he : e ∈ Function.support (Ring.inverse qH).coeff) :
      exponentCoordinates m e j = 0 :=
    sep_inverse_coord_zero qH gH (sepScaleGerm (D := D) (d iH) iH) j hfloorH hleadH
      hunitH (hgH0 hj) (fun e he => hdetCoord hj he) he
  have hAlphabetCoord {j : Fin m} (hj : j ≤ i₀) {e : FlagExponent m} (he : e ∈ E) :
      exponentCoordinates m e j = 0 := by
    rcases he with (((((hEL | hELi) | hEW) | hEWi) | hEH) | hEHi)
    · exact sep_correction_coord_zero gL qL j (hgL0 hj) (fun a ha => hclockL hj ha) hEL.1
    · exact sep_correction_coord_zero (-gL) (Ring.inverse qL) j (hnegL0 hj)
        (fun a ha => hinvCoordL hj ha) hELi.1
    · exact sep_correction_coord_zero gL qW j (hgL0 hj) (fun a ha => hclockW hj ha) hEW.1
    · exact sep_correction_coord_zero (-gL) (Ring.inverse qW) j (hnegL0 hj)
        (fun a ha => hinvCoordW hj ha) hEWi.1
    · exact sep_correction_coord_zero gH qH j (hgH0 hj) (fun a ha => hdetCoord hj ha) hEH.1
    · exact sep_correction_coord_zero (-gH) (Ring.inverse qH) j (hnegH0 hj)
        (fun a ha => hinvCoordH hj ha) hEHi.1
  have hClosureCoord {j : Fin m} (hj : j ≤ i₀) {e : FlagExponent m}
      (he : e ∈ AddSubmonoid.closure E) : exponentCoordinates m e j = 0 :=
    sep_closure_coord_zero (fun a ha => hAlphabetCoord hj ha) he
  have hRatioCoord {j : Fin m} (hj : j ≤ i₀) {e : FlagExponent m}
      (he : e ∈ AddSubmonoid.closure ({ratio} : Set (FlagExponent m))) :
      exponentCoordinates m e j = 0 :=
    sep_closure_coord_zero (fun a ha => by
      rw [Set.mem_singleton_iff.mp ha]
      exact hratio0 hj) he
  have hRatioPF : PrefixLeftFinite
      (AddSubmonoid.closure ({ratio} : Set (FlagExponent m)) : Set (FlagExponent m)) :=
    (PrefixLeftFinite.of_finite (Set.finite_singleton ratio)).addSubmonoid_closure
      (fun e he => by rw [Set.mem_singleton_iff.mp he]; exact hratioPos)
  let rayCorr : Set (FlagExponent m) :=
    (AddSubmonoid.closure ({ratio} : Set (FlagExponent m)) : Set (FlagExponent m)) +
      (AddSubmonoid.closure E : Set (FlagExponent m))
  have hRayPF : PrefixLeftFinite rayCorr := hRatioPF.add hClosurePF
  let lMax (ν : ℝ) : ℕ := Nat.floor (2 * ν / S.fastLower) + 1
  let eMin (ν : ℝ) : ℤ := -((lMax ν) : ℤ)
  let expL (ν : ℝ) (B : ℚ) : FlagExponent m :=
    exponentOfCoordinates m (((ν : ℝ) - (B : ℝ) * c₀) • cL)
  let expW (B : ℚ) : FlagExponent m :=
    exponentOfCoordinates m ((B : ℝ) • cW)
  let expNone : FlagExponent m :=
    exponentOfCoordinates m ((0 : ℝ) • cL) +
      exponentOfCoordinates m ((if S.damped then (1 : ℝ) else 0) • cW)
  let noneShift (tL tW tH : ℕ) : FlagExponent m :=
    expNone + (-(tL : ℤ)) • gL + (-(tW : ℤ)) • gL + (-(tH : ℤ)) • gH
  let shifts : Set (ℕ × ℕ × ℕ) :=
    {t | t.1 ≤ word.length ∧ t.2.1 ≤ word.length ∧ t.2.2 ≤ word.length}
  have hshifts : shifts.Finite := by
    refine ((Set.finite_le_nat word.length).prod
      ((Set.finite_le_nat word.length).prod (Set.finite_le_nat word.length))).subset ?_
    intro t ht
    exact ⟨ht.1, ⟨ht.2.1, ht.2.2⟩⟩
  let noneEnv : Set (FlagExponent m) :=
    ⋃ t ∈ shifts, ({noneShift t.1 t.2.1 t.2.2} : Set (FlagExponent m)) +
      (AddSubmonoid.closure E : Set (FlagExponent m))
  have hNonePF : PrefixLeftFinite noneEnv := by
    refine PrefixLeftFinite.biUnion hshifts ?_
    intro t _ht
    exact (PrefixLeftFinite.of_finite (Set.finite_singleton _)).add hClosurePF
  let params (ν : ℝ) : Set (ℚ × ℕ × ℕ × ℕ × ℕ) :=
    sepSlopeBall S K₀ ν ×ˢ ({i | i < lMax ν} ×ˢ ({i | i ≤ word.length} ×ˢ
      ({i | i ≤ word.length} ×ˢ {i | i ≤ word.length})))
  have hparams (ν : ℝ) : (params ν).Finite :=
    (sep_slopeBall_finite S K₀ ν).prod ((Set.finite_lt_nat (lMax ν)).prod
      ((Set.finite_le_nat word.length).prod ((Set.finite_le_nat word.length).prod
        (Set.finite_le_nat word.length))))
  let sliceOf (ν : ℝ) (p : ℚ × ℕ × ℕ × ℕ × ℕ) : FlagExponent m :=
    sepSliceBase (expL ν p.1) (expW p.1) gL gH ratio p.2.1 p.2.2.1 p.2.2.2.1
      p.2.2.2.2 (eMin ν)
  let chargeSlice (ν : ℝ) : Set (FlagExponent m) :=
    ⋃ p ∈ params ν, ({sliceOf ν p} : Set (FlagExponent m)) + rayCorr
  have hSlicePF (ν : ℝ) (_hν : ν ∈ mixedTreeChargeSet S c₀) :
      PrefixLeftFinite (chargeSlice ν) := by
    refine PrefixLeftFinite.biUnion (hparams ν) ?_
    intro _p _hp
    exact (PrefixLeftFinite.of_finite (Set.finite_singleton _)).add hRayPF
  have hElemCoord {ν : ℝ} {p : ℚ × ℕ × ℕ × ℕ × ℕ} {x : FlagExponent m}
      (hx : x ∈ ({sliceOf ν p} : Set (FlagExponent m)) + rayCorr) {j : Fin m}
      (hj : j ≤ i₀) : exponentCoordinates m x j = ν * cL j := by
    obtain ⟨s0, hs0, r, hr, hsum⟩ := hx
    have hs0' : s0 = sliceOf ν p := Set.mem_singleton_iff.mp hs0
    obtain ⟨r1, hr1, r2, hr2, hrsum⟩ := hr
    have hslice := sep_slice_coord cL cW (hDle j hj) gL gH ratio
      (fun z => hscaleL hj z) (fun z => hscaleH hj z) (fun z => hscaleR hj z)
      (expL ν p.1) (expW p.1) rfl rfl p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 (eMin ν)
    have hr1c := hRatioCoord hj hr1
    have hr2c := hClosureCoord hj hr2
    change s0 + r = x at hsum
    change r1 + r2 = r at hrsum
    rw [← hsum, ← hrsum, hs0', sep_coordinates_add, sep_coordinates_add]
    simp only [Pi.add_apply, hslice, hr1c, hr2c, sliceOf, add_zero]
  have hHeadFinite (M : ℝ) :
      {x : ℝ | x ≤ M ∧ ∃ t, t ∈ mixedTreeChargeSet S c₀ ∧ t * cL i₀ = x}.Finite := by
    refine ((sep_charge_below_finite hrates hc₀ (M / cL i₀)).image (fun t => t * cL i₀)).subset ?_
    intro x hx
    obtain ⟨hxM, t, ht, htx⟩ := hx
    refine ⟨t, ⟨?_, ht⟩, htx⟩
    rw [le_div_iff₀ hcLpos, htx]
    exact hxM
  have hHeadFiber (x : ℝ) :
      {t : ℝ | t ∈ mixedTreeChargeSet S c₀ ∧ t * cL i₀ = x}.Finite := by
    refine (Set.finite_singleton (x / cL i₀)).subset ?_
    intro t ht
    apply Set.mem_singleton_iff.mpr
    apply mul_right_cancel₀ hcLpos.ne'
    rw [ht.2, div_mul_cancel₀ _ hcLpos.ne']
  let chargeEnv : Set (FlagExponent m) :=
    ⋃ ν ∈ mixedTreeChargeSet S c₀, chargeSlice ν
  have hChargePF : PrefixLeftFinite chargeEnv :=
    sep_prefixLeftFinite_chargeSlices i₀ (mixedTreeChargeSet S c₀) (fun ν => ν * cL i₀)
      chargeSlice hSlicePF
      (fun t _ht x hx => by
        obtain ⟨_p, _hp, hx⟩ := Set.mem_iUnion₂.mp hx
        exact ⟨fun j hj => by
          rw [hElemCoord hx (le_of_lt hj), hLzero j hj, mul_zero], hElemCoord hx le_rfl⟩)
      hHeadFinite hHeadFiber
  have hEnvPF : PrefixLeftFinite (noneEnv ∪ chargeEnv) := hNonePF.union hChargePF
  let ρ := (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).restrict C
  have hρmon (p : ℕ) :
      ρ.monomial sign p =
        (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)).monomial p := by
    simp [ρ, MixedComplexRecipe.restrict]
  have hLcμ : Function.support
      (sepClockCorrection gL (formalClock D (A.clockExpression 0))).coeff ⊆
        (AddSubmonoid.closure E : Set (FlagExponent m)) := by
    simpa [qL] using hLcE
  have hWcμ : Function.support
      (sepClockCorrection gL (formalClock D (A.clockExpression 1))).coeff ⊆
        (AddSubmonoid.closure E : Set (FlagExponent m)) := by
    simpa [qW] using hWcE
  have hLiμ : Function.support
      (sepClockCorrection (-gL) (Ring.inverse (formalClock D (A.clockExpression 0)))).coeff ⊆
        (AddSubmonoid.closure E : Set (FlagExponent m)) := by
    simpa [qL] using hLiE
  have hWiμ : Function.support
      (sepClockCorrection (-gL) (Ring.inverse (formalClock D (A.clockExpression 1)))).coeff ⊆
        (AddSubmonoid.closure E : Set (FlagExponent m)) := by
    simpa [qW] using hWiE
  have hHcμ (μ : MixedMonomial) (hs : μ.slope = c₀) :
      Function.support (sepClockCorrection gH (formalDetuning A μ.slope)).coeff ⊆
        (AddSubmonoid.closure E : Set (FlagExponent m)) := by
    simpa [qH, hs] using hHcE
  have hHiμ (μ : MixedMonomial) (hs : μ.slope = c₀) :
      Function.support
        (sepClockCorrection (-gH) (Ring.inverse (formalDetuning A μ.slope))).coeff ⊆
        (AddSubmonoid.closure E : Set (FlagExponent m)) := by
    simpa [qH, hs] using hHiE
  have hplaced (p : ℕ) (z : FlagExponent m) (hz : (mixedTerm ρ A sign p).coeff z ≠ 0) :
      (z ∈ noneEnv ∧ p / 11 ^ word.length = mixedSeparatedNumbering S c₀ none) ∨
      ∃ (ν : mixedTreeChargeSet S c₀) (B : ℚ) (l tL tW tH k : ℕ) (c : FlagExponent m),
        B ∈ sepSlopeBall S K₀ (ν : ℝ) ∧ l < lMax (ν : ℝ) ∧
          tL ≤ word.length ∧ tW ≤ word.length ∧ tH ≤ word.length ∧
          c ∈ AddSubmonoid.closure E ∧ (ν : ℝ) * cL i₀ = exponentCoordinates m z i₀ ∧
          sliceOf (ν : ℝ) (B, l, tL, tW, tH) + k • ratio + c = z ∧
          p / 11 ^ word.length = mixedSeparatedNumbering S c₀
            (some ⟨ν, B, l, eMin (ν : ℝ) + (k : ℤ)⟩) := by
    let R0 := mixedSeparatedComplexRecipe S c₀
    let jetR := MixedComplexRecipe.jet C word R0
    let q := p / 11 ^ word.length
    let μJ := jetR.monomial p
    let μB := R0.monomial q
    have hcoeff : ∃ xb oL oW, ρ.coefficient sign p xb oL oW ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hz (sep_mixedTerm_of_zero_coeff ρ A sign p hall z)
    obtain ⟨xb, oL, oW, hcoeffNe⟩ := hcoeff
    have hjetNe : jetR.coefficient p (mixedKernelPoint C xb) (oL : ℂ) (oW : ℂ) ≠ 0 := by
      simpa [ρ, jetR, MixedComplexRecipe.restrict] using hcoeffNe
    have hbaseNe : ∃ x oLb oWb, R0.coefficient q x oLb oWb ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hjetNe (sep_jet_coeff_zero C word R0 (by simpa [R0, q] using hall)
        (mixedKernelPoint C xb) (oL : ℂ) (oW : ℂ))
    have hidx : ∃ i, mixedSeparatedNumbering S c₀ i = q := by
      rcases sep_base_coeff_dichotomy c₀ q with hzero | hidx
      · rcases hbaseNe with ⟨x, oLb, oWb, hnz⟩
        exact (hnz (hzero x oLb oWb)).elim
      · exact hidx
    obtain ⟨i, hi⟩ := hidx
    have harrJ : z ∈ Function.support (mixedMonomialArray A μJ).coeff := by
      simpa [μJ, hρmon p] using sep_mixedTerm_support_subset ρ A sign p
        (Function.mem_support.mpr hz)
    have hnets :
        (sepNetL μB - (word.length : ℤ) ≤ sepNetL μJ ∧ sepNetL μJ ≤ sepNetL μB) ∧
          (sepNetW μB - (word.length : ℤ) ≤ sepNetW μJ ∧ sepNetW μJ ≤ sepNetW μB) ∧
          (sepNetH μB - (word.length : ℤ) ≤ sepNetH μJ ∧ sepNetH μJ ≤ sepNetH μB) ∧
          μJ.rate = μB.rate ∧ μJ.slope = μB.slope := by
      simpa [R0, jetR, q, μJ, μB] using sep_jet_net_bounds C word R0 p
    obtain ⟨hLp, hWp, hHp, hrate, hslope⟩ := hnets
    obtain ⟨hLlo, hLhi⟩ := hLp
    obtain ⟨hWlo, hWhi⟩ := hWp
    obtain ⟨hHlo, hHhi⟩ := hHp
    cases i with
    | none =>
        have hmonoB : μB = mixedSeparatedMonomial (S := S) c₀ none := by
          change R0.monomial q = mixedSeparatedMonomial (S := S) c₀ none
          rw [← hi]
          exact sep_recipe_monomial_of_index (S := S) c₀ none
        have hnone : sepNetL (mixedSeparatedMonomial (S := S) c₀ none) = 0 ∧
            sepNetW (mixedSeparatedMonomial (S := S) c₀ none) = 0 ∧
            sepNetH (mixedSeparatedMonomial (S := S) c₀ none) = 0 ∧
            (mixedSeparatedMonomial (S := S) c₀ none).rate 0 = 0 ∧
            (mixedSeparatedMonomial (S := S) c₀ none).rate 1 =
              (if S.damped then (1 : ℝ) else 0) ∧
            (mixedSeparatedMonomial (S := S) c₀ none).slope = c₀ := by
          simpa using sep_none_nets (S := S) c₀
        obtain ⟨hnL, hnW, hnH, hr0, hr1, hs0⟩ := hnone
        have hbaseL : sepNetL μB = 0 := by rw [hmonoB, hnL]
        have hbaseW : sepNetW μB = 0 := by rw [hmonoB, hnW]
        have hbaseH : sepNetH μB = 0 := by rw [hmonoB, hnH]
        have hJs : μJ.slope = c₀ := by rw [hslope, hmonoB, hs0]
        have hJr0 : μJ.rate 0 = 0 := by
          have hr := congrFun hrate 0
          rw [hmonoB] at hr
          rw [hr, hr0]
        have hJr1 : μJ.rate 1 = (if S.damped then (1 : ℝ) else 0) := by
          have hr := congrFun hrate 1
          rw [hmonoB] at hr
          rw [hr, hr1]
        obtain ⟨tL, htL, hjetL⟩ := sep_int_drop (base := (0 : ℤ)) (jet := sepNetL μJ)
          (n := word.length) (by simpa [hbaseL] using hLlo) (by simpa [hbaseL] using hLhi)
        obtain ⟨tW, htW, hjetW⟩ := sep_int_drop (base := (0 : ℤ)) (jet := sepNetW μJ)
          (n := word.length) (by simpa [hbaseW] using hWlo) (by simpa [hbaseW] using hWhi)
        obtain ⟨tH, htH, hjetH⟩ := sep_int_drop (base := (0 : ℤ)) (jet := sepNetH μJ)
          (n := word.length) (by simpa [hbaseH] using hHlo) (by simpa [hbaseH] using hHhi)
        have hjetL' : sepNetL μJ = -(tL : ℤ) := by rw [hjetL, zero_sub]
        have hjetW' : sepNetW μJ = -(tW : ℤ) := by rw [hjetW, zero_sub]
        have hjetH' : sepNetH μJ = -(tH : ℤ) := by rw [hjetH, zero_sub]
        have hmem := sep_mixedArray_support A hrL hrW μJ gL gH hLcμ hWcμ hLiμ hWiμ
          (hHcμ μJ hJs) (hHiμ μJ hJs) harrJ
        obtain ⟨b0, hb0, corr, hcorr, hsum⟩ := hmem
        have hb0eq := Set.mem_singleton_iff.mp hb0
        have hE0 : exponentOfCoordinates m (μJ.rate 0 • (A.primary rL).coefficient) =
            exponentOfCoordinates m ((0 : ℝ) • cL) := by
          rw [hJr0]
        have hE1 : exponentOfCoordinates m (μJ.rate 1 • (A.primary rW).coefficient) =
            exponentOfCoordinates m ((if S.damped then (1 : ℝ) else 0) • cW) := by
          rw [hJr1]
        have hb0shift : b0 = noneShift tL tW tH := by
          rw [hb0eq, hE0, hE1, hjetL', hjetW', hjetH']
        change b0 + corr = z at hsum
        refine Or.inl ⟨?_, ?_⟩
        · refine Set.mem_iUnion₂.mpr ⟨(tL, tW, tH), ⟨htL, htW, htH⟩, ?_⟩
          refine ⟨noneShift tL tW tH, Set.mem_singleton _, corr, hcorr, ?_⟩
          rw [← hb0shift]
          exact hsum
        · exact hi.symm
    | some v =>
        obtain ⟨ν, B, l, ePow⟩ := v
        have hmonoB : μB = mixedSeparatedMonomial c₀ (some ⟨ν, B, l, ePow⟩) := by
          simpa [μB, hi] using sep_recipe_monomial_of_index c₀ (some ⟨ν, B, l, ePow⟩)
        have hsep : sepNetL (mixedSeparatedMonomial c₀ (some ⟨ν, B, l, ePow⟩)) = (l : ℤ) - ePow ∧
            sepNetW (mixedSeparatedMonomial c₀ (some ⟨ν, B, l, ePow⟩)) = 0 ∧
            sepNetH (mixedSeparatedMonomial c₀ (some ⟨ν, B, l, ePow⟩)) = ePow ∧
            (mixedSeparatedMonomial c₀ (some ⟨ν, B, l, ePow⟩)).rate 0 =
              (ν : ℝ) - (B : ℝ) * c₀ ∧
            (mixedSeparatedMonomial c₀ (some ⟨ν, B, l, ePow⟩)).rate 1 = (B : ℝ) ∧
            (mixedSeparatedMonomial c₀ (some ⟨ν, B, l, ePow⟩)).slope = c₀ := by
          simpa using sep_separated_nets c₀ ν B l ePow
        obtain ⟨hsL, hsW, hsH, hsr0, hsr1, hss⟩ := hsep
        have hcoe (x : MixedCoefficientPoint S) (oLb oWb : ℂ) :
            R0.coefficient q x oLb oWb = mixedTreeSeparatedSum c₀ (ν : ℝ) B l ePow x := by
          simpa [hi, R0, q] using sep_recipe_coeff_of_index c₀ (some ⟨ν, B, l, ePow⟩) x oLb oWb
        have hneSum : ∃ x : MixedCoefficientPoint S,
            mixedTreeSeparatedSum c₀ (ν : ℝ) B l ePow x ≠ 0 := by
          rcases hbaseNe with ⟨x, oLb, oWb, hnz⟩
          exact ⟨x, by simpa [hcoe x oLb oWb] using hnz⟩
        obtain ⟨T, hνT, hl, hePow, hj⟩ := sep_live_index_bounds c₀ ν B l ePow hneSum
        obtain ⟨j, hjmem, hjB⟩ := hj
        have hcost : mixedMainCost T.cost c₀ j = (ν : ℝ) := by
          simpa [mixedCollisionCluster] using hjmem
        have hBall : B ∈ sepSlopeBall S K₀ (ν : ℝ) := by
          obtain ⟨zs, hzs⟩ := sep_costSlope_integral T j
          refine ⟨zs, ?_, ?_⟩
          · rw [← hjB]
            exact_mod_cast hzs
          · rw [← hjB, ← hcost]
            exact hKbound T j
        have hcard : (mixedCollisionCluster T.cost c₀ (ν : ℝ)).card ≤ lMax (ν : ℝ) := by
          simpa [lMax] using sep_cluster_card_le (c₀ := c₀) (ν := (ν : ℝ)) (lam := S.fastLower)
            S.fastLower_positive T
            (fun g g' => mixedMainCost_pair_lower hrates hfast hc₀.le T g g')
        have hlMax : l < lMax (ν : ℝ) := lt_of_lt_of_le hl hcard
        have heMin : eMin (ν : ℝ) ≤ ePow := by
          have hcardz : ((mixedCollisionCluster T.cost c₀ (ν : ℝ)).card : ℤ) ≤
              (lMax (ν : ℝ) : ℤ) := Int.ofNat_le.mpr hcard
          linarith
        let k : ℕ := (ePow - eMin (ν : ℝ)).toNat
        have hnn : 0 ≤ ePow - eMin (ν : ℝ) := sub_nonneg.mpr heMin
        have hk : ePow = eMin (ν : ℝ) + (k : ℤ) := by
          dsimp [k]
          rw [Int.toNat_of_nonneg hnn]
          abel
        have hbaseL : sepNetL μB = (l : ℤ) - ePow := by rw [hmonoB, hsL]
        have hbaseW : sepNetW μB = 0 := by rw [hmonoB, hsW]
        have hbaseH : sepNetH μB = ePow := by rw [hmonoB, hsH]
        have hJs : μJ.slope = c₀ := by rw [hslope, hmonoB, hss]
        have hJr0 : μJ.rate 0 = (ν : ℝ) - (B : ℝ) * c₀ := by
          have hr := congrFun hrate 0
          rw [hmonoB] at hr
          rw [hr, hsr0]
        have hJr1 : μJ.rate 1 = (B : ℝ) := by
          have hr := congrFun hrate 1
          rw [hmonoB] at hr
          rw [hr, hsr1]
        obtain ⟨tL, htL, hjetL⟩ := sep_int_drop (base := (l : ℤ) - ePow) (jet := sepNetL μJ)
          (n := word.length) (by simpa [hbaseL] using hLlo) (by simpa [hbaseL] using hLhi)
        obtain ⟨tW, htW, hjetW⟩ := sep_int_drop (base := (0 : ℤ)) (jet := sepNetW μJ)
          (n := word.length) (by simpa [hbaseW] using hWlo) (by simpa [hbaseW] using hWhi)
        obtain ⟨tH, htH, hjetH⟩ := sep_int_drop (base := ePow) (jet := sepNetH μJ)
          (n := word.length) (by simpa [hbaseH] using hHlo) (by simpa [hbaseH] using hHhi)
        have hjetL' : sepNetL μJ = (l : ℤ) - ePow - (tL : ℤ) := hjetL
        have hjetW' : sepNetW μJ = -(tW : ℤ) := by rw [hjetW, zero_sub]
        have hjetH' : sepNetH μJ = ePow - (tH : ℤ) := hjetH
        have hmemS := sep_mixedArray_support A hrL hrW μJ gL gH hLcμ hWcμ hLiμ hWiμ
          (hHcμ μJ hJs) (hHiμ μJ hJs) harrJ
        obtain ⟨b0, hb0, corr, hcorr, hsum⟩ := hmemS
        have hb0eq := Set.mem_singleton_iff.mp hb0
        have hE0 : exponentOfCoordinates m (μJ.rate 0 • (A.primary rL).coefficient) =
            expL (ν : ℝ) B := by
          rw [hJr0]
        have hE1 : exponentOfCoordinates m (μJ.rate 1 • (A.primary rW).coefficient) =
            expW B := by
          rw [hJr1]
        have hpoint := sep_jet_point_eq (expL (ν : ℝ) B) (expW B) gL gH l ePow tL tW tH
          (eMin (ν : ℝ)) k hk ratio rfl
        have hb0slice : b0 = sliceOf (ν : ℝ) (B, l, tL, tW, tH) + k • ratio := by
          rw [hb0eq, hE0, hE1, hjetL', hjetW', hjetH', hpoint]
        change b0 + corr = z at hsum
        have hzmem : z ∈ ({sliceOf (ν : ℝ) (B, l, tL, tW, tH)} : Set (FlagExponent m)) + rayCorr := by
          refine ⟨sliceOf (ν : ℝ) (B, l, tL, tW, tH), Set.mem_singleton _, k • ratio + corr, ?_, ?_⟩
          · exact ⟨k • ratio, (AddSubmonoid.mem_closure_singleton).2 ⟨k, rfl⟩, corr, hcorr, rfl⟩
          · change sliceOf (ν : ℝ) (B, l, tL, tW, tH) + (k • ratio + corr) = z
            rw [← add_assoc, ← hb0slice]
            exact hsum
        have hcoord : (ν : ℝ) * cL i₀ = exponentCoordinates m z i₀ :=
          (hElemCoord hzmem (j := i₀) le_rfl).symm
        refine Or.inr ⟨ν, B, l, tL, tW, tH, k, corr, hBall, hlMax, htL, htW, htH, hcorr,
          hcoord, ?_, ?_⟩
        · rw [← hb0slice]
          exact hsum
        · have hnum : mixedSeparatedNumbering S c₀
              (some ⟨ν, B, l, eMin (ν : ℝ) + (k : ℤ)⟩) = q := by
            rw [← hk]
            exact hi
          exact hnum.symm
  have hSupport : (⋃ p, Function.support (mixedTerm ρ A sign p).coeff) ⊆ noneEnv ∪ chargeEnv := by
    intro z hz
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hz
    rcases hplaced p z hp with ⟨hnone, _hq⟩ | ⟨ν, B, l, tL, tW, tH, k, c, hB, hl, htL, htW, htH,
        hc, _hcoord, heq, _hq⟩
    · exact Or.inl hnone
    · refine Or.inr (Set.mem_iUnion₂.mpr ⟨(ν : ℝ), ν.property, ?_⟩)
      refine Set.mem_iUnion₂.mpr ⟨(B, l, tL, tW, tH), ⟨hB, hl, htL, htW, htH⟩, ?_⟩
      refine ⟨sliceOf (ν : ℝ) (B, l, tL, tW, tH), Set.mem_singleton _, k • ratio + c, ?_, ?_⟩
      · exact ⟨k • ratio, (AddSubmonoid.mem_closure_singleton).2 ⟨k, rfl⟩, c, hc, rfl⟩
      · change sliceOf (ν : ℝ) (B, l, tL, tW, tH) + (k • ratio + c) = z
        rw [← add_assoc]
        exact heq
  have hIndexFiber : ∀ z : FlagExponent m,
      {p : ℕ | (mixedTerm ρ A sign p).coeff z ≠ 0}.Finite := by
    intro z
    let x0 : ℝ := exponentCoordinates m z i₀
    let νSet : Set (mixedTreeChargeSet S c₀) := {ν | (ν : ℝ) * cL i₀ = x0}
    have hνFin : νSet.Finite := by
      classical
      let ν0 : ℝ := x0 / cL i₀
      by_cases hmem : ν0 ∈ mixedTreeChargeSet S c₀
      · refine (Set.finite_singleton (⟨ν0, hmem⟩ : mixedTreeChargeSet S c₀)).subset ?_
        intro ν hν
        apply Subtype.ext
        apply mul_right_cancel₀ hcLpos.ne'
        calc
          (ν : ℝ) * cL i₀ = x0 := hν
          _ = ν0 * cL i₀ := by
            dsimp [ν0]
            exact (div_mul_cancel₀ x0 hcLpos.ne').symm
      · refine Set.finite_empty.subset ?_
        intro ν hν
        have hνeq : (ν : ℝ) = ν0 := by
          apply mul_right_cancel₀ hcLpos.ne'
          dsimp [ν0]
          rw [hν, div_mul_cancel₀ _ hcLpos.ne']
        have hmem' : ν0 ∈ mixedTreeChargeSet S c₀ := by
          rw [← hνeq]
          exact ν.property
        exact hmem hmem'
    have hT (ν : ℝ) (prm : ℚ × ℕ × ℕ × ℕ × ℕ) :
        {k : ℕ | ∃ c ∈ (AddSubmonoid.closure E : Set (FlagExponent m)),
          sliceOf ν prm + k • ratio + c = z}.Finite := by
      let slice0 := sliceOf ν prm
      have hpair := sep_finite_pairSum_fiber (I := ℕ)
        (J := {c : FlagExponent m // c ∈ AddSubmonoid.closure E})
        hRatioPF.isPWO hClosurePF.isPWO (fun k => k • ratio) (fun c => c.1)
        (fun k => (AddSubmonoid.mem_closure_singleton).2 ⟨k, rfl⟩) (fun c => c.2)
        (fun x => sep_ratioRay_fiber_finite ratio hratioPos x)
        (fun x => by
          classical
          by_cases hx : x ∈ (AddSubmonoid.closure E : Set (FlagExponent m))
          · exact (Set.finite_singleton (⟨x, hx⟩ : {c // c ∈ AddSubmonoid.closure E})).subset
              (fun c hc => Subtype.ext hc)
          · exact Set.finite_empty.subset (fun c hc => hx (hc ▸ c.2)))
        (z - slice0)
      refine (hpair.image Prod.fst).subset ?_
      intro k hk
      obtain ⟨c, hc, hsum⟩ := hk
      refine ⟨(k, ⟨c, hc⟩), ?_, rfl⟩
      exact eq_sub_of_add_eq <| by
        rw [add_comm]
        simpa [slice0, add_assoc] using hsum
    let pack : Set (mixedTreeChargeSet S c₀ × (ℚ × ℕ × ℕ × ℕ × ℕ) × ℕ) :=
      {u | u.1 ∈ νSet ∧ u.2.1 ∈ params (u.1 : ℝ) ∧
        ∃ c ∈ (AddSubmonoid.closure E : Set (FlagExponent m)),
          sliceOf (u.1 : ℝ) u.2.1 + u.2.2 • ratio + c = z}
    have hpack : pack.Finite := by
      have hU : (⋃ ν ∈ νSet, ⋃ prm ∈ params (ν : ℝ),
          (fun k => ((ν, prm, k) : mixedTreeChargeSet S c₀ × (ℚ × ℕ × ℕ × ℕ × ℕ) × ℕ)) ''
            {k | ∃ c ∈ (AddSubmonoid.closure E : Set (FlagExponent m)),
              sliceOf (ν : ℝ) prm + k • ratio + c = z}).Finite :=
        hνFin.biUnion (fun ν _hν => (hparams (ν : ℝ)).biUnion (fun prm _hp =>
          (hT (ν : ℝ) prm).image _))
      refine hU.subset ?_
      intro u hu
      exact Set.mem_iUnion₂.mpr ⟨u.1, hu.1, Set.mem_iUnion₂.mpr ⟨u.2.1, hu.2.1,
        ⟨u.2.2, hu.2.2, rfl⟩⟩⟩
    let Q : Set ℕ := {mixedSeparatedNumbering S c₀ none} ∪
      (fun u : mixedTreeChargeSet S c₀ × (ℚ × ℕ × ℕ × ℕ × ℕ) × ℕ =>
        mixedSeparatedNumbering S c₀ (some ⟨u.1, u.2.1.1, u.2.1.2.1,
          eMin (u.1 : ℝ) + (u.2.2 : ℤ)⟩)) '' pack
    have hQ : Q.Finite := (Set.finite_singleton _).union (hpack.image _)
    have hquot : {p : ℕ | p / 11 ^ word.length ∈ Q}.Finite := by
      have heq : {p : ℕ | p / 11 ^ word.length ∈ Q} =
          ⋃ q ∈ Q, {p : ℕ | p / 11 ^ word.length = q} := by
        ext p
        simp
      rw [heq]
      exact hQ.biUnion fun q _hq => sep_base_fiber_finite word.length q
    refine hquot.subset ?_
    intro p hp
    rcases hplaced p z hp with ⟨_hnone, hq⟩ | ⟨ν, B, l, tL, tW, tH, k, c, hB, hl, htL, htW, htH,
        hc, hcoord, heq, hq⟩
    · change p / 11 ^ word.length ∈ Q
      rw [hq]
      exact Or.inl rfl
    · change p / 11 ^ word.length ∈ Q
      rw [hq]
      refine Or.inr ⟨(ν, (B, l, tL, tW, tH), k), ⟨?_, ?_, ?_⟩, rfl⟩
      · change (ν : ℝ) * cL i₀ = x0
        exact hcoord
      · exact ⟨hB, hl, htL, htW, htH⟩
      · exact ⟨c, hc, heq⟩
  exact ⟨hEnvPF.mono hSupport, hIndexFiber⟩

end Hilbert16.MixedLayers
