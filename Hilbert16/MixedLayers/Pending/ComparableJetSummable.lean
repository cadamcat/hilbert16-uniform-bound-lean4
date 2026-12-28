import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.HomogeneousCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ClusterEstimate
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.ContourPieces
import Hilbert16.MixedLayers.Pending.FastRecipeJetSummable
import Hilbert16.MixedLayers.Pending.MixedChartPieces
import Hilbert16.MixedLayers.Pending.RegimeFacts
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.SeparatedEstimate
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.OneRateLayers.Pending.FlagBackgroundGerm
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.OneRateLayers.Pending.PrimaryFormalUnit
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.Support
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorGerm
/-!
# Summability of the comparable recipe jets
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology Pointwise

section CmpAux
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


private theorem sep_gap_coord_zero (i₀ iH j : Fin m) (hj : j ≤ i₀) (hle : i₀ ≤ iH) :
    exponentCoordinates m (exponentOfCoordinates m (F.coefficient i₀ - F.coefficient iH)) j = 0 := by
  rw [exponentCoordinates_ofCoordinates]
  simp [F.triangular i₀ j hj, F.triangular iH j (le_trans hj hle)]

private theorem sep_scale_zsmul_coord_zero (i j : Fin m) (hji : j ≤ i) (z : ℤ) :
    exponentCoordinates m (z • exponentOfCoordinates m (-(F.coefficient i))) j = 0 := by
  rw [sep_coordinates_zsmul, Pi.smul_apply, sep_scale_coord_vanish i j hji, smul_zero]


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


end CmpAux

/-- A monomial is clean when it has no slope, no second-clock power and no detuning power. -/
private def cmpClean (μ : MixedMonomial) : Prop :=
  μ.slope = 0 ∧ μ.clockPower 1 = 0 ∧ μ.inversePower 1 = 0 ∧ μ.detuningPower = 0 ∧
    μ.inverseDetuningPower = 0

/-- A complex recipe term has a coefficient that is not identically zero. -/
private def cmpNonzero {S : MixedSpec} (R : MixedComplexRecipe S) (p : ℕ) : Prop :=
  ∃ x oL oW, R.coefficient p x oL oW ≠ 0

private lemma cmp_derivative_coeff_zero {S : MixedSpec} (v : (ℂ × ℂ) × MixedCoefficientPoint S)
    (vL vW : ℝ) (R : MixedComplexRecipe S) (p : ℕ) (hR : ¬ cmpNonzero R (p / 11))
    (x : MixedCoefficientPoint S) (oL oW : ℂ) :
    (MixedComplexRecipe.derivative v vL vW R).coefficient p x oL oW = 0 := by
  have hz : ∀ y oL' oW', R.coefficient (p / 11) y oL' oW' = 0 := by
    intro y oL' oW'
    by_contra h
    exact hR ⟨y, oL', oW', h⟩
  unfold MixedComplexRecipe.derivative
  by_cases h : p % 11 = 0
  · have h1 : (fun y => R.coefficient (p / 11) y oL oW) = fun _ => 0 := funext fun y => hz y oL oW
    have h2 : (fun s => R.coefficient (p / 11) x s oW) = fun _ => 0 := funext fun s => hz x s oW
    have h3 : (fun s => R.coefficient (p / 11) x oL s) = fun _ => 0 := funext fun s => hz x oL s
    simp [h, h1, h2, h3]
  · simp [h, hz x oL oW]

/-- The monomial factor of a derivative piece with a vanishing clean monomial is zero. -/
private lemma cmp_factor_zero {μ : MixedMonomial} (hμ : cmpClean μ) (vL vW : ℝ) (k : ℕ)
    (hk : k = 4 ∨ k = 5 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10) :
    mixedMonomialFactor μ vL vW k = 0 := by
  obtain ⟨hs, hc1, hi1, hd, hid⟩ := hμ
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [mixedMonomialFactor, hs, hc1, hi1, hd, hid]

private lemma cmp_derivative_clean {S : MixedSpec} (v : (ℂ × ℂ) × MixedCoefficientPoint S)
    (vL vW : ℝ) (R : MixedComplexRecipe S) (hR : ∀ p, cmpNonzero R p → cmpClean (R.monomial p))
    (p : ℕ) (hp : cmpNonzero (MixedComplexRecipe.derivative v vL vW R) p) :
    cmpClean ((MixedComplexRecipe.derivative v vL vW R).monomial p) := by
  obtain ⟨x, oL, oW, hne⟩ := hp
  have hbase : cmpNonzero R (p / 11) := by
    by_contra hnot
    exact hne (cmp_derivative_coeff_zero v vL vW R p hnot x oL oW)
  have hclean := hR (p / 11) hbase
  have hmon : (MixedComplexRecipe.derivative v vL vW R).monomial p =
      mixedMonomialShift (R.monomial (p / 11)) (p % 11) := rfl
  rw [hmon]
  have hcoef : ∀ k, p % 11 = k → k ≠ 0 →
      (MixedComplexRecipe.derivative v vL vW R).coefficient p x oL oW =
        mixedMonomialFactor (R.monomial (p / 11)) vL vW k * R.coefficient (p / 11) x oL oW := by
    intro k hk hk0
    unfold MixedComplexRecipe.derivative
    simp [hk, hk0]
  have hdig : p % 11 = 0 ∨ p % 11 = 1 ∨ p % 11 = 2 ∨ p % 11 = 3 ∨ p % 11 = 4 ∨ p % 11 = 5 ∨
      p % 11 = 6 ∨ p % 11 = 7 ∨ p % 11 = 8 ∨ p % 11 = 9 ∨ p % 11 = 10 := by omega
  obtain ⟨hs, hc1, hi1, hd, hid⟩ := hclean
  rcases hdig with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
  · rw [h0]
    simp [mixedMonomialShift, cmpClean, hs, hc1, hi1, hd, hid]
  · rw [h1]
    simp [mixedMonomialShift, cmpClean, hs, hc1, hi1, hd, hid]
  · rw [h2]
    simp [mixedMonomialShift, cmpClean, hs, hc1, hi1, hd, hid, Function.update_apply]
  · rw [h3]
    simp [mixedMonomialShift, cmpClean, hs, hc1, hi1, hd, hid, Function.update_apply]
  · exfalso
    apply hne
    rw [hcoef 4 h4 (by norm_num), cmp_factor_zero ⟨hs, hc1, hi1, hd, hid⟩ vL vW 4 (by simp), zero_mul]
  · exfalso
    apply hne
    rw [hcoef 5 h5 (by norm_num), cmp_factor_zero ⟨hs, hc1, hi1, hd, hid⟩ vL vW 5 (by simp), zero_mul]
  · rw [h6]
    simp [mixedMonomialShift, cmpClean, hs, hc1, hi1, hd, hid]
  · exfalso
    apply hne
    rw [hcoef 7 h7 (by norm_num), cmp_factor_zero ⟨hs, hc1, hi1, hd, hid⟩ vL vW 7 (by simp), zero_mul]
  · exfalso
    apply hne
    rw [hcoef 8 h8 (by norm_num), cmp_factor_zero ⟨hs, hc1, hi1, hd, hid⟩ vL vW 8 (by simp), zero_mul]
  · exfalso
    apply hne
    rw [hcoef 9 h9 (by norm_num), cmp_factor_zero ⟨hs, hc1, hi1, hd, hid⟩ vL vW 9 (by simp), zero_mul]
  · exfalso
    apply hne
    rw [hcoef 10 h10 (by norm_num), cmp_factor_zero ⟨hs, hc1, hi1, hd, hid⟩ vL vW 10 (by simp), zero_mul]

/-- Every monomial of the comparable recipe is clean. -/
private lemma cmp_index_clean {S : MixedSpec} (c₀ : ℝ) (i : MixedComparableIndex S c₀) :
    cmpClean (mixedComparableMonomial c₀ i) := by
  cases i with
  | none => simp [cmpClean, mixedComparableMonomial]
  | some t =>
    obtain ⟨ν, a, q⟩ := t
    simp [cmpClean, mixedComparableMonomial]

private lemma cmp_comparable_clean {S : MixedSpec} [Countable (OrderedMixedTree S)] (c₀ : ℝ) (p : ℕ) :
    cmpClean ((mixedComparableComplexRecipe S c₀).monomial p) := by
  unfold mixedComparableComplexRecipe
  dsimp only
  split
  · exact cmp_index_clean c₀ _
  · exact cmp_index_clean c₀ _

/-- Clean monomials are preserved along every ambient derivative word. -/
private lemma cmp_jet_clean {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
    (word : List (Fin a)) :
    ∀ R : MixedComplexRecipe S, (∀ p, cmpNonzero R p → cmpClean (R.monomial p)) →
      ∀ p, cmpNonzero (MixedComplexRecipe.jet C word R) p →
        cmpClean ((MixedComplexRecipe.jet C word R).monomial p) := by
  induction word with
  | nil => intro R hR p hp; exact hR p hp
  | cons j rest ih =>
    intro R hR p hp
    exact cmp_derivative_clean (mixedDirection (C.layout (Pi.single j 1)))
      (C.layout (Pi.single j 1)).1 (C.layout (Pi.single j 1)).2.1
      (MixedComplexRecipe.jet C rest R) (ih R hR) p hp

private lemma cmp_derivative_base_nonzero {S : MixedSpec} (v : (ℂ × ℂ) × MixedCoefficientPoint S)
    (vL vW : ℝ) (R : MixedComplexRecipe S) (p : ℕ)
    (hp : cmpNonzero (MixedComplexRecipe.derivative v vL vW R) p) : cmpNonzero R (p / 11) := by
  obtain ⟨x, oL, oW, hne⟩ := hp
  by_contra hnot
  exact hne (cmp_derivative_coeff_zero v vL vW R p hnot x oL oW)

/-- One derivative piece keeps the rate and moves the clock powers by at most one. -/
private lemma cmp_shift_bounds (μ : MixedMonomial) (k : ℕ) :
    (mixedMonomialShift μ k).rate = μ.rate ∧
      (mixedMonomialShift μ k).clockPower 0 ≤ μ.clockPower 0 ∧
      μ.clockPower 0 ≤ (mixedMonomialShift μ k).clockPower 0 + 1 ∧
      μ.inversePower 0 ≤ (mixedMonomialShift μ k).inversePower 0 ∧
      (mixedMonomialShift μ k).inversePower 0 ≤ μ.inversePower 0 + 1 := by
  unfold mixedMonomialShift
  split <;> simp [Function.update_apply] <;> omega

/-- Along a nonzero jet term the monomial is the base monomial at `p / 11 ^ word.length`,
with the rate unchanged and the two `L`-powers moved by at most `word.length`. -/
private lemma cmp_jet_shape {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
    (word : List (Fin a)) :
    ∀ (R : MixedComplexRecipe S) (p : ℕ), cmpNonzero (MixedComplexRecipe.jet C word R) p →
      cmpNonzero R (p / 11 ^ word.length) ∧
      ((MixedComplexRecipe.jet C word R).monomial p).rate =
        (R.monomial (p / 11 ^ word.length)).rate ∧
      ((MixedComplexRecipe.jet C word R).monomial p).clockPower 0 ≤
        (R.monomial (p / 11 ^ word.length)).clockPower 0 ∧
      (R.monomial (p / 11 ^ word.length)).clockPower 0 ≤
        ((MixedComplexRecipe.jet C word R).monomial p).clockPower 0 + word.length ∧
      (R.monomial (p / 11 ^ word.length)).inversePower 0 ≤
        ((MixedComplexRecipe.jet C word R).monomial p).inversePower 0 ∧
      ((MixedComplexRecipe.jet C word R).monomial p).inversePower 0 ≤
        (R.monomial (p / 11 ^ word.length)).inversePower 0 + word.length := by
  induction word with
  | nil =>
    intro R p hp
    simp only [List.length_nil, pow_zero, Nat.div_one, add_zero]
    exact ⟨hp, rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  | cons j rest ih =>
    intro R p hp
    have hp' : cmpNonzero (MixedComplexRecipe.derivative
        (mixedDirection (C.layout (Pi.single j 1))) (C.layout (Pi.single j 1)).1
        (C.layout (Pi.single j 1)).2.1 (MixedComplexRecipe.jet C rest R)) p := hp
    have hR' := cmp_derivative_base_nonzero _ _ _ _ p hp'
    obtain ⟨hnz, hrate, hc1, hc2, hi1, hi2⟩ := ih R (p / 11) hR'
    have hdiv : p / 11 ^ (rest.length + 1) = p / 11 / 11 ^ rest.length := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    have hmon : (MixedComplexRecipe.jet C (j :: rest) R).monomial p =
        mixedMonomialShift ((MixedComplexRecipe.jet C rest R).monomial (p / 11)) (p % 11) := rfl
    obtain ⟨hsr, hs1, hs2, hs3, hs4⟩ :=
      cmp_shift_bounds ((MixedComplexRecipe.jet C rest R).monomial (p / 11)) (p % 11)
    rw [List.length_cons, hdiv, hmon]
    refine ⟨hnz, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsr, hrate]
    · omega
    · omega
    · omega
    · omega

/-- The clock powers and the rate of a nonzero cluster term of the base recipe are bounded by
the cluster estimate. -/
private lemma cmp_cluster_bound {S : MixedSpec} {c₀ : ℝ}
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (hc₀ : 0 ≤ c₀) {a q : ℕ} {ν : ℝ} (x : MixedCoefficientPoint S) (H : ℂ)
    (hne : mixedTreeClusterSum c₀ ν a q x H ≠ 0) :
    0 ≤ ν ∧ a ≤ ⌊2 * ν / S.fastLower⌋₊ := by
  have hex : ∃ T : OrderedMixedTree S, ν ∈ mixedMainCharges T.cost c₀ ∧
      (mixedCollisionCluster T.cost c₀ ν).card = a + 1 := by
    by_contra hno
    apply hne
    unfold mixedTreeClusterSum
    refine (tsum_congr (fun T => ?_)).trans tsum_zero
    rw [if_neg (fun h => hno ⟨T, h⟩)]
  obtain ⟨T, hT1, hT2⟩ := hex
  have hν : 0 ≤ ν := mixedMainCharge_nonneg hrates hc₀ T hT1
  have hcard := mixedCollisionCluster_card_le (c₀ := c₀) (ν := ν) (lam := S.fastLower)
    S.fastLower_positive T (fun j j' => mixedMainCost_pair_lower hrates hfast hc₀ T j j')
  exact ⟨hν, by omega⟩

/-- The cluster monomial with charge `ν` and clock powers `a`, `q`. -/
private def cmpMono (ν : ℝ) (a q : ℕ) : MixedMonomial :=
  ⟨![ν, 0], ![a, 0], ![q, 0], 0, 0, 0⟩

/-- A clean monomial without a second-clock rate has the same formal array as the cluster
monomial with its fields. -/
private lemma cmp_array_eq_cmpMono {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {C : MixedCertificate K S} (A : PrimitiveFlagMap (.mixed S C) D) (μ : MixedMonomial)
    (hμ : cmpClean μ) (hr1 : μ.rate 1 = 0) :
    mixedMonomialArray A μ = mixedMonomialArray A (cmpMono (μ.rate 0) (μ.clockPower 0) (μ.inversePower 0)) := by
  obtain ⟨hs, hc1, hi1, hd, hid⟩ := hμ
  unfold mixedMonomialArray
  simp [cmpMono, hs, hc1, hi1, hd, hid, hr1]

/-- The constant array of the zero function is zero. -/
private lemma cmp_flagConstant_zero {m n : ℕ} {b : Space n} :
    flagConstant m (fun _ : Space n => (0 : ℂ)) = (0 : FlagArray m n b) := by
  unfold flagConstant
  have h0 : ordinaryGermAt b (fun _ : Space n => (0 : ℂ)) = 0 := by
    dsimp [ordinaryGermAt]
    rw [dif_pos analyticAt_const]
    rfl
  rw [h0, map_zero]

/-- Terms of the restricted comparable jet are supported on the nonzero terms of the jet
and inside the support of their monomial arrays. -/
private lemma cmp_term_coeff_support {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    [Countable (OrderedMixedTree S)] (c₀ : ℝ) {C : MixedCertificate K S}
    (word : List (Fin a)) (A : PrimitiveFlagMap (.mixed S C) D) (sign : Bool) (p : ℕ)
    (e : Hilbert16.Retest.FlagExponent m)
    (he : (mixedTerm ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).restrict C)
      A sign p).coeff e ≠ 0) :
    cmpNonzero (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) p ∧
      (mixedMonomialArray A ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial
        p)).coeff e ≠ 0 := by
  have hnz : cmpNonzero (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) p := by
    by_contra hz
    apply he
    have hf : mixedTermFunction ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).restrict C)
        A sign p = fun _ => 0 := by
      funext t
      unfold mixedTermFunction
      change (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).coefficient p _ _ _ = 0
      by_contra h
      exact hz ⟨_, _, _, h⟩
    unfold mixedTerm
    rw [hf, cmp_flagConstant_zero, zero_mul]
    rfl
  refine ⟨hnz, ?_⟩
  obtain ⟨e₁, he₁, e₂, he₂, hsum⟩ := Hilbert16.Retest.CoefficientArray.support_mul_subset
    (flagConstant m (mixedTermFunction
      ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).restrict C) A sign p))
    (mixedMonomialArray A (((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).restrict C).monomial
      sign p)) (by simpa [mixedTerm] using he)
  have hconst : e₁ = 0 := by
    unfold flagConstant at he₁
    exact Set.mem_singleton_iff.mp (Hilbert16.Retest.CoefficientArray.support_constantHom_subset _ he₁)
  change e₁ + e₂ = e at hsum
  have hsame : e₂ = e := by rw [← hsum, hconst, zero_add]
  rw [hsame] at he₂
  exact he₂


/-- A correction alphabet inherits a coordinate vanishing from its shifted array. -/
private lemma cmp_alphabet_coord_zero {m n : ℕ} {b : Space n} (g : FlagExponent m)
    (x : FlagArray m n b) (j : Fin m) (hg : exponentCoordinates m g j = 0)
    (hx : ∀ e ∈ Function.support x.coeff, exponentCoordinates m e j = 0)
    (e : FlagExponent m) (he : e ∈ sepCorrectionAlphabet g x) :
    exponentCoordinates m e j = 0 := by
  obtain ⟨a', ha', e₂, he₂, hsum⟩ :=
    CoefficientArray.support_mul_subset (CoefficientArray.monomial (-g)) x he.1
  have ha : a' = -g := Set.mem_singleton_iff.mp (CoefficientArray.support_single_subset _ _ ha')
  have hneg : exponentCoordinates m (-g) j = 0 := by
    rw [sep_coordinates_neg, Pi.neg_apply, hg, neg_zero]
  rw [← hsum, ha, sep_coordinates_add, Pi.add_apply, hneg, hx e₂ he₂, zero_add]


/-- The leading exponent of a primary flag scale is lexicographically positive. -/
private lemma cmp_F_pos {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} (P : PrimaryCombination D) :
    0 < exponentOfCoordinates m (F.coefficient (sepPrimaryLead P)) := by
  obtain ⟨hpos, _⟩ := sepPrimaryLead_spec P
  have hfree : sepPrimaryLead P ∉ Set.range F.freeNode := P.primary_logs _ (ne_of_gt hpos)
  obtain ⟨l, _, hl0, hlz⟩ := F.leading _ hfree
  exact sep_exponentOfCoordinates_pos_of_first_positive _ l hl0 hlz

/-- Closure elements of a set whose elements vanish up to a node vanish up to that node. -/
private lemma cmp_closure_coord_zero {m : ℕ} {E : Set (FlagExponent m)} {i₀ : Fin m}
    (hE : ∀ e ∈ E, ∀ j : Fin m, j ≤ i₀ → exponentCoordinates m e j = 0)
    {w : FlagExponent m} (hw : w ∈ AddSubmonoid.closure E) :
    ∀ j : Fin m, j ≤ i₀ → exponentCoordinates m w j = 0 := by
  induction hw using AddSubmonoid.closure_induction with
  | mem x hx => exact fun j hj => hE x hx j hj
  | zero => intro j _; simp [sep_coordinates_zero]
  | add x y _ _ hx hy =>
      intro j hj
      rw [sep_coordinates_add, Pi.add_apply, hx j hj, hy j hj, add_zero]

/-- Finitely many multiples of a positive vector `F` fit below a fixed closure-translate: the number
of copies of `F` in a representation of a fixed exponent is bounded. -/
private lemma cmp_neg_bound {m : ℕ} (E : Set (FlagExponent m)) (hEPF : PrefixLeftFinite E)
    (hEpos : ∀ e ∈ E, 0 < e) {F : FlagExponent m} (hF : 0 < F) (x : FlagExponent m) :
    ∃ M : ℕ, ∀ (N : ℕ) (w : FlagExponent m), w ∈ AddSubmonoid.closure E → N • F + w = x → N ≤ M := by
  classical
  let B : Set (FlagExponent m) := E ∪ {F}
  have hB : B.IsPWO := hEPF.isPWO.union (Set.finite_singleton F).isPWO
  have hBpos : ∀ b ∈ B, 0 < b := by
    intro b hb
    rcases hb with hb | hb
    · exact hEpos b hb
    · rw [Set.mem_singleton_iff.mp hb]; exact hF
  have hW := Hilbert16.Retest.finite_coefficientWords hB hBpos x
  obtain ⟨M, hM⟩ := (hW.image List.length).bddAbove
  refine ⟨M, fun N w hw hsum => ?_⟩
  obtain ⟨l, hl, hlsum⟩ := AddSubmonoid.exists_list_of_mem_closure hw
  have hmem : List.replicate N F ++ l ∈ Hilbert16.Retest.coefficientWords B x := by
    refine ⟨?_, ?_⟩
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · rw [List.eq_of_mem_replicate hc]
        exact Set.mem_union_right _ (Set.mem_singleton F)
      · exact Set.mem_union_left _ (hl c hc)
    · rw [List.sum_append, List.sum_replicate, hlsum, hsum]
  have hle := hM ⟨_, hmem, rfl⟩
  simp only [List.length_append, List.length_replicate] at hle
  omega

/-- The array of a clean primary-clock monomial with trivial second-clock powers: its support lies
in the decay exponents plus the power-pair exponent plus the closure of the correction alphabet. -/
private lemma cmp_array_support {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {C : MixedCertificate K S} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} (A : PrimitiveFlagMap (.mixed S C) D)
    {rL rW : Fin A.primaryCount} (hrL : A.clockExpression 0 = ClockExpression.primary rL)
    (hrW : A.clockExpression 1 = ClockExpression.primary rW) {E : Set (FlagExponent m)}
    (hpow : ∀ p q : ℕ, Function.support (formalClock D (ClockExpression.primary (primary := A.primary) rL) ^ p *
          Ring.inverse (formalClock D (ClockExpression.primary (primary := A.primary) rL)) ^ q).coeff ⊆
        ({((p : ℤ) - (q : ℤ)) • exponentOfCoordinates m (-(F.coefficient (sepPrimaryLead (A.primary rL))))} :
            Set (FlagExponent m)) + (AddSubmonoid.closure E : Set (FlagExponent m)))
    (μ : MixedMonomial) (h1 : μ.clockPower 1 = 0) (h2 : μ.inversePower 1 = 0)
    (h3 : μ.detuningPower = 0) (h4 : μ.inverseDetuningPower = 0) :
    ∀ e ∈ Function.support (mixedMonomialArray A μ).coeff,
      ∃ w ∈ AddSubmonoid.closure E,
        e = exponentOfCoordinates m (μ.rate 0 • (A.primary rL).coefficient) +
          exponentOfCoordinates m (μ.rate 1 • (A.primary rW).coefficient) +
          ((μ.clockPower 0 : ℤ) - (μ.inversePower 0 : ℤ)) •
            exponentOfCoordinates m (-(F.coefficient (sepPrimaryLead (A.primary rL)))) + w := by
  intro e he
  have harr : mixedMonomialArray A μ =
      (formalDecayRate D (ClockExpression.primary (primary := A.primary) rL) (μ.rate 0) *
        formalDecayRate D (ClockExpression.primary (primary := A.primary) rW) (μ.rate 1)) *
      (formalClock D (ClockExpression.primary (primary := A.primary) rL) ^ μ.clockPower 0 *
        Ring.inverse (formalClock D (ClockExpression.primary (primary := A.primary) rL)) ^
          μ.inversePower 0) := by
    unfold mixedMonomialArray
    rw [hrL, hrW, h1, h2, h3, h4]
    simp only [pow_zero, mul_one, one_mul, mul_assoc]
  rw [harr] at he
  obtain ⟨e₁, he₁, e₂, he₂, hsum⟩ := CoefficientArray.support_mul_subset _ _ he
  obtain ⟨d₁, hd₁, d₂, hd₂, hsum₂⟩ := CoefficientArray.support_mul_subset _ _ he₁
  have hd₁' := Set.mem_singleton_iff.mp (sep_formalDecayRate_support (D := D) (m := m) rL (μ.rate 0) hd₁)
  have hd₂' := Set.mem_singleton_iff.mp (sep_formalDecayRate_support (D := D) (m := m) rW (μ.rate 1) hd₂)
  obtain ⟨s, hs, w, hw, hsw⟩ := Set.mem_add.mp (hpow (μ.clockPower 0) (μ.inversePower 0) he₂)
  have hs' := Set.mem_singleton_iff.mp hs
  refine ⟨w, hw, ?_⟩
  have he₁eq : e₁ = exponentOfCoordinates m (μ.rate 0 • (A.primary rL).coefficient) +
      exponentOfCoordinates m (μ.rate 1 • (A.primary rW).coefficient) := by
    rw [← hsum₂, hd₁', hd₂']
  rw [← hsum, ← hsw, he₁eq, hs']
  abel


/-- The primary clock `L` and its inverse: the powers `L^p L^{-q}` have support in the decay-free
shift `(p - q) • g₀` plus the closure of a positive alphabet vanishing up to the leading node. -/
private lemma cmp_clock_power_support {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {C : MixedCertificate K S} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} (A : PrimitiveFlagMap (.mixed S C) D) (rL : Fin A.primaryCount) :
    ∃ E : Set (FlagExponent m), PrefixLeftFinite E ∧ (∀ e ∈ E, 0 < e) ∧
      (∀ e ∈ E, ∀ j : Fin m, j ≤ sepPrimaryLead (A.primary rL) → exponentCoordinates m e j = 0) ∧
      ∀ p q : ℕ, Function.support (formalClock D (ClockExpression.primary (primary := A.primary) rL) ^ p *
          Ring.inverse (formalClock D (ClockExpression.primary (primary := A.primary) rL)) ^ q).coeff ⊆
        ({((p : ℤ) - (q : ℤ)) • exponentOfCoordinates m (-(F.coefficient (sepPrimaryLead (A.primary rL))))} :
            Set (FlagExponent m)) + (AddSubmonoid.closure E : Set (FlagExponent m)) := by
  classical
  have hfloor : ∀ e ∈ Function.support (formalClock D (ClockExpression.primary (primary := A.primary) rL)).coeff,
      exponentOfCoordinates m (-(F.coefficient (sepPrimaryLead (A.primary rL)))) ≤ e :=
    fun e he => sep_primaryClock_support_lower A.primary rL e he
  have hfloorI : ∀ e ∈ Function.support (Ring.inverse
      (formalClock D (ClockExpression.primary (primary := A.primary) rL))).coeff,
      -exponentOfCoordinates m (-(F.coefficient (sepPrimaryLead (A.primary rL)))) ≤ e := by
    intro e he
    have hneg : -exponentOfCoordinates m (-(F.coefficient (sepPrimaryLead (A.primary rL)))) =
        exponentOfCoordinates m (F.coefficient (sepPrimaryLead (A.primary rL))) := by
      rw [← sep_exponentOfCoordinates_neg, neg_neg]
    rw [hneg]
    exact (sep_primaryClock_inverse_lower A.primary rL).2 e he
  obtain ⟨hPFL, hposL, hsuppL⟩ := sep_clockCorrection_data _ _ hfloor
  obtain ⟨hPFI, hposI, hsuppI⟩ := sep_clockCorrection_data _ _ hfloorI
  have hleadL := sep_primaryClock_leading_coeff A.primary rL
  have hunitL : IsUnit (sepClockTermGerm (A.primary rL) (sepPrimaryLead (A.primary rL))) :=
    sep_primaryClockTermGerm_isUnit (A.primary rL) _ (ne_of_gt (sepPrimaryLead_spec (A.primary rL)).1)
  have hcoordQ : ∀ e ∈ Function.support (formalClock D
      (ClockExpression.primary (primary := A.primary) rL)).coeff,
      ∀ j : Fin m, j ≤ sepPrimaryLead (A.primary rL) → exponentCoordinates m e j = 0 :=
    fun e he j hj => sep_primaryClock_coord_zero A.primary rL hj he
  have hcoordI : ∀ e ∈ Function.support (Ring.inverse
      (formalClock D (ClockExpression.primary (primary := A.primary) rL))).coeff,
      ∀ j : Fin m, j ≤ sepPrimaryLead (A.primary rL) → exponentCoordinates m e j = 0 := by
    intro e he j hj
    exact sep_inverse_coord_zero _ _ _ j hfloor hleadL hunitL (sep_scale_coord_vanish _ j hj)
      (fun e' he' => hcoordQ e' he' j hj) he
  refine ⟨sepCorrectionAlphabet (exponentOfCoordinates m (-(F.coefficient (sepPrimaryLead (A.primary rL)))))
      (formalClock D (ClockExpression.primary (primary := A.primary) rL)) ∪
      sepCorrectionAlphabet (-exponentOfCoordinates m (-(F.coefficient (sepPrimaryLead (A.primary rL)))))
        (Ring.inverse (formalClock D (ClockExpression.primary (primary := A.primary) rL))),
    hPFL.union hPFI, ?_, ?_, ?_⟩
  · rintro e (he | he)
    · exact hposL e he
    · exact hposI e he
  · rintro e (he | he) j hj
    · exact cmp_alphabet_coord_zero _ _ j (sep_scale_coord_vanish _ j hj)
        (fun e' he' => hcoordQ e' he' j hj) e he
    · exact cmp_alphabet_coord_zero _ _ j (by
        rw [sep_coordinates_neg, Pi.neg_apply, sep_scale_coord_vanish _ j hj, neg_zero])
        (fun e' he' => hcoordI e' he' j hj) e he
  · intro p q
    have hxL : Function.support (sepClockCorrection (exponentOfCoordinates m
        (-(F.coefficient (sepPrimaryLead (A.primary rL))))) (formalClock D
        (ClockExpression.primary (primary := A.primary) rL))).coeff ⊆
        (AddSubmonoid.closure (sepCorrectionAlphabet (exponentOfCoordinates m
          (-(F.coefficient (sepPrimaryLead (A.primary rL))))) (formalClock D
          (ClockExpression.primary (primary := A.primary) rL)) ∪
          sepCorrectionAlphabet (-exponentOfCoordinates m
            (-(F.coefficient (sepPrimaryLead (A.primary rL))))) (Ring.inverse (formalClock D
            (ClockExpression.primary (primary := A.primary) rL)))) : Set (FlagExponent m)) :=
      fun e he => AddSubmonoid.closure_mono Set.subset_union_left (hsuppL he)
    have hxI : Function.support (sepClockCorrection (-exponentOfCoordinates m
        (-(F.coefficient (sepPrimaryLead (A.primary rL))))) (Ring.inverse (formalClock D
        (ClockExpression.primary (primary := A.primary) rL)))).coeff ⊆
        (AddSubmonoid.closure (sepCorrectionAlphabet (exponentOfCoordinates m
          (-(F.coefficient (sepPrimaryLead (A.primary rL))))) (formalClock D
          (ClockExpression.primary (primary := A.primary) rL)) ∪
          sepCorrectionAlphabet (-exponentOfCoordinates m
            (-(F.coefficient (sepPrimaryLead (A.primary rL))))) (Ring.inverse (formalClock D
            (ClockExpression.primary (primary := A.primary) rL)))) : Set (FlagExponent m)) :=
      fun e he => AddSubmonoid.closure_mono Set.subset_union_right (hsuppI he)
    have hpair := sep_power_pair_support _ _ _ hxL hxI p q
    rw [Set.union_self] at hpair
    exact hpair


/-- A nonzero term of the comparable recipe comes from one numbered index; the index carries
the monomial and, for a cluster index, the cluster bound on its clock power. -/
private lemma cmp_base_cases {S : MixedSpec} [Countable (OrderedMixedTree S)] {c₀ : ℝ}
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (hc₀ : 0 < c₀) (b : ℕ)
    (hb : ∃ x oL oW, (mixedComparableComplexRecipe S c₀).coefficient b x oL oW ≠ 0) :
    ∃ i : MixedComparableIndex S c₀, mixedComparableNumbering S c₀ i = b ∧
      (mixedComparableComplexRecipe S c₀).monomial b = mixedComparableMonomial c₀ i ∧
      ∀ (ν : mixedTreeChargeSet S c₀) (a' q : ℕ), i = some ⟨ν, a', q⟩ →
        a' ≤ ⌊2 * (ν : ℝ) / S.fastLower⌋₊ := by
  classical
  obtain ⟨x0, oL0, oW0, hne⟩ := hb
  have h : ∃ i, mixedComparableNumbering S c₀ i = b := by
    by_contra hno
    apply hne
    unfold mixedComparableComplexRecipe
    dsimp only
    rw [dif_neg hno]
  refine ⟨h.choose, h.choose_spec, ?_, ?_⟩
  · unfold mixedComparableComplexRecipe
    dsimp only
    rw [dif_pos h]
  · intro ν a' q hi
    have hne' := hne
    unfold mixedComparableComplexRecipe at hne'
    dsimp only at hne'
    rw [dif_pos h, hi] at hne'
    dsimp only at hne'
    exact (cmp_cluster_bound hrates hfast hc₀.le _ _ hne').2

/-- The jet term at `p` is either the none term at its base, or a cluster term whose charge is a
tree charge, whose base clock power bounds the jet clock power and whose base inverse power
is below the jet inverse power. -/
private lemma cmp_jet_classify {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {C : MixedCertificate K S} [Countable (OrderedMixedTree S)] {c₀ : ℝ}
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (hc₀ : 0 < c₀) (word : List (Fin a)) (p : ℕ)
    (hp : cmpNonzero (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) p) :
    p / 11 ^ word.length = mixedComparableNumbering S c₀ none ∨
      ∃ (ν : mixedTreeChargeSet S c₀) (a' q : ℕ),
        mixedComparableNumbering S c₀ (some ⟨ν, a', q⟩) = p / 11 ^ word.length ∧
        ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 0 =
          (ν : ℝ) ∧
        ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 1 = 0 ∧
        ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).clockPower 0 ≤
          a' ∧
        a' ≤ ⌊2 * (ν : ℝ) / S.fastLower⌋₊ ∧
        q ≤ ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).inversePower
          0 := by
  obtain ⟨hnz, hrate, hc1, _hc2, hi1, _hi2⟩ :=
    cmp_jet_shape C word (mixedComparableComplexRecipe S c₀) p hp
  obtain ⟨i, hi, hmono, hbound⟩ :=
    cmp_base_cases hrates hfast hc₀ (p / 11 ^ word.length) hnz
  rcases i with _ | ⟨ν, a', q⟩
  · left
    exact hi.symm
  · right
    rw [hmono] at hc1 hi1
    refine ⟨ν, a', q, hi, ?_, ?_, ?_, hbound ν a' q rfl, ?_⟩
    · rw [hrate, hmono]
      simp [mixedComparableMonomial]
    · rw [hrate, hmono]
      simp [mixedComparableMonomial]
    · simpa [mixedComparableMonomial] using hc1
    · simpa [mixedComparableMonomial] using hi1


/-- Every support point of a clean cluster monomial array is a decay exponent plus the closure
element carried by the power pair, with the clock-power difference as its integer multiple. -/
private lemma cmp_array_form {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {C : MixedCertificate K S} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} (A : PrimitiveFlagMap (.mixed S C) D)
    {rL rW : Fin A.primaryCount} (hrL : A.clockExpression 0 = ClockExpression.primary rL)
    (hrW : A.clockExpression 1 = ClockExpression.primary rW) {E : Set (FlagExponent m)}
    (hpow : ∀ p q : ℕ, Function.support (formalClock D (ClockExpression.primary (primary := A.primary) rL) ^ p *
          Ring.inverse (formalClock D (ClockExpression.primary (primary := A.primary) rL)) ^ q).coeff ⊆
        ({((p : ℤ) - (q : ℤ)) • exponentOfCoordinates m (-(F.coefficient (sepPrimaryLead (A.primary rL))))} :
            Set (FlagExponent m)) + (AddSubmonoid.closure E : Set (FlagExponent m)))
    (μ : MixedMonomial) (h1 : μ.clockPower 1 = 0) (h2 : μ.inversePower 1 = 0)
    (h3 : μ.detuningPower = 0) (h4 : μ.inverseDetuningPower = 0) (a' : ℕ)
    (hcp : μ.clockPower 0 ≤ a') :
    ∀ x ∈ Function.support (mixedMonomialArray A μ).coeff,
      ∃ d : ℤ, d = (μ.clockPower 0 : ℤ) - (μ.inversePower 0 : ℤ) ∧ d ≤ (a' : ℤ) ∧
      ∃ w ∈ AddSubmonoid.closure E,
        x = exponentOfCoordinates m (μ.rate 0 • (A.primary rL).coefficient) +
          exponentOfCoordinates m (μ.rate 1 • (A.primary rW).coefficient) +
          d • exponentOfCoordinates m (-(F.coefficient (sepPrimaryLead (A.primary rL)))) + w := by
  intro x hx
  obtain ⟨w, hw, hxw⟩ := cmp_array_support A hrL hrW hpow μ h1 h2 h3 h4 x hx
  refine ⟨(μ.clockPower 0 : ℤ) - (μ.inversePower 0 : ℤ), rfl, ?_, w, hw, hxw⟩
  have : (μ.clockPower 0 : ℤ) ≤ (a' : ℤ) := by exact_mod_cast hcp
  have : (0 : ℤ) ≤ (μ.inversePower 0 : ℤ) := by positivity
  omega

/-- For a fixed exponent, the comparable jet terms that contribute to it lie over finitely many
base indices: the charge is the leading coordinate, the clock powers are bounded by the cluster
bound, and the inverse-power difference is bounded by a word count in the flag scales. -/
private lemma cmp_core_fiber {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    [Countable (OrderedMixedTree S)] {C : MixedCertificate K S}
    (A : PrimitiveFlagMap (.mixed S C) D) (c₀ : ℝ)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (hc₀ : 0 < c₀) (word : List (Fin a)) (e : Hilbert16.Retest.FlagExponent m) :
    {p : ℕ | cmpNonzero (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) p ∧
      (mixedMonomialArray A ((MixedComplexRecipe.jet C word
        (mixedComparableComplexRecipe S c₀)).monomial p)).coeff e ≠ 0}.Finite := by
  classical
  obtain ⟨rL, hrL⟩ := sep_clockExpression_primary A 0 A.large_clock_regime.1
  obtain ⟨rW, hrW⟩ := sep_clockExpression_primary A 1 A.large_clock_regime.2.1
  obtain ⟨E, hEPF, hEpos, hEzero, hpow⟩ := cmp_clock_power_support A rL
  have hFpos := cmp_F_pos (A.primary rL)
  have hcLpos := (sepPrimaryLead_spec (A.primary rL)).1
  obtain ⟨νe, hνe⟩ : ∃ x : ℝ, x = exponentCoordinates m e (sepPrimaryLead (A.primary rL)) /
      (A.primary rL).coefficient (sepPrimaryLead (A.primary rL)) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ := cmp_neg_bound E hEPF hEpos hFpos
    (e - exponentOfCoordinates m (νe • (A.primary rL).coefficient))
  let T : Set (MixedComparableIndex S c₀) :=
    {i | i = none} ∪ {i | ∃ (ν : mixedTreeChargeSet S c₀) (a' q : ℕ), i = some ⟨ν, a', q⟩ ∧
      (ν : ℝ) = νe ∧ a' ≤ ⌊2 * νe / S.fastLower⌋₊ ∧ q ≤ ⌊2 * νe / S.fastLower⌋₊ + M}
  have hTfin : T.Finite := by
    have hsub1 : T ⊆ {none} ∪ ⋃ a' ∈ Set.Iic ⌊2 * νe / S.fastLower⌋₊,
        ⋃ q ∈ Set.Iic (⌊2 * νe / S.fastLower⌋₊ + M),
          {i | ∃ ν : mixedTreeChargeSet S c₀, (ν : ℝ) = νe ∧ i = some ⟨ν, a', q⟩} := by
      rintro i (hi | ⟨ν, a', q, rfl, hν, ha, hq⟩)
      · exact Or.inl hi
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨a', Set.mem_Iic.mpr ha,
          Set.mem_iUnion₂.mpr ⟨q, Set.mem_Iic.mpr hq, ν, hν, rfl⟩⟩)
    refine Set.Finite.subset ?_ hsub1
    refine (Set.finite_singleton none).union ?_
    refine (Set.finite_Iic _).biUnion fun a' _ => ?_
    refine (Set.finite_Iic _).biUnion fun q _ => ?_
    apply Set.Subsingleton.finite
    rintro i ⟨ν, hν, rfl⟩ j ⟨ν', hν', rfl⟩
    have hνν : ν = ν' := Subtype.ext (hν.trans hν'.symm)
    rw [hνν]
  have hsub : {p : ℕ | cmpNonzero (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) p ∧
      (mixedMonomialArray A ((MixedComplexRecipe.jet C word
        (mixedComparableComplexRecipe S c₀)).monomial p)).coeff e ≠ 0} ⊆
      ⋃ i ∈ T, {p : ℕ | p / 11 ^ word.length = mixedComparableNumbering S c₀ i} := by
    rintro p ⟨hnz, hcoeff⟩
    rcases cmp_jet_classify hrates hfast hc₀ word p hnz with hnone | ⟨ν, a', q, hi, hr0, hr1, hc1, ha', hq⟩
    · exact Set.mem_iUnion₂.mpr ⟨none, Or.inl rfl, hnone⟩
    · have hclean := cmp_jet_clean C word (mixedComparableComplexRecipe S c₀)
        (fun p' _ => cmp_comparable_clean c₀ p') p hnz
      obtain ⟨_, h1, h2, h3, h4⟩ := hclean
      obtain ⟨d, hdef, hd, w, hw, hwe⟩ := cmp_array_form A hrL hrW hpow _ h1 h2 h3 h4 a' hc1 e
        (Function.mem_support.mpr hcoeff)
      rw [hr0, hr1, zero_smul, exponentOfCoordinates_zero, add_zero] at hwe
      have hY0 : exponentCoordinates m (exponentOfCoordinates m
          (-(F.coefficient (sepPrimaryLead (A.primary rL))))) (sepPrimaryLead (A.primary rL)) = 0 :=
        sep_scale_coord_vanish _ _ le_rfl
      have hw0 := cmp_closure_coord_zero hEzero hw (sepPrimaryLead (A.primary rL)) le_rfl
      have hFz : F.coefficient (sepPrimaryLead (A.primary rL)) (sepPrimaryLead (A.primary rL)) = 0 :=
        F.triangular _ _ le_rfl
      have hcoord : exponentCoordinates m e (sepPrimaryLead (A.primary rL)) =
          (ν : ℝ) * (A.primary rL).coefficient (sepPrimaryLead (A.primary rL)) := by
        rw [hwe]
        simp only [sep_coordinates_add, Pi.add_apply, sep_coordinates_zsmul, Pi.smul_apply, hY0,
          hw0, exponentCoordinates_ofCoordinates, smul_eq_mul, smul_zero, add_zero, Pi.neg_apply,
          hFz, neg_zero, mul_zero]
      have hνeq : (ν : ℝ) = νe := by
        rw [hνe, hcoord, mul_div_assoc, div_self (ne_of_gt hcLpos), mul_one]
      have hx : e - exponentOfCoordinates m (νe • (A.primary rL).coefficient) =
          d • exponentOfCoordinates m (-(F.coefficient (sepPrimaryLead (A.primary rL)))) + w := by
        rw [← hνeq, hwe]
        abel
      have hdlow : -(M : ℤ) ≤ d := by
        by_contra hlt
        push_neg at hlt
        have hneg : 0 ≤ -d := by omega
        have hNd : (((-d).toNat : ℕ) : ℤ) = -d := Int.toNat_of_nonneg hneg
        have hdF : d • exponentOfCoordinates m (-(F.coefficient (sepPrimaryLead (A.primary rL)))) =
            (-d).toNat • exponentOfCoordinates m (F.coefficient (sepPrimaryLead (A.primary rL))) := by
          rw [sep_exponentOfCoordinates_neg, zsmul_neg, ← natCast_zsmul, hNd, neg_zsmul]
        have hsumeq : (-d).toNat • exponentOfCoordinates m (F.coefficient (sepPrimaryLead (A.primary rL)))
            + w = e - exponentOfCoordinates m (νe • (A.primary rL).coefficient) := by
          rw [hx, ← hdF]
        have hle := hM (-d).toNat w hw hsumeq
        omega
      have hqle : q ≤ ⌊2 * νe / S.fastLower⌋₊ + M := by
        rw [hνeq] at ha'
        omega
      refine Set.mem_iUnion₂.mpr ⟨some ⟨ν, a', q⟩, Set.mem_union_right _ ⟨ν, a', q, rfl, hνeq, ?_, hqle⟩,
        ?_⟩
      · rw [hνeq] at ha'
        exact ha'
      · exact hi.symm
  exact (hTfin.biUnion fun i _ => sep_base_fiber_finite word.length _).subset hsub


/-- A union over a proposition of a prefix-left finite set is prefix-left finite when the set is,
once the proposition holds. -/
private lemma cmp_prop_iUnion_PF {m : ℕ} {P : Prop} {X : Set (FlagExponent m)}
    (h : P → PrefixLeftFinite X) : PrefixLeftFinite (⋃ (_ : P), X) := by
  by_cases hP : P
  · simpa [hP] using h hP
  · have hempty : (⋃ (_ : P), X) = ∅ := by simp [hP]
    rw [hempty]
    exact PrefixLeftFinite.of_finite Set.finite_empty

/-- The comparable jet terms have prefix-left finite union of supports: the terms over the none
base are finitely many, and the cluster terms are grouped by their charge, the charges being
discrete and the clock powers bounded by the cluster estimate. -/
private lemma cmp_core_prefix {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    [Countable (OrderedMixedTree S)] {C : MixedCertificate K S}
    (A : PrimitiveFlagMap (.mixed S C) D) (c₀ : ℝ)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (hc₀ : 0 < c₀) (word : List (Fin a)) :
    PrefixLeftFinite (⋃ p : ℕ, ⋃ (_ : cmpNonzero (MixedComplexRecipe.jet C word
        (mixedComparableComplexRecipe S c₀)) p),
      Function.support (mixedMonomialArray A ((MixedComplexRecipe.jet C word
        (mixedComparableComplexRecipe S c₀)).monomial p)).coeff) := by
  classical
  obtain ⟨rL, hrL⟩ := sep_clockExpression_primary A 0 A.large_clock_regime.1
  obtain ⟨rW, hrW⟩ := sep_clockExpression_primary A 1 A.large_clock_regime.2.1
  obtain ⟨E, hEPF, hEpos, hEzero, hpow⟩ := cmp_clock_power_support A rL
  have hFpos := cmp_F_pos (A.primary rL)
  have hcLpos := (sepPrimaryLead_spec (A.primary rL)).1
  have hcLzero := (sepPrimaryLead_spec (A.primary rL)).2
  have hClPF : PrefixLeftFinite (AddSubmonoid.closure E : Set (FlagExponent m)) :=
    hEPF.addSubmonoid_closure hEpos
  obtain ⟨F₀, hF₀⟩ : ∃ x : FlagExponent m,
      x = exponentOfCoordinates m (F.coefficient (sepPrimaryLead (A.primary rL))) := ⟨_, rfl⟩
  have hF₀pos : 0 < F₀ := by rw [hF₀]; exact hFpos
  have hEFpos : ∀ x ∈ E ∪ {F₀}, 0 < x := by
    intro x hx
    rcases hx with hx | hx
    · exact hEpos x hx
    · rw [Set.mem_singleton_iff.mp hx]; exact hF₀pos
  have hClFPF : PrefixLeftFinite (AddSubmonoid.closure (E ∪ {F₀}) : Set (FlagExponent m)) :=
    (hEPF.union (PrefixLeftFinite.of_finite (Set.finite_singleton F₀))).addSubmonoid_closure hEFpos
  -- the arrays of single jet terms
  have hArrPF : ∀ p : ℕ, cmpNonzero (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) p →
      PrefixLeftFinite (Function.support (mixedMonomialArray A ((MixedComplexRecipe.jet C word
        (mixedComparableComplexRecipe S c₀)).monomial p)).coeff) := by
    intro p hp
    obtain ⟨_, h1, h2, h3, h4⟩ := cmp_jet_clean C word (mixedComparableComplexRecipe S c₀)
      (fun p' _ => cmp_comparable_clean c₀ p') p hp
    set μ := (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p with hμ
    refine ((PrefixLeftFinite.of_finite (Set.finite_singleton
      (exponentOfCoordinates m (μ.rate 0 • (A.primary rL).coefficient) +
        exponentOfCoordinates m (μ.rate 1 • (A.primary rW).coefficient) +
        (((μ.clockPower 0 : ℤ) - (μ.inversePower 0 : ℤ)) •
          exponentOfCoordinates m (-(F.coefficient (sepPrimaryLead (A.primary rL)))))))).add hClPF).mono ?_
    intro x hx
    obtain ⟨d, hdef, _, w, hw, hxw⟩ := cmp_array_form A hrL hrW hpow _ h1 h2 h3 h4 (μ.clockPower 0)
      le_rfl x hx
    rw [hdef] at hxw
    exact Set.mem_add.mpr ⟨_, Set.mem_singleton _, w, hw, hxw.symm⟩
  have hNone : PrefixLeftFinite (⋃ p ∈ {p : ℕ | p / 11 ^ word.length = mixedComparableNumbering S c₀ none},
      ⋃ (_ : cmpNonzero (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) p),
        Function.support (mixedMonomialArray A ((MixedComplexRecipe.jet C word
          (mixedComparableComplexRecipe S c₀)).monomial p)).coeff) := by
    apply PrefixLeftFinite.biUnion (sep_base_fiber_finite word.length _)
    intro p _
    exact cmp_prop_iUnion_PF (fun hp => hArrPF p hp)
  -- coordinates of a jet term along the leading node of the clock
  have hform_coord : ∀ (t : ℝ) (d : ℤ) (w : FlagExponent m), w ∈ AddSubmonoid.closure E →
      ∀ j : Fin m, j ≤ sepPrimaryLead (A.primary rL) →
        exponentCoordinates m (exponentOfCoordinates m (t • (A.primary rL).coefficient) +
          d • exponentOfCoordinates m (-(F.coefficient (sepPrimaryLead (A.primary rL)))) + w) j =
          t * (A.primary rL).coefficient j := by
    intro t d w hw j hj
    rw [sep_coordinates_add, sep_coordinates_add, Pi.add_apply, Pi.add_apply, sep_coordinates_zsmul,
      Pi.smul_apply, sep_scale_coord_vanish _ j hj, cmp_closure_coord_zero hEzero hw j hj,
      exponentCoordinates_ofCoordinates]
    simp
  -- the cluster terms with a fixed charge
  let slice : ℝ → Set (FlagExponent m) := fun t =>
    ⋃ p ∈ {p : ℕ | ¬ (p / 11 ^ word.length = mixedComparableNumbering S c₀ none) ∧
        ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).monomial p).rate 0 = t},
      ⋃ (_ : cmpNonzero (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) p),
        Function.support (mixedMonomialArray A ((MixedComplexRecipe.jet C word
          (mixedComparableComplexRecipe S c₀)).monomial p)).coeff
  -- a point of a cluster slice: decay exponent of its charge, a bounded integer multiple of the
  -- leading flag scale, and a closure element
  have hslice_form : ∀ t : ℝ, ∀ x ∈ slice t, ∃ d : ℤ, d ≤ (⌊2 * t / S.fastLower⌋₊ : ℤ) ∧
      ∃ w ∈ AddSubmonoid.closure E,
        x = exponentOfCoordinates m (t • (A.primary rL).coefficient) +
          d • exponentOfCoordinates m (-(F.coefficient (sepPrimaryLead (A.primary rL)))) + w := by
    intro t x hx
    obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨hF, hr0⟩ := hp
    obtain ⟨hnz, hxa⟩ := Set.mem_iUnion.mp hxp
    rcases cmp_jet_classify hrates hfast hc₀ word p hnz with hnone | ⟨ν, a', q, _, hr0', hr1, hc1, ha', _⟩
    · exact absurd hnone hF
    · obtain ⟨_, h1, h2, h3, h4⟩ := cmp_jet_clean C word (mixedComparableComplexRecipe S c₀)
        (fun p' _ => cmp_comparable_clean c₀ p') p hnz
      have hνt : (ν : ℝ) = t := by rw [← hr0', hr0]
      obtain ⟨d, _, hd, w, hw, hxw⟩ := cmp_array_form A hrL hrW hpow _ h1 h2 h3 h4 a' hc1 x hxa
      rw [hr0', hr1, zero_smul, exponentOfCoordinates_zero, add_zero, hνt] at hxw
      rw [hνt] at ha'
      exact ⟨d, le_trans hd (by exact_mod_cast ha'), w, hw, hxw⟩
  -- each cluster slice is prefix-left finite: the nonpositive power differences are absorbed by
  -- the closure of the alphabet with the leading flag scale, the positive ones are finitely many
  have hslice_PF : ∀ t : ℝ, PrefixLeftFinite (slice t) := by
    intro t
    have hQ1 : PrefixLeftFinite (({exponentOfCoordinates m (t • (A.primary rL).coefficient)} : Set (FlagExponent m)) +
        (AddSubmonoid.closure (E ∪ {F₀}) : Set (FlagExponent m))) :=
      (PrefixLeftFinite.of_finite (Set.finite_singleton _)).add hClFPF
    have hQ2 : PrefixLeftFinite (⋃ d ∈ Set.Icc (0 : ℤ) (⌊2 * t / S.fastLower⌋₊ : ℤ),
        (({exponentOfCoordinates m (t • (A.primary rL).coefficient) +
          d • exponentOfCoordinates m (-(F.coefficient (sepPrimaryLead (A.primary rL))))} : Set (FlagExponent m)) +
            (AddSubmonoid.closure E : Set (FlagExponent m)))) :=
      PrefixLeftFinite.biUnion (Set.finite_Icc _ _)
        (fun d _ => (PrefixLeftFinite.of_finite (Set.finite_singleton _)).add hClPF)
    refine (hQ1.union hQ2).mono ?_
    intro x hx
    obtain ⟨d, hdA, w, hw, hxw⟩ := hslice_form t x hx
    rcases le_or_gt d 0 with hd0 | hd0
    · left
      have hdN : (((-d).toNat : ℕ) : ℤ) = -d := Int.toNat_of_nonneg (by omega)
      have hdF : d • exponentOfCoordinates m (-(F.coefficient (sepPrimaryLead (A.primary rL)))) =
          (-d).toNat • F₀ := by
        rw [hF₀, sep_exponentOfCoordinates_neg, zsmul_neg, ← natCast_zsmul, hdN, neg_zsmul]
      have hmemN : (-d).toNat • F₀ + w ∈ AddSubmonoid.closure (E ∪ {F₀}) :=
        AddSubmonoid.add_mem _ (AddSubmonoid.nsmul_mem _
          (AddSubmonoid.subset_closure (Set.mem_union_right _ (Set.mem_singleton F₀))) _)
          (AddSubmonoid.closure_mono Set.subset_union_left hw)
      refine Set.mem_add.mpr ⟨_, Set.mem_singleton _, _, hmemN, ?_⟩
      rw [hxw, hdF, add_assoc]
    · right
      refine Set.mem_iUnion₂.mpr ⟨d, ⟨hd0.le, hdA⟩, Set.mem_add.mpr ⟨_, Set.mem_singleton _, w, hw, ?_⟩⟩
      rw [hxw]
  have hslice_coord : ∀ t : ℝ, ∀ x ∈ slice t,
      (∀ j : Fin m, j < sepPrimaryLead (A.primary rL) → exponentCoordinates m x j = 0) ∧
        exponentCoordinates m x (sepPrimaryLead (A.primary rL)) =
          t * (A.primary rL).coefficient (sepPrimaryLead (A.primary rL)) := by
    intro t x hx
    obtain ⟨d, _, w, hw, hxw⟩ := hslice_form t x hx
    rw [hxw]
    exact ⟨fun j hj => by
        rw [hform_coord t d w hw j hj.le, hcLzero j hj, mul_zero],
      hform_coord t d w hw _ le_rfl⟩
  have hHeadFin : ∀ M : ℝ, {x : ℝ | x ≤ M ∧ ∃ t : ℝ, t ∈ mixedTreeChargeSet S c₀ ∧
      t * (A.primary rL).coefficient (sepPrimaryLead (A.primary rL)) = x}.Finite := by
    intro M
    refine ((sep_charge_below_finite hrates hc₀ (M / (A.primary rL).coefficient
      (sepPrimaryLead (A.primary rL)))).image (fun t => t * (A.primary rL).coefficient
        (sepPrimaryLead (A.primary rL)))).subset ?_
    rintro x ⟨hxM, t, ht, htx⟩
    refine ⟨t, ⟨?_, ht⟩, htx⟩
    rw [le_div_iff₀ hcLpos, htx]
    exact hxM
  have hHeadFib : ∀ x : ℝ, {t : ℝ | t ∈ mixedTreeChargeSet S c₀ ∧
      t * (A.primary rL).coefficient (sepPrimaryLead (A.primary rL)) = x}.Finite := by
    intro x
    refine (Set.finite_singleton (x / (A.primary rL).coefficient (sepPrimaryLead (A.primary rL)))).subset ?_
    intro t ht
    apply Set.mem_singleton_iff.mpr
    apply mul_right_cancel₀ hcLpos.ne'
    rw [ht.2, div_mul_cancel₀ _ hcLpos.ne']
  have hCharge := sep_prefixLeftFinite_chargeSlices (sepPrimaryLead (A.primary rL))
    (mixedTreeChargeSet S c₀) (fun t => t * (A.primary rL).coefficient (sepPrimaryLead (A.primary rL)))
    slice (fun t _ => hslice_PF t) (fun t _ x hx => hslice_coord t x hx) hHeadFin hHeadFib
  have hcover : (⋃ p : ℕ, ⋃ (_ : cmpNonzero (MixedComplexRecipe.jet C word
        (mixedComparableComplexRecipe S c₀)) p),
      Function.support (mixedMonomialArray A ((MixedComplexRecipe.jet C word
        (mixedComparableComplexRecipe S c₀)).monomial p)).coeff) ⊆
      (⋃ p ∈ {p : ℕ | p / 11 ^ word.length = mixedComparableNumbering S c₀ none},
        ⋃ (_ : cmpNonzero (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) p),
          Function.support (mixedMonomialArray A ((MixedComplexRecipe.jet C word
            (mixedComparableComplexRecipe S c₀)).monomial p)).coeff) ∪
        ⋃ t ∈ mixedTreeChargeSet S c₀, slice t := by
    intro x hx
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hnz, hxp⟩ := Set.mem_iUnion.mp hp
    by_cases hF : p / 11 ^ word.length = mixedComparableNumbering S c₀ none
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨p, hF, Set.mem_iUnion.mpr ⟨hnz, hxp⟩⟩)
    · right
      rcases cmp_jet_classify hrates hfast hc₀ word p hnz with hnone | ⟨ν, a', q, _, hr0, _, _, _, _⟩
      · exact absurd hnone hF
      · exact Set.mem_iUnion₂.mpr ⟨(ν : ℝ), ν.2, Set.mem_iUnion₂.mpr ⟨p, ⟨hF, hr0⟩,
          Set.mem_iUnion.mpr ⟨hnz, hxp⟩⟩⟩
  exact (hNone.union hCharge).mono hcover

/- Proof sketch. Mirror `mixedSeparated_recipe_summable` (Pending/SeparatedRecipeSummable.lean, proved) with the comparable
recipe (`mixedComparableComplexRecipe`, one term per charge, clock power and inverse power, trees summed in the coefficient):
an envelope family over the jet monomials (charges in `mixedTreeChargeSet` with bounded clock powers per charge, the derivative
pieces of the word shift them by at most `word.length`), prefix-left finiteness of the supports and the summed majorant, as
`fastRecipeJet_summable_of_envelopes` (Pending/FastRecipeJetSummable.lean). Split freely in this file. -/
/-- The restricted comparable jet has formally summable terms along a comparable substitution. Source:
`08-mixed.tex:438–466,1368–1379`. Remaining work: a comparable envelope family and its summability (the owner's sketch,
clause (2)), mirroring `fastRecipeJet_summable_of_envelopes`. -/
theorem comparable_jet_summable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (G : MixedTreeCoefficients S)
    (C : MixedCertificate K S) (hC : C.amplitude ≤ G.amplitude / 32 ∧ C.inputRadius ≤ G.inputRadius / 32 ∧
      C.parameterSlack ≤ G.parameterRadius / 32) (word : List (Fin a)) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧ ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) (sign : Bool) :
    FlagFamilySummable (mixedTerm ((MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).restrict C) A sign) := by
  constructor
  · refine (cmp_core_prefix A c₀ hrates hfast hc₀ word).mono ?_
    intro e he
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp he
    have hpe : e ∈ Function.support (mixedTerm ((MixedComplexRecipe.jet C word
        (mixedComparableComplexRecipe S c₀)).restrict C) A sign p).coeff := hp
    obtain ⟨hnz, hcoef⟩ := cmp_term_coeff_support c₀ word A sign p e hpe
    exact Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hnz, hcoef⟩⟩
  · intro e
    refine (cmp_core_fiber A c₀ hrates hfast hc₀ word e).subset ?_
    intro p hp
    exact cmp_term_coeff_support c₀ word A sign p e hp

end Hilbert16.MixedLayers
