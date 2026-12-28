import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastAdmissibilityDefs
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.OneRateLayers.Pending.PrimaryFormalUnit
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorGerm
/-! # Successive-prefix finiteness of the fast monomial family -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {C : MixedCertificate K S}

private lemma finite_nat_box {k : ℕ} (bound : Fin k → ℕ) :
    {μ : Fin k → ℕ | ∀ i, μ i ≤ bound i}.Finite := by
  have : Finite {μ : Fin k → ℕ | ∀ i, μ i ≤ bound i} :=
    Finite.of_injective
      (fun ⟨μ, hμ⟩ i => (⟨μ i, Nat.lt_succ_of_le (hμ i)⟩ : Fin (bound i + 1)))
      (fun ⟨μ₁, h₁⟩ ⟨μ₂, h₂⟩ h =>
        Subtype.ext (funext fun i => Fin.ext_iff.mp (congr_fun h i)))
  exact toFinite _

private lemma nat_le_of_rat_mul_lt {q : ℚ} (hq : 0 < q) {N n : ℕ}
    (h : q * (n : ℚ) < (N : ℚ)) : n ≤ N * q.den := by
  have hnum : 1 ≤ (q.num : ℚ) := by
    have : 0 < q.num := Rat.num_pos.mpr hq
    exact_mod_cast this
  have h2 : (n : ℚ) ≤ (q * (n : ℚ)) * (q.den : ℚ) := by
    calc
      (n : ℚ) = 1 * (n : ℚ) := by ring
      _ ≤ (q.num : ℚ) * (n : ℚ) := by nlinarith
      _ = (q * (q.den : ℚ)) * (n : ℚ) := by rw [Rat.mul_den_eq_num]
      _ = (q * (n : ℚ)) * (q.den : ℚ) := by ring
  have h3 : (q * (n : ℚ)) * (q.den : ℚ) ≤ (N : ℚ) * (q.den : ℚ) := by
    nlinarith
  have h4 : (n : ℚ) ≤ ((N * q.den : ℕ) : ℚ) := by
    push_cast
    linarith
  exact_mod_cast h4

private def fastLeftBound (S : MixedSpec) (N : ℕ) : Fin S.left.count → ℕ :=
  fun i => N * (S.left.intercept i).den

private def fastRightBound (S : MixedSpec) (N : ℕ) : Fin S.right.count → ℕ :=
  fun i => N * (S.right.intercept i).den

private def fastLeftChargeVector (S : MixedSpec) (v : Fin S.left.count → ℕ) : ℚ :=
  ∑ i, S.left.intercept i * (v i : ℚ)

private def fastRightChargeVector (S : MixedSpec) (v : Fin S.right.count → ℕ) : ℚ :=
  ∑ i, S.right.intercept i * (v i : ℚ)

private lemma fastLeft_charge_below_finite (S : MixedSpec) (h : S.damped = true) (N : ℕ) :
    {v : Fin S.left.count → ℕ | fastLeftChargeVector S v < N}.Finite := by
  obtain ⟨hleft, _⟩ := S.damped_rates h
  refine (finite_nat_box (fastLeftBound S N)).subset ?_
  intro v hv i
  have hterm : S.left.intercept i * (v i : ℚ) ≤ fastLeftChargeVector S v := by
    unfold fastLeftChargeVector
    exact Finset.single_le_sum
      (fun j _ => mul_nonneg (le_of_lt (hleft j).2.1) (Nat.cast_nonneg _))
      (Finset.mem_univ i)
  have hlt : S.left.intercept i * (v i : ℚ) < (N : ℚ) := hterm.trans_lt hv
  exact nat_le_of_rat_mul_lt (hleft i).2.1 hlt

private lemma fastRight_charge_below_finite (S : MixedSpec) (h : S.damped = true) (N : ℕ) :
    {v : Fin S.right.count → ℕ | fastRightChargeVector S v < N}.Finite := by
  obtain ⟨_, hright⟩ := S.damped_rates h
  refine (finite_nat_box (fastRightBound S N)).subset ?_
  intro v hv i
  have hterm : S.right.intercept i * (v i : ℚ) ≤ fastRightChargeVector S v := by
    unfold fastRightChargeVector
    exact Finset.single_le_sum
      (fun j _ => mul_nonneg (le_of_lt (hright j).2.1) (Nat.cast_nonneg _))
      (Finset.mem_univ i)
  have hlt : S.right.intercept i * (v i : ℚ) < (N : ℚ) := hterm.trans_lt hv
  exact nat_le_of_rat_mul_lt (hright i).2.1 hlt

private lemma fastLeft_charge_values_below_finite (S : MixedSpec) (h : S.damped = true)
    (N : ℕ) : {q : ℚ | ∃ v, fastLeftChargeVector S v = q ∧ q < N}.Finite := by
  have hf := fastLeft_charge_below_finite S h N
  refine (hf.image fun v => fastLeftChargeVector S v).subset ?_
  intro q hq
  change ∃ v, fastLeftChargeVector S v < N ∧ fastLeftChargeVector S v = q
  rcases hq with ⟨v, heq, hv⟩
  refine ⟨v, ?_, heq⟩
  simpa [heq] using hv

private lemma fastRight_charge_values_below_finite (S : MixedSpec) (h : S.damped = true)
    (N : ℕ) : {q : ℚ | ∃ v, fastRightChargeVector S v = q ∧ q < N}.Finite := by
  have hf := fastRight_charge_below_finite S h N
  refine (hf.image fun v => fastRightChargeVector S v).subset ?_
  intro q hq
  change ∃ v, fastRightChargeVector S v < N ∧ fastRightChargeVector S v = q
  rcases hq with ⟨v, heq, hv⟩
  refine ⟨v, ?_, heq⟩
  simpa [heq] using hv

private lemma fastChartCharges_nonneg (S : MixedSpec) (h : S.damped = true)
    (μ : MixedFastIndex S) :
    0 ≤ mixedChartLeftCharge S μ ∧ 0 ≤ mixedChartRightCharge S μ := by
  obtain ⟨hleft, hright⟩ := S.damped_rates h
  constructor
  · simp only [mixedChartLeftCharge, mixedLeftCost, Bool.false_eq_true, ↓reduceIte]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (le_of_lt (hleft i).2.1) (Nat.cast_nonneg _)
  · simp only [mixedChartRightCharge, mixedRightCost, Bool.false_eq_true, ↓reduceIte]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (le_of_lt (hright i).2.1) (Nat.cast_nonneg _)

private lemma fastEndpointCharge_bounded_finite (S : MixedSpec) (h : S.damped = true)
    (M : ℝ) :
    {tau : ℚ | fastEndpointCharge S tau ∧ (tau : ℝ) ≤ M}.Finite := by
  let N : ℕ := Nat.ceil M + 1
  have hMN : M < (N : ℝ) := by
    have hceil : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
    have hsucc : (Nat.ceil M : ℝ) < ((Nat.ceil M + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_self (Nat.ceil M)
    dsimp [N]
    exact hceil.trans_lt hsucc
  let L : Set ℚ := {q | ∃ v, fastLeftChargeVector S v = q ∧ q < N}
  let R : Set ℚ := {q | ∃ v, fastRightChargeVector S v = q ∧ q < N}
  have hL : L.Finite := fastLeft_charge_values_below_finite S h N
  have hR : R.Finite := fastRight_charge_values_below_finite S h N
  have hsum : (Set.image (fun p : ℚ × ℚ => p.1 + p.2) (L ×ˢ R)).Finite :=
    (hL.prod hR).image fun p : ℚ × ℚ => p.1 + p.2
  refine hsum.subset ?_
  intro tau htau
  rcases htau.1 with ⟨mu, nu, hcharge⟩
  have hmu := fastChartCharges_nonneg S h mu
  have hnu := fastChartCharges_nonneg S h nu
  have htau_lt : tau < (N : ℚ) := by
    have : (tau : ℝ) < (N : ℝ) := lt_of_le_of_lt htau.2 hMN
    exact_mod_cast this
  have hleft_lt : mixedChartLeftCharge S mu < N := by
    have hle : mixedChartLeftCharge S mu ≤ tau := by rw [← hcharge]; linarith [hnu.2]
    exact hle.trans_lt htau_lt
  have hright_lt : mixedChartRightCharge S nu < N := by
    have hle : mixedChartRightCharge S nu ≤ tau := by rw [← hcharge]; linarith [hmu.1]
    exact hle.trans_lt htau_lt
  let vl : Fin S.left.count → ℕ := fun i => mu (Fin.castAdd S.right.count i)
  let vr : Fin S.right.count → ℕ := fun i => nu (Fin.natAdd S.left.count i)
  have hleft_eq : mixedChartLeftCharge S mu = fastLeftChargeVector S vl := by
    simp [mixedChartLeftCharge, mixedLeftCost, fastLeftChargeVector, vl]
  have hright_eq : mixedChartRightCharge S nu = fastRightChargeVector S vr := by
    simp [mixedChartRightCharge, mixedRightCost, fastRightChargeVector, vr]
  have hleft_mem : mixedChartLeftCharge S mu ∈ L := by
    dsimp [L]
    exact ⟨vl, hleft_eq.symm, hleft_lt⟩
  have hright_mem : mixedChartRightCharge S nu ∈ R := by
    dsimp [R]
    exact ⟨vr, hright_eq.symm, hright_lt⟩
  change tau ∈ Set.image (fun p : ℚ × ℚ => p.1 + p.2) (L ×ˢ R)
  refine ⟨(mixedChartLeftCharge S mu, mixedChartRightCharge S nu), ?_, ?_⟩
  · exact ⟨hleft_mem, hright_mem⟩
  · exact hcharge

private theorem fast_exponentOfCoordinates_add (x y : Space m) :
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

private theorem fast_exponentOfCoordinates_neg (x : Space m) :
    exponentOfCoordinates m (-x) = -exponentOfCoordinates m x := by
  have hsum : exponentOfCoordinates m (-x) + exponentOfCoordinates m x = 0 := by
    rw [← fast_exponentOfCoordinates_add]
    simp [exponentOfCoordinates_zero]
  exact (eq_neg_iff_add_eq_zero).2 hsum

private theorem fast_exponentOfCoordinates_nat_smul (q : ℕ) (x : Space m) :
    exponentOfCoordinates m ((q : ℝ) • x) = q • exponentOfCoordinates m x := by
  induction q with
  | zero => simp [exponentOfCoordinates_zero]
  | succ q ih =>
      rw [Nat.cast_succ, add_smul, fast_exponentOfCoordinates_add, ih]
      simp only [one_smul]
      rw [← succ_nsmul]

private theorem fast_exponentOfCoordinates_sub (x y : Space m) :
    exponentOfCoordinates m (x - y) =
      exponentOfCoordinates m x - exponentOfCoordinates m y := by
  rw [sub_eq_add_neg, fast_exponentOfCoordinates_add, fast_exponentOfCoordinates_neg,
    sub_eq_add_neg]

private theorem fast_exponentOfCoordinates_pos_of_first_positive :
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
            fast_exponentOfCoordinates_pos_of_first_positive (Fin.tail x) i
              (by change 0 < x i.succ; exact hi) (by
                intro j hj
                apply hzero j.succ
                exact Fin.succ_lt_succ_iff.mpr hj)
          change 0 < toLex (x 0, exponentOfCoordinates m (Fin.tail x))
          rw [hx0]
          exact Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, htail⟩)

private theorem fast_exponentCoordinates_neg (ν : Hilbert16.Retest.FlagExponent m) :
    exponentCoordinates m (-ν) = -exponentCoordinates m ν := by
  have hleft := exponentOfCoordinates_coordinates m (-ν)
  have hright : exponentOfCoordinates m (-exponentCoordinates m ν) = -ν := by
    rw [fast_exponentOfCoordinates_neg, exponentOfCoordinates_coordinates]
  have h := congrArg (fun x : Hilbert16.Retest.FlagExponent m => exponentCoordinates m x)
    (hleft.trans hright.symm)
  simpa only [exponentCoordinates_ofCoordinates] using h

private theorem fast_exists_first_positive_of_exponent_pos :
    ∀ {m : ℕ} {ν : Hilbert16.Retest.FlagExponent m}, 0 < ν →
      ∃ i₀ : Fin m, 0 < exponentCoordinates m ν i₀ ∧
        ∀ j : Fin m, j < i₀ → exponentCoordinates m ν j = 0
  | 0, ν, hν => False.elim (lt_irrefl _ hν)
  | m + 1, ν, hν => by
      have hlex : (0 : ℝ ×ₗ Hilbert16.Retest.FlagExponent m) < ν := hν
      rcases Prod.Lex.lt_iff.mp hlex with hhead | ⟨hhead, htail⟩
      · refine ⟨0, ?_, fun j hj => False.elim (Nat.not_lt_zero j.val hj)⟩
        simpa [exponentCoordinates] using hhead
      · obtain ⟨i₀, hi₀, hzero⟩ := fast_exists_first_positive_of_exponent_pos htail
        refine ⟨i₀.succ, ?_, ?_⟩
        · simpa [exponentCoordinates] using hi₀
        · refine Fin.cases ?_ ?_
          · intro _
            simpa [exponentCoordinates] using hhead.symm
          · intro j hj
            have hj' : j < i₀ := Fin.succ_lt_succ_iff.mp hj
            simpa [exponentCoordinates] using hzero j hj'

private theorem fast_flagSequence_tendsto_exponent_sum
    (T : FlagSequence F) {ν : Hilbert16.Retest.FlagExponent m} (hν : 0 < ν) :
    Tendsto (fun q => ∑ i, exponentCoordinates m ν i * T.scale q i) atTop atTop := by
  obtain ⟨i₀, hi₀, hbefore⟩ := fast_exists_first_positive_of_exponent_pos hν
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

private theorem fast_reference_log_scale
    (D : RealFlagCoordinates F n b) (q : ℕ) (i : Fin m)
    (hi : i ∉ Set.range F.freeNode) :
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

private theorem fast_primary_scale_gap_positive
    (D : RealFlagCoordinates F n b) (i₀ j : Fin m) (hij : i₀ < j)
    (hi₀ : i₀ ∉ Set.range F.freeNode) (hj : j ∉ Set.range F.freeNode) :
    0 < exponentOfCoordinates m (F.coefficient i₀ - F.coefficient j) := by
  let ν := exponentOfCoordinates m (F.coefficient i₀ - F.coefficient j)
  let μ := -ν
  have hcoord : exponentCoordinates m ν = F.coefficient i₀ - F.coefficient j := by
    simp [ν]
  have hcoordNeg : exponentCoordinates m μ = F.coefficient j - F.coefficient i₀ := by
    dsimp [μ]
    rw [fast_exponentCoordinates_neg, hcoord]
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
            have hlogj := fast_reference_log_scale D q j hj
            have hlogi := fast_reference_log_scale D q i₀ hi₀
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
      exact (fast_flagSequence_tendsto_exponent_sum D.flag hμpos).eventually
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

private noncomputable def fastPrimaryLead (P : PrimaryCombination D) : Fin m :=
  Classical.choose P.positive_leading

private theorem fastPrimaryLead_spec (P : PrimaryCombination D) :
    0 < P.coefficient (fastPrimaryLead P) ∧
      ∀ j, j < fastPrimaryLead P → P.coefficient j = 0 :=
  Classical.choose_spec P.positive_leading

private theorem fast_leadIndex_eq_primaryLead (P : PrimaryCombination D) :
    leadIndex P.coefficient = (fastPrimaryLead P : WithTop (Fin m)) := by
  let i₀ := fastPrimaryLead P
  let s := Finset.univ.filter fun i : Fin m => P.coefficient i ≠ 0
  have hi₀ : i₀ ∈ s := by
    simp [s, i₀, ne_of_gt (fastPrimaryLead_spec P).1]
  have hLower : (i₀ : WithTop (Fin m)) ≤ s.min := by
    apply Finset.le_min
    intro i hi
    have hci : P.coefficient i ≠ 0 := (Finset.mem_filter.mp hi).2
    by_contra hnot
    have hnot' : ¬ fastPrimaryLead P ≤ i := by simpa using hnot
    exact hci ((fastPrimaryLead_spec P).2 i (lt_of_not_ge hnot'))
  have hUpper : s.min ≤ (i₀ : WithTop (Fin m)) := Finset.min_le hi₀
  unfold leadIndex
  dsimp [s, i₀] at hLower hUpper ⊢
  exact le_antisymm hUpper hLower

private theorem fast_clockExpression_primary
    {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
    (A : PrimitiveFlagMap (.mixed S C) D) (j : Fin 2)
    (hprim : (A.clockExpression j).IsPrimary) :
    ∃ r, A.clockExpression j = .primary r := by
  cases hclock : A.clockExpression j with
  | primary r => exact ⟨r, rfl⟩
  | ordinary v => simp [ClockExpression.IsPrimary, hclock] at hprim

private theorem fast_mixed_leads_order {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {C : MixedCertificate K S} (reg : MixedRegime) (hreg : reg.order = .gt)
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg) :
    ∃ rL rW, A.clockExpression 0 = .primary rL ∧ A.clockExpression 1 = .primary rW ∧
      fastPrimaryLead (A.primary rW) < fastPrimaryLead (A.primary rL) := by
  have hprim0 : (A.clockExpression 0).IsPrimary := A.large_clock_regime.1
  have hprim1 : (A.clockExpression 1).IsPrimary := A.large_clock_regime.2.1
  obtain ⟨rL, hrL⟩ := fast_clockExpression_primary A 0 hprim0
  obtain ⟨rW, hrW⟩ := fast_clockExpression_primary A 1 hprim1
  have hidxL : leadIndex (clockCoefficient (A.clockExpression 0)) =
      (fastPrimaryLead (A.primary rL) : WithTop (Fin m)) := by
    rw [hrL]
    exact fast_leadIndex_eq_primaryLead (A.primary rL)
  have hidxW : leadIndex (clockCoefficient (A.clockExpression 1)) =
      (fastPrimaryLead (A.primary rW) : WithTop (Fin m)) := by
    rw [hrW]
    exact fast_leadIndex_eq_primaryLead (A.primary rW)
  have hcompare : compare (leadIndex (clockCoefficient (A.clockExpression 0)))
      (leadIndex (clockCoefficient (A.clockExpression 1))) = .gt := by
    have h := congrArg MixedRegime.order hA
    change compare (leadIndex (clockCoefficient (A.clockExpression 0)))
      (leadIndex (clockCoefficient (A.clockExpression 1))) = reg.order at h
    rw [hreg] at h
    exact h
  rw [hidxL, hidxW] at hcompare
  have hnodes : fastPrimaryLead (A.primary rW) < fastPrimaryLead (A.primary rL) := by
    exact WithTop.coe_lt_coe.mp (compare_gt_iff_gt.mp hcompare)
  exact ⟨rL, rW, hrL, hrW, hnodes⟩

private noncomputable def fastPrimaryClockTermGerm (P : PrimaryCombination D) (i : Fin m) :
    ComplexOrdinaryGerm b :=
  ordinaryGermAt b (fun _ => ((P.coefficient i : ℝ) : ℂ)) *
    ordinaryGermAt b (fun t => (Real.exp (D.background t i) : ℂ))

private theorem fast_primaryClockTerm_eq_single (P : PrimaryCombination D) (i : Fin m) :
    flagConstant m (fun _ => ((P.coefficient i : ℝ) : ℂ)) * formalScale D i =
      Hilbert16.Retest.CoefficientArray.single (exponentOfCoordinates m (-(F.coefficient i)))
        (fastPrimaryClockTermGerm P i) := by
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

private noncomputable def fastPrimaryClockTerm (P : PrimaryCombination D) (i : Fin m) :
    FlagArray m n b :=
  Hilbert16.Retest.CoefficientArray.single (exponentOfCoordinates m (-(F.coefficient i)))
    (fastPrimaryClockTermGerm P i)

private theorem fast_primaryClock_eq_sum {r : ℕ}
    (primary : Fin r → PrimaryCombination D) (j : Fin r) :
    formalClock D (ClockExpression.primary (primary := primary) j) =
      (∑ i : Fin m, fastPrimaryClockTerm (primary j) i) +
        Hilbert16.Retest.CoefficientArray.single 0 (ordinaryGermAt b
          (fun t => (((primary j).ordinary.value t : ℝ) : ℂ))) := by
  change (∑ i : Fin m,
      flagConstant m (fun _ => (((primary j).coefficient i : ℝ) : ℂ)) * formalScale D i) +
        flagConstant m (fun t => (((primary j).ordinary.value t : ℝ) : ℂ)) =
      (∑ i : Fin m, fastPrimaryClockTerm (primary j) i) +
        Hilbert16.Retest.CoefficientArray.single 0 (ordinaryGermAt b
          (fun t => (((primary j).ordinary.value t : ℝ) : ℂ)))
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    exact fast_primaryClockTerm_eq_single (primary j) i

private theorem fast_coeff_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → FlagArray m n b) (e : Hilbert16.Retest.FlagExponent m) :
    (∑ i ∈ s, f i).coeff e = ∑ i ∈ s, (f i).coeff e := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha, Hilbert16.Retest.CoefficientArray.coeff_add,
        Pi.add_apply, ih]

private theorem fast_support_finset_sum_subset {ι : Type*} [Fintype ι]
    (f : ι → FlagArray m n b) :
    Function.support (∑ i, f i).coeff ⊆ ⋃ i, Function.support (f i).coeff := by
  classical
  intro e he
  have hcoeff := fast_coeff_finset_sum Finset.univ f e
  change (∑ i, f i).coeff e ≠ 0 at he
  rw [hcoeff] at he
  by_contra hnot
  simp only [Set.mem_iUnion, not_exists] at hnot
  have hzero : ∑ i, (f i).coeff e = 0 := Finset.sum_eq_zero fun i _ => by
    by_contra hne
    exact hnot i (by simpa [Function.mem_support] using hne)
  exact he hzero

private theorem fast_single_support_spec {e g : Hilbert16.Retest.FlagExponent m}
    {a : ComplexOrdinaryGerm b}
    (he : e ∈ Function.support (Hilbert16.Retest.CoefficientArray.single g a).coeff) :
    e = g ∧ a ≠ 0 := by
  change (Hilbert16.Retest.CoefficientArray.single g a).coeff e ≠ 0 at he
  rw [Hilbert16.Retest.CoefficientArray.coeff_single] at he
  by_cases h : e = g
  · subst e
    simp at he
    exact ⟨rfl, he⟩
  · simp [h] at he

private theorem fast_ordinaryGermAt_zero :
    ordinaryGermAt b (fun _ : Space n => (0 : ℂ)) = 0 := by
  dsimp [ordinaryGermAt]
  rw [dif_pos analyticAt_const]
  rfl

private theorem fast_primaryClock_support_lower {r : ℕ}
    (primary : Fin r → PrimaryCombination D) (j : Fin r) :
    ∀ e ∈ Function.support (formalClock D (ClockExpression.primary (primary := primary) j)).coeff,
      exponentOfCoordinates m (-(F.coefficient (fastPrimaryLead (primary j)))) ≤ e := by
  let P := primary j
  let i₀ := fastPrimaryLead P
  let g : Hilbert16.Retest.FlagExponent m := exponentOfCoordinates m (-(F.coefficient i₀))
  have hlead := fastPrimaryLead_spec P
  have hi₀free : i₀ ∉ Set.range F.freeNode := P.primary_logs i₀ (ne_of_gt hlead.1)
  obtain ⟨l, hl, hFpos, hFzero⟩ := F.leading i₀ hi₀free
  have hFlex : 0 < exponentOfCoordinates m (F.coefficient i₀) :=
    fast_exponentOfCoordinates_pos_of_first_positive (F.coefficient i₀) l hFpos hFzero
  have hgneg : g < 0 := by
    dsimp [g]
    rw [fast_exponentOfCoordinates_neg]
    exact neg_neg_of_pos hFlex
  have hdecomp := fast_primaryClock_eq_sum primary j
  intro e he
  rw [hdecomp] at he
  have hparts : e ∈ Function.support (∑ i : Fin m, fastPrimaryClockTerm P i).coeff ∪
      Function.support (Hilbert16.Retest.CoefficientArray.single 0
        (ordinaryGermAt b (fun t => ((P.ordinary.value t : ℝ) : ℂ)))).coeff :=
    Function.support_add _ _ he
  rcases hparts with hsum | hord
  · have hsome : ∃ i : Fin m,
        e ∈ Function.support (fastPrimaryClockTerm P i).coeff := by
      exact Set.mem_iUnion.mp
        ((fast_support_finset_sum_subset (fastPrimaryClockTerm P)) hsum)
    rcases hsome with ⟨i, hi⟩
    have hs := fast_single_support_spec hi
    have hci : P.coefficient i ≠ 0 := by
      intro hzero
      have hc : ordinaryGermAt b (fun _ : Space n => ((P.coefficient i : ℝ) : ℂ)) = 0 := by
        have hf : (fun _ : Space n => ((P.coefficient i : ℝ) : ℂ)) = fun _ => (0 : ℂ) := by
          funext t
          simp [hzero]
        rw [hf, fast_ordinaryGermAt_zero]
      have : fastPrimaryClockTermGerm P i = 0 := by
        simp [fastPrimaryClockTermGerm, hc]
      exact hs.2 this
    have hleadle : i₀ ≤ i := by
      by_contra hnot
      have hlt : i < i₀ := lt_of_not_ge hnot
      exact hci (hlead.2 i hlt)
    rcases lt_or_eq_of_le hleadle with hlt | heq
    · have hgap : 0 < exponentOfCoordinates m (F.coefficient i₀ - F.coefficient i) :=
        fast_primary_scale_gap_positive D i₀ i hlt hi₀free (P.primary_logs i hci)
      have hdiff : exponentOfCoordinates m (-(F.coefficient i)) - g =
          exponentOfCoordinates m (F.coefficient i₀ - F.coefficient i) := by
        dsimp [g]
        rw [← fast_exponentOfCoordinates_sub]
        congr 1
        ext l
        simp
        ring
      have hgt : g < exponentOfCoordinates m (-(F.coefficient i)) := by
        apply sub_pos.mp
        rw [hdiff]
        exact hgap
      rw [hs.1]
      exact hgt.le
    · subst i
      exact le_of_eq (by simpa [g, fastPrimaryClockTerm] using hs.1.symm)
  · have he0 : e = 0 := (fast_single_support_spec hord).1
    subst e
    exact hgneg.le

private theorem fast_primaryClock_leading_coeff {r : ℕ}
    (primary : Fin r → PrimaryCombination D) (j : Fin r) :
    (formalClock D (ClockExpression.primary (primary := primary) j)).coeff
        (exponentOfCoordinates m (-(F.coefficient (fastPrimaryLead (primary j))))) =
      fastPrimaryClockTermGerm (primary j) (fastPrimaryLead (primary j)) := by
  let P := primary j
  let i₀ := fastPrimaryLead P
  let g : Hilbert16.Retest.FlagExponent m := exponentOfCoordinates m (-(F.coefficient i₀))
  have hlead := fastPrimaryLead_spec P
  have hi₀free : i₀ ∉ Set.range F.freeNode := P.primary_logs i₀ (ne_of_gt hlead.1)
  have hdecomp := fast_primaryClock_eq_sum primary j
  have hgneg : g < 0 := by
    obtain ⟨l, _, hpos, hzero⟩ := F.leading i₀ hi₀free
    have hFpos : 0 < exponentOfCoordinates m (F.coefficient i₀) :=
      fast_exponentOfCoordinates_pos_of_first_positive (F.coefficient i₀) l hpos hzero
    dsimp [g]
    rw [fast_exponentOfCoordinates_neg]
    exact neg_neg_of_pos hFpos
  have hterm (i : Fin m) :
      (fastPrimaryClockTerm P i).coeff g =
        if i = i₀ then fastPrimaryClockTermGerm P i₀ else 0 := by
    by_cases hie : i = i₀
    · subst i
      simp [fastPrimaryClockTerm, g]
    · by_cases hci : P.coefficient i = 0
      · have hc : ordinaryGermAt b (fun _ : Space n => ((P.coefficient i : ℝ) : ℂ)) = 0 := by
          have hf : (fun _ : Space n => ((P.coefficient i : ℝ) : ℂ)) = fun _ => (0 : ℂ) := by
            funext t
            simp [hci]
          rw [hf, fast_ordinaryGermAt_zero]
        have hgi : fastPrimaryClockTermGerm P i = 0 := by
          simp [fastPrimaryClockTermGerm, hc]
        simp [fastPrimaryClockTerm, g, hie, hgi]
      · have hle : i₀ ≤ i := by
          by_contra hnot
          exact hci (hlead.2 i (lt_of_not_ge hnot))
        have hlt : i₀ < i := lt_of_le_of_ne hle (Ne.symm hie)
        have hgap : 0 < exponentOfCoordinates m (F.coefficient i₀ - F.coefficient i) :=
          fast_primary_scale_gap_positive D i₀ i hlt hi₀free (P.primary_logs i hci)
        have hdiff : exponentOfCoordinates m (-(F.coefficient i)) - g =
            exponentOfCoordinates m (F.coefficient i₀ - F.coefficient i) := by
          dsimp [g]
          rw [← fast_exponentOfCoordinates_sub]
          congr 1
          ext l
          simp
          ring
        have hneq : g ≠ exponentOfCoordinates m (-(F.coefficient i)) := by
          intro heq
          have hz : exponentOfCoordinates m (-(F.coefficient i)) - g = 0 := by rw [heq]; simp
          rw [hdiff] at hz
          exact (ne_of_gt hgap) hz
        simp [fastPrimaryClockTerm, g, hie, hneq]
  have hsumCoeff : (∑ i : Fin m, fastPrimaryClockTerm P i).coeff g =
      ∑ i : Fin m, (fastPrimaryClockTerm P i).coeff g :=
    fast_coeff_finset_sum Finset.univ (fastPrimaryClockTerm P) g
  rw [hdecomp, Hilbert16.Retest.CoefficientArray.coeff_add, Pi.add_apply, hsumCoeff]
  have hsumValue :
      (∑ i : Fin m, (fastPrimaryClockTerm P i).coeff g) =
        fastPrimaryClockTermGerm P i₀ := by
    rw [Finset.sum_eq_single i₀]
    · simp [hterm]
    · intro i _ hie
      rw [hterm i]
      simp [hie]
    · intro hnot
      exact (hnot (Finset.mem_univ i₀)).elim
  rw [hsumValue]
  simp [P, i₀, g, hgneg.ne]

private theorem fast_complexOrdinaryGerm_isUnit_of_nonzero
    (f : Space n → ℂ) (hf : AnalyticAt ℝ f b) (hfb : f b ≠ 0) :
    IsUnit (ComplexOrdinaryGerm.ofFun f hf) := by
  let g : Space n → ℂ := fun t => (f t)⁻¹
  have hg : AnalyticAt ℝ g b := hf.inv hfb
  apply IsUnit.of_mul_eq_one (ComplexOrdinaryGerm.ofFun g hg)
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards [hf.continuousAt.eventually_ne hfb] with t ht
  simp [g, ht]

private theorem fast_ordinaryGermAt_constant_isUnit (c : ℂ) (hc : c ≠ 0) :
    IsUnit (ordinaryGermAt b (fun _ : Space n => c)) := by
  rw [ordinaryGermAt, dif_pos analyticAt_const]
  exact fast_complexOrdinaryGerm_isUnit_of_nonzero _ analyticAt_const hc

private theorem fast_ordinaryGermAt_expBackground_isUnit (i : Fin m) :
    IsUnit (ordinaryGermAt b (fun t => (Real.exp (D.background t i) : ℂ))) := by
  have hbg : AnalyticAt ℝ (fun t => D.background t i) b :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).analyticAt _).comp
      (D.background_analytic b D.ordinary_contains)
  have hf : AnalyticAt ℝ (fun t => (Real.exp (D.background t i) : ℂ)) b :=
    (Complex.ofRealCLM.analyticAt _).comp hbg.rexp'
  have hfb : (fun t => (Real.exp (D.background t i) : ℂ)) b ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  rw [ordinaryGermAt, dif_pos hf]
  exact fast_complexOrdinaryGerm_isUnit_of_nonzero _ hf hfb

private theorem fast_primaryClockTermGerm_isUnit (P : PrimaryCombination D) (i : Fin m)
    (hi : P.coefficient i ≠ 0) : IsUnit (fastPrimaryClockTermGerm P i) := by
  apply IsUnit.mul
  · exact fast_ordinaryGermAt_constant_isUnit _ (Complex.ofReal_ne_zero.mpr hi)
  · exact fast_ordinaryGermAt_expBackground_isUnit i

private theorem fast_primaryClock_hahn_lowest {r : ℕ}
    (primary : Fin r → PrimaryCombination D) (j : Fin r) :
    (formalClock D (ClockExpression.primary (primary := primary) j)).toHahnSeries.orderTop =
        exponentOfCoordinates m (-(F.coefficient (fastPrimaryLead (primary j)))) ∧
      IsUnit ((formalClock D (ClockExpression.primary (primary := primary) j)).toHahnSeries.leadingCoeff) := by
  let P := primary j
  let i₀ := fastPrimaryLead P
  let g : Hilbert16.Retest.FlagExponent m := exponentOfCoordinates m (-(F.coefficient i₀))
  let q : FlagArray m n b := formalClock D (ClockExpression.primary (primary := primary) j)
  have hlead := fastPrimaryLead_spec P
  have hcoeff := fast_primaryClock_leading_coeff primary j
  have haUnit := fast_primaryClockTermGerm_isUnit P i₀ (ne_of_gt hlead.1)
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
    exact fast_primaryClock_support_lower primary j e he
  have horder' : q.toHahnSeries.order = g := by
    apply WithTop.coe_inj.mp
    calc
      (q.toHahnSeries.order : WithTop (Hilbert16.Retest.FlagExponent m)) =
          q.toHahnSeries.orderTop := HahnSeries.order_eq_orderTop_of_ne_zero hqne
      _ = (g : WithTop (Hilbert16.Retest.FlagExponent m)) := horder
  have hcoeffH : q.toHahnSeries.coeff g = fastPrimaryClockTermGerm P i₀ := by
    change q.coeff g = _
    simpa [q, P, i₀, g] using hcoeff
  have hleadingCoeff : q.toHahnSeries.leadingCoeff = fastPrimaryClockTermGerm P i₀ := by
    rw [HahnSeries.leadingCoeff_eq, horder']
    exact hcoeffH
  constructor
  · exact horder
  · rw [hleadingCoeff]
    exact haUnit

private theorem fast_primaryClock_inverse_lower
    {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
    (A : PrimitiveFlagMap (.mixed S C) D) (j : Fin 2) {r : Fin A.primaryCount}
    (hr : A.clockExpression j = .primary r) :
    ∀ e ∈ Function.support
        (Ring.inverse (formalClock D (A.clockExpression j))).coeff,
      exponentOfCoordinates m (F.coefficient (fastPrimaryLead (A.primary r))) ≤ e := by
  let q : FlagArray m n b := formalClock D (A.clockExpression j)
  let qH := q.toHahnSeries
  let v : FlagArray m n b := Ring.inverse q
  let vH := v.toHahnSeries
  have hqUnit : IsUnit q := by
    simpa [q, hr] using (primary_formalClock_unit A j hr).1
  have hmul : qH * vH = 1 := by
    have hmulA : q * v = 1 := Ring.mul_inverse_cancel q hqUnit
    have hmulH := congrArg Hilbert16.Retest.CoefficientArray.toHahnSeries hmulA
    simpa [qH, vH] using hmulH
  have hvne : vH ≠ 0 := by
    intro hvzero
    rw [hvzero, mul_zero] at hmul
    exact one_ne_zero hmul.symm
  have hlow := fast_primaryClock_hahn_lowest A.primary r
  have hqOrder : qH.orderTop = exponentOfCoordinates m (-(F.coefficient (fastPrimaryLead (A.primary r)))) := by
    simpa [q, qH, hr] using hlow.1
  have hqLeadUnit : IsUnit qH.leadingCoeff := by
    simpa [q, qH, hr] using hlow.2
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
  have heInvEq : eInv = -exponentOfCoordinates m (-(F.coefficient (fastPrimaryLead (A.primary r)))) := by
    have hsum :
        (exponentOfCoordinates m (-(F.coefficient (fastPrimaryLead (A.primary r))) : Space m) :
          WithTop (Hilbert16.Retest.FlagExponent m)) +
          (eInv : WithTop (Hilbert16.Retest.FlagExponent m)) = 0 := by
      simpa [hqOrder, heInvOrder] using hsumOrder
    apply WithTop.coe_inj.mp at hsum
    exact (eq_neg_iff_add_eq_zero).2 (by simpa [add_comm] using hsum)
  have hshift : -exponentOfCoordinates m (-(F.coefficient (fastPrimaryLead (A.primary r)))) =
      exponentOfCoordinates m (F.coefficient (fastPrimaryLead (A.primary r))) := by
    rw [fast_exponentOfCoordinates_neg]
    simp
  have heInvBase : eInv = exponentOfCoordinates m (F.coefficient (fastPrimaryLead (A.primary r))) :=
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

private noncomputable def fastClockRatio {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {C : MixedCertificate K S} (A : PrimitiveFlagMap (.mixed S C) D) : FlagArray m n b :=
  formalClock D (A.clockExpression 0) * Ring.inverse (formalClock D (A.clockExpression 1))

private theorem fast_clockRatio_positive {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {C : MixedCertificate K S} (reg : MixedRegime) (hreg : reg.order = .gt)
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg) :
    ArrayPositive (fastClockRatio A) := by
  obtain ⟨rL, rW, hrL, hrW, hnodes⟩ := fast_mixed_leads_order reg hreg A hA
  let iL := fastPrimaryLead (A.primary rL)
  let iW := fastPrimaryLead (A.primary rW)
  let gL : Hilbert16.Retest.FlagExponent m := exponentOfCoordinates m (-(F.coefficient iL))
  let gW : Hilbert16.Retest.FlagExponent m := exponentOfCoordinates m (F.coefficient iW)
  have hLcoeff := fastPrimaryLead_spec (A.primary rL)
  have hWcoeff := fastPrimaryLead_spec (A.primary rW)
  have hiLfree : iL ∉ Set.range F.freeNode :=
    (A.primary rL).primary_logs iL (ne_of_gt hLcoeff.1)
  have hiWfree : iW ∉ Set.range F.freeNode :=
    (A.primary rW).primary_logs iW (ne_of_gt hWcoeff.1)
  have hgap : 0 < exponentOfCoordinates m (F.coefficient iW - F.coefficient iL) :=
    fast_primary_scale_gap_positive D iW iL hnodes hiWfree hiLfree
  have hshift : gL + gW = exponentOfCoordinates m (F.coefficient iW - F.coefficient iL) := by
    dsimp [gL, gW]
    calc
      exponentOfCoordinates m (-(F.coefficient iL)) + exponentOfCoordinates m (F.coefficient iW) =
          exponentOfCoordinates m (-(F.coefficient iL) + F.coefficient iW) :=
            (fast_exponentOfCoordinates_add _ _).symm
      _ = exponentOfCoordinates m (F.coefficient iW - F.coefficient iL) := by
        congr 1
        ext i
        simp
        ring
  intro e he
  obtain ⟨eL, heL, eW, heW, rfl⟩ :=
    Hilbert16.Retest.CoefficientArray.support_mul_subset
      (formalClock D (A.clockExpression 0))
      (Ring.inverse (formalClock D (A.clockExpression 1))) he
  have heL' : gL ≤ eL := by
    have heL' := heL
    rw [hrL] at heL'
    simpa [gL, iL] using fast_primaryClock_support_lower A.primary rL eL heL'
  have heW' : gW ≤ eW := fast_primaryClock_inverse_lower A 1 hrW eW heW
  have htotal : gL + gW ≤ eL + eW := add_le_add heL' heW'
  exact lt_of_lt_of_le (by rw [hshift]; exact hgap) htotal

private theorem fastEndpointCharge_nonneg {S : MixedSpec} (h : S.damped = true)
    {tau : ℚ} (htau : fastEndpointCharge S tau) : 0 ≤ (tau : ℝ) := by
  rcases htau with ⟨mu, nu, hcharge⟩
  have hmu := fastChartCharges_nonneg S h mu
  have hnu := fastChartCharges_nonneg S h nu
  have hcharge' :
      ((mixedChartLeftCharge S mu + mixedChartRightCharge S nu : ℚ) : ℝ) = (tau : ℝ) := by
    exact_mod_cast hcharge
  rw [← hcharge']
  exact_mod_cast add_nonneg hmu.1 hnu.2

private def fastMainCoreExponent {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {C : MixedCertificate K S} (A : PrimitiveFlagMap (.mixed S C) D)
    (rL : Fin A.primaryCount) (tau : ℚ) (ell : ℕ) :
    Hilbert16.Retest.FlagExponent m :=
  exponentOfCoordinates m
    (((tau : ℝ) • (A.primary rL).coefficient) -
      (ell : ℝ) • F.coefficient (fastPrimaryLead (A.primary rL)))

private theorem fastMainCoreCoordinate {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {C : MixedCertificate K S} (A : PrimitiveFlagMap (.mixed S C) D)
    (rL : Fin A.primaryCount) (tau : ℚ) (ell : ℕ) :
    exponentCoordinates m (fastMainCoreExponent A rL tau ell)
        (fastPrimaryLead (A.primary rL)) =
      (tau : ℝ) * (A.primary rL).coefficient (fastPrimaryLead (A.primary rL)) := by
  simp [fastMainCoreExponent, exponentCoordinates_ofCoordinates, Pi.sub_apply,
    Pi.smul_apply, F.triangular]

private theorem fastMainCoreBefore {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {C : MixedCertificate K S} (A : PrimitiveFlagMap (.mixed S C) D)
    (rL : Fin A.primaryCount) (tau : ℚ) (ell : ℕ)
    {j : Fin m} (hj : j < fastPrimaryLead (A.primary rL)) :
    exponentCoordinates m (fastMainCoreExponent A rL tau ell) j = 0 := by
  have hcoeff := (fastPrimaryLead_spec (A.primary rL)).2 j hj
  have htri : F.coefficient (fastPrimaryLead (A.primary rL)) j = 0 :=
    F.triangular _ _ (le_of_lt hj)
  simp [fastMainCoreExponent, exponentCoordinates_ofCoordinates, Pi.sub_apply,
    Pi.smul_apply, hcoeff, htri]

private theorem fastMainCore_pos {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {C : MixedCertificate K S} (h : S.damped = true) (delta : ℝ) (hd : 0 < delta)
    (A : PrimitiveFlagMap (.mixed S C) D) (rL : Fin A.primaryCount)
    {tau : ℚ} (htau : fastEndpointCharge S tau)
    {ell : ℕ} (hell : delta * (ell : ℝ) ≤ (tau : ℝ))
    {e : Hilbert16.Retest.FlagExponent m}
    (he : e = fastMainCoreExponent A rL tau ell) (hne : e ≠ 0) : 0 < e := by
  have hτnonneg : 0 ≤ (tau : ℝ) := fastEndpointCharge_nonneg h htau
  have hτpos : 0 < (tau : ℝ) := by
    by_contra hτn
    have hτzero : (tau : ℝ) = 0 := le_antisymm (le_of_not_gt hτn) hτnonneg
    have hellzero : ell = 0 := by
      have hprod : delta * (ell : ℝ) = 0 := by rw [hτzero] at hell; nlinarith
      have hcast : (ell : ℝ) = 0 := (mul_eq_zero.mp hprod).resolve_left hd.ne'
      exact_mod_cast hcast
    apply hne
    rw [he]
    simp [fastMainCoreExponent, hellzero, hτzero, exponentOfCoordinates_zero]
  let i₀ := fastPrimaryLead (A.primary rL)
  have hhead : 0 < exponentCoordinates m (fastMainCoreExponent A rL tau ell) i₀ := by
    change 0 < exponentCoordinates m
      (exponentOfCoordinates m
        (((tau : ℝ) • (A.primary rL).coefficient) - (ell : ℝ) • F.coefficient i₀)) i₀
    rw [exponentCoordinates_ofCoordinates]
    simpa [Pi.sub_apply, Pi.smul_apply, F.triangular] using
      (mul_pos hτpos (fastPrimaryLead_spec (A.primary rL)).1)
  have hzero : ∀ j, j < i₀ →
      exponentCoordinates m (fastMainCoreExponent A rL tau ell) j = 0 := by
    intro j hj
    change exponentCoordinates m
      (exponentOfCoordinates m
        (((tau : ℝ) • (A.primary rL).coefficient) - (ell : ℝ) • F.coefficient i₀)) j = 0
    rw [exponentCoordinates_ofCoordinates]
    simp [Pi.sub_apply, Pi.smul_apply, (fastPrimaryLead_spec (A.primary rL)).2 j hj,
      F.triangular i₀ j (le_of_lt hj)]
  have hheadV : 0 <
      ((((tau : ℝ) • (A.primary rL).coefficient) - (ell : ℝ) • F.coefficient i₀) i₀) := by
    simpa [fastMainCoreExponent, exponentCoordinates_ofCoordinates] using hhead
  have hzeroV : ∀ j, j < i₀ →
      (((tau : ℝ) • (A.primary rL).coefficient) - (ell : ℝ) • F.coefficient i₀) j = 0 := by
    intro j hj
    simpa [fastMainCoreExponent, exponentCoordinates_ofCoordinates] using hzero j hj
  rw [he]
  exact fast_exponentOfCoordinates_pos_of_first_positive
    (((tau : ℝ) • (A.primary rL).coefficient) - (ell : ℝ) • F.coefficient i₀)
    i₀ hheadV hzeroV

private theorem fast_prefixLeftFinite_chargeSlices {α : Type*} :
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

private def fastCoreParams {S : MixedSpec} (delta : ℝ) : Set (ℚ × ℕ) :=
  {p | fastEndpointCharge S p.1 ∧ delta * (p.2 : ℝ) ≤ (p.1 : ℝ)}

private def fastCoreAll {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {C : MixedCertificate K S} (A : PrimitiveFlagMap (.mixed S C) D)
    (rL : Fin A.primaryCount) (delta : ℝ) : Set (Hilbert16.Retest.FlagExponent m) :=
  ⋃ p ∈ fastCoreParams (S := S) delta, {fastMainCoreExponent A rL p.1 p.2}

private theorem fast_coreAll_prefixLeftFinite {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {C : MixedCertificate K S} (h : S.damped = true) (delta : ℝ) (hd : 0 < delta)
    (A : PrimitiveFlagMap (.mixed S C) D) (rL : Fin A.primaryCount) :
    Hilbert16.Retest.PrefixLeftFinite (fastCoreAll A rL delta) := by
  let i₀ := fastPrimaryLead (A.primary rL)
  let c₀ := (A.primary rL).coefficient i₀
  let I := fastCoreParams (S := S) delta
  let head : ℚ × ℕ → ℝ := fun p => (p.1 : ℝ) * c₀
  let slices : (ℚ × ℕ) → Set (Hilbert16.Retest.FlagExponent m) :=
    fun p => {fastMainCoreExponent A rL p.1 p.2}
  have hc₀ : 0 < c₀ := fastPrimaryLead_spec (A.primary rL) |>.1
  have hSlice : ∀ p, p ∈ I → Hilbert16.Retest.PrefixLeftFinite (slices p) := by
    intro p hp
    exact Hilbert16.Retest.PrefixLeftFinite.of_finite (Set.finite_singleton _)
  have hCoord : ∀ p, p ∈ I → ∀ ν, ν ∈ slices p →
      (∀ j, j < i₀ → exponentCoordinates m ν j = 0) ∧
        exponentCoordinates m ν i₀ = head p := by
    intro p hp ν hν
    have hν' : ν = fastMainCoreExponent A rL p.1 p.2 :=
      Set.mem_singleton_iff.mp hν
    constructor
    · intro j hj
      rw [hν']
      exact fastMainCoreBefore A rL p.1 p.2 hj
    · rw [hν', fastMainCoreCoordinate]
  have hHeadFinite : ∀ M, {x : ℝ | x ≤ M ∧ ∃ p, p ∈ I ∧ head p = x}.Finite := by
    intro M
    have hTau := fastEndpointCharge_bounded_finite S h (M / c₀)
    refine (hTau.image (fun tau : ℚ => (tau : ℝ) * c₀)).subset ?_
    intro x hx
    rcases hx.2 with ⟨p, hp, hpx⟩
    have hpx' : (p.1 : ℝ) * c₀ = x := by simpa [head] using hpx
    have hTauBound : (p.1 : ℝ) ≤ M / c₀ := by
      apply (le_div_iff₀ hc₀).2
      rw [hpx']
      exact hx.1
    exact ⟨p.1, ⟨hp.1, hTauBound⟩, hpx⟩
  have hFiberFinite : ∀ x, {p : ℚ × ℕ | p ∈ I ∧ head p = x}.Finite := by
    intro x
    let K₀ : ℕ := Nat.ceil ((x / c₀) / delta)
    have hTau := fastEndpointCharge_bounded_finite S h (x / c₀)
    have hprod :
        ({tau : ℚ | fastEndpointCharge S tau ∧ (tau : ℝ) ≤ x / c₀} ×ˢ
          {ell : ℕ | ell ≤ K₀}).Finite :=
      hTau.prod (Set.finite_le_nat K₀)
    refine hprod.subset ?_
    intro p hp
    have hpI : p ∈ I := hp.1
    have hTauBound : (p.1 : ℝ) ≤ x / c₀ := by
      apply (le_div_iff₀ hc₀).2
      have hphead : (p.1 : ℝ) * c₀ = x := by simpa [head] using hp.2
      rw [hphead]
    have hEllReal : (p.2 : ℝ) ≤ (x / c₀) / delta := by
      apply (le_div_iff₀ hd).2
      simpa [mul_comm] using le_trans hpI.2 hTauBound
    have hEllNat : p.2 ≤ K₀ := by
      have hle : (p.2 : ℝ) ≤ (K₀ : ℝ) := hEllReal.trans (Nat.le_ceil _)
      exact_mod_cast hle
    exact ⟨⟨hpI.1, hTauBound⟩, by simpa [K₀] using hEllNat⟩
  have hPFL := fast_prefixLeftFinite_chargeSlices i₀ I head slices hSlice hCoord
      hHeadFinite hFiberFinite
  simpa [fastCoreAll, fastCoreParams, I, slices] using hPFL

private def fastCoreAlphabet {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {C : MixedCertificate K S} (A : PrimitiveFlagMap (.mixed S C) D)
    (rL : Fin A.primaryCount) (delta : ℝ) : Set (Hilbert16.Retest.FlagExponent m) :=
  fastCoreAll A rL delta \ {0}

private theorem fastCoreAlphabet_prefixLeftFinite {a : ℕ} {K : ScalarKernel a}
    {S : MixedSpec} {C : MixedCertificate K S} (h : S.damped = true) (delta : ℝ)
    (hd : 0 < delta) (A : PrimitiveFlagMap (.mixed S C) D) (rL : Fin A.primaryCount) :
    Hilbert16.Retest.PrefixLeftFinite (fastCoreAlphabet A rL delta) := by
  exact (fast_coreAll_prefixLeftFinite h delta hd A rL).mono Set.diff_subset

private theorem fastCoreAlphabet_positive {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {C : MixedCertificate K S} (h : S.damped = true) (delta : ℝ) (hd : 0 < delta)
    (A : PrimitiveFlagMap (.mixed S C) D) (rL : Fin A.primaryCount) :
    ∀ e ∈ fastCoreAlphabet A rL delta, 0 < e := by
  intro e he
  rcases (Set.mem_sdiff _).mp he with ⟨heCore, he0⟩
  rcases Set.mem_iUnion₂.mp heCore with ⟨p, hp, hpEq⟩
  have heEq : e = fastMainCoreExponent A rL p.1 p.2 :=
    Set.mem_singleton_iff.mp hpEq
  exact fastMainCore_pos h delta hd A rL hp.1 hp.2 heEq he0

private def fastWRateAll {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {C : MixedCertificate K S} (A : PrimitiveFlagMap (.mixed S C) D)
    (rW : Fin A.primaryCount) : Set (Hilbert16.Retest.FlagExponent m) :=
  Set.range fun n : ℕ => exponentOfCoordinates m ((n : ℝ) • (A.primary rW).coefficient)

private theorem fastWRateAll_prefixLeftFinite {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {C : MixedCertificate K S} (A : PrimitiveFlagMap (.mixed S C) D)
    (rW : Fin A.primaryCount) :
    Hilbert16.Retest.PrefixLeftFinite (fastWRateAll A rW) := by
  let i₀ := fastPrimaryLead (A.primary rW)
  let c₀ := (A.primary rW).coefficient i₀
  let I : Set ℕ := Set.univ
  let head : ℕ → ℝ := fun n => (n : ℝ) * c₀
  let slices : ℕ → Set (Hilbert16.Retest.FlagExponent m) := fun n =>
    {exponentOfCoordinates m ((n : ℝ) • (A.primary rW).coefficient)}
  have hc₀ : 0 < c₀ := fastPrimaryLead_spec (A.primary rW) |>.1
  have hSlice : ∀ n, n ∈ I → Hilbert16.Retest.PrefixLeftFinite (slices n) := by
    intro n hn
    exact Hilbert16.Retest.PrefixLeftFinite.of_finite (Set.finite_singleton _)
  have hCoord : ∀ n, n ∈ I → ∀ e, e ∈ slices n →
      (∀ j, j < i₀ → exponentCoordinates m e j = 0) ∧
        exponentCoordinates m e i₀ = head n := by
    intro n hn e he
    have heq := Set.mem_singleton_iff.mp he
    subst e
    constructor
    · intro j hj
      have hzero := (fastPrimaryLead_spec (A.primary rW)).2 j hj
      simp [exponentCoordinates_ofCoordinates, Pi.smul_apply, hzero]
    · simp [head, c₀, exponentCoordinates_ofCoordinates, Pi.smul_apply]
  have hHeadFinite : ∀ M, {x : ℝ | x ≤ M ∧ ∃ n, n ∈ I ∧ head n = x}.Finite := by
    intro M
    let N : ℕ := Nat.ceil (M / c₀)
    have hset :
        {x : ℝ | x ≤ M ∧ ∃ n, n ∈ I ∧ head n = x} ⊆
          Set.image (fun n : ℕ => (n : ℝ) * c₀) {n | n ≤ N} := by
      intro x hx
      rcases hx.2 with ⟨n, hn, hnx⟩
      have hnx' : (n : ℝ) * c₀ = x := by simpa [head] using hnx
      have hnreal : (n : ℝ) ≤ M / c₀ := by
        apply (le_div_iff₀ hc₀).2
        rw [hnx']
        exact hx.1
      have hnnat : n ≤ N := by
        have : (n : ℝ) ≤ (N : ℝ) := hnreal.trans (Nat.le_ceil _)
        exact_mod_cast this
      exact ⟨n, hnnat, by simpa [head] using hnx⟩
    exact ((Set.finite_le_nat N).image fun n : ℕ => (n : ℝ) * c₀).subset hset
  have hFiberFinite : ∀ x, {n : ℕ | n ∈ I ∧ head n = x}.Finite := by
    intro x
    by_cases hex : ∃ n, n ∈ I ∧ head n = x
    · obtain ⟨n₀, hn₀, h₀⟩ := hex
      refine (Set.finite_singleton n₀).subset ?_
      intro n hn
      apply Set.mem_singleton_iff.mpr
      have hmul : (n : ℝ) * c₀ = (n₀ : ℝ) * c₀ := by
        simpa [head] using hn.2.trans h₀.symm
      have hcast : (n : ℝ) = (n₀ : ℝ) := (mul_left_inj' hc₀.ne').mp hmul
      exact_mod_cast hcast
    · have hempty : {n : ℕ | n ∈ I ∧ head n = x} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro n hn
        exact hex ⟨n, hn.1, hn.2⟩
      rw [hempty]
      exact Set.finite_empty
  have hPFL := fast_prefixLeftFinite_chargeSlices i₀ I head slices hSlice hCoord
      hHeadFinite hFiberFinite
  simpa [fastWRateAll, I, slices] using hPFL

private theorem fastWRateAll_positive {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {C : MixedCertificate K S} (A : PrimitiveFlagMap (.mixed S C) D)
    (rW : Fin A.primaryCount) :
    ∀ e ∈ fastWRateAll A rW \ {0}, 0 < e := by
  intro e he
  rcases (Set.mem_sdiff _).mp he with ⟨heRange, he0⟩
  rcases heRange with ⟨n, rfl⟩
  have hn : n ≠ 0 := by
    intro hn
    subst n
    exact he0 (by simp [exponentOfCoordinates_zero])
  let i₀ := fastPrimaryLead (A.primary rW)
  have hhead : 0 < ((n : ℝ) • (A.primary rW).coefficient) i₀ :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) (fastPrimaryLead_spec _ |>.1)
  have hzero : ∀ j, j < i₀ → ((n : ℝ) • (A.primary rW).coefficient) j = 0 := by
    intro j hj
    simp [Pi.smul_apply, (fastPrimaryLead_spec (A.primary rW)).2 j hj]
  exact fast_exponentOfCoordinates_pos_of_first_positive
    ((n : ℝ) • (A.primary rW).coefficient) i₀ hhead hzero

private theorem fast_support_pow_subset_closure {x : FlagArray m n b} {E : Set (Hilbert16.Retest.FlagExponent m)}
    (hx : Function.support x.coeff ⊆ (AddSubmonoid.closure E : Set (Hilbert16.Retest.FlagExponent m))) :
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

private theorem fast_monomial_pow (g : Hilbert16.Retest.FlagExponent m) (q : ℕ) :
    (Hilbert16.Retest.CoefficientArray.monomial g : FlagArray m n b) ^ q =
      Hilbert16.Retest.CoefficientArray.monomial (q • g) := by
  induction q with
  | zero => simp [Hilbert16.Retest.CoefficientArray.monomial_zero]
  | succ q ih =>
      rw [pow_succ, ih, Hilbert16.Retest.CoefficientArray.monomial_mul]
      simp [succ_nsmul, add_comm]

private theorem fast_monomial_shift_cancel (g : Hilbert16.Retest.FlagExponent m)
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

private theorem fast_power_shifted_support {x y : FlagArray m n b}
    {E : Set (Hilbert16.Retest.FlagExponent m)}
    (g : Hilbert16.Retest.FlagExponent m)
    (hfactor : x = Hilbert16.Retest.CoefficientArray.monomial g * y)
    (hy : Function.support y.coeff ⊆
      (AddSubmonoid.closure E : Set (Hilbert16.Retest.FlagExponent m))) (q : ℕ) :
    Function.support (x ^ q).coeff ⊆
      ({q • g} : Set (Hilbert16.Retest.FlagExponent m)) +
        (AddSubmonoid.closure E : Set (Hilbert16.Retest.FlagExponent m)) := by
  intro e he
  rw [hfactor, mul_pow, fast_monomial_pow] at he
  obtain ⟨e₁, he₁, e₂, he₂, hsum⟩ :=
    Hilbert16.Retest.CoefficientArray.support_mul_subset _ _ he
  have he₁' : e₁ = q • g := by
    have hsingle := Hilbert16.Retest.CoefficientArray.support_single_subset
      (q • g) (1 : ComplexOrdinaryGerm b) he₁
    exact Set.mem_singleton_iff.mp hsingle
  refine ⟨q • g, Set.mem_singleton _, e₂, fast_support_pow_subset_closure hy q he₂, ?_⟩
  rw [← he₁']
  exact hsum

private def fastClockCorrection (g : Hilbert16.Retest.FlagExponent m)
    (x : FlagArray m n b) : FlagArray m n b :=
  Hilbert16.Retest.CoefficientArray.monomial (-g) * x

private def fastCorrectionAlphabet (g : Hilbert16.Retest.FlagExponent m)
    (x : FlagArray m n b) : Set (Hilbert16.Retest.FlagExponent m) :=
  Function.support (fastClockCorrection g x).coeff \ {0}

private theorem fast_shifted_support_nonneg {x : FlagArray m n b}
    {g : Hilbert16.Retest.FlagExponent m}
    (hfloor : ∀ e ∈ Function.support x.coeff, g ≤ e) :
    ∀ e ∈ Function.support (fastClockCorrection g x).coeff, 0 ≤ e := by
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

private theorem fast_clockCorrection_data (g : Hilbert16.Retest.FlagExponent m)
    (x : FlagArray m n b)
    (hfloor : ∀ e ∈ Function.support x.coeff, g ≤ e) :
    Hilbert16.Retest.PrefixLeftFinite (fastCorrectionAlphabet g x) ∧
      (∀ e ∈ fastCorrectionAlphabet g x, 0 < e) ∧
      Function.support (fastClockCorrection g x).coeff ⊆
        (AddSubmonoid.closure (fastCorrectionAlphabet g x) :
          Set (Hilbert16.Retest.FlagExponent m)) := by
  let E := fastCorrectionAlphabet g x
  have hPF : Hilbert16.Retest.PrefixLeftFinite E :=
    (fastClockCorrection g x).prefixLeftFinite.mono Set.diff_subset
  have hpos : ∀ e ∈ E, 0 < e := by
    intro e he
    have hn := fast_shifted_support_nonneg hfloor e he.1
    exact lt_of_le_of_ne hn (Ne.symm he.2)
  have hclosure :
      Function.support (fastClockCorrection g x).coeff ⊆
        (AddSubmonoid.closure E : Set (Hilbert16.Retest.FlagExponent m)) := by
    intro e he
    by_cases he0 : e = 0
    · subst e
      exact AddSubmonoid.zero_mem _
    · exact AddSubmonoid.subset_closure ⟨he, he0⟩
  exact ⟨hPF, hpos, hclosure⟩

private theorem fast_formalDecayRate_eq_single {r : ℕ}
    {primary : Fin r → PrimaryCombination D} (i : Fin r) (rho : ℝ) :
    formalDecayRate D (ClockExpression.primary (primary := primary) i) rho =
      Hilbert16.Retest.CoefficientArray.single
        (exponentOfCoordinates m (rho • (primary i).coefficient))
        (ordinaryGermAt b
          (fun t => (Real.exp (-(rho * (primary i).ordinary.value t)) : ℂ))) := by
  change Hilbert16.Retest.CoefficientArray.monomial
      (exponentOfCoordinates m (rho • (primary i).coefficient)) *
        Hilbert16.Retest.CoefficientArray.constantHom m _
          (ordinaryGermAt b
            (fun t => (Real.exp (-(rho * (primary i).ordinary.value t)) : ℂ))) = _
  exact (Hilbert16.Retest.CoefficientArray.single_eq_monomial_mul_constant _ _).symm

private theorem fast_formalDecayRate_support {r : ℕ}
    {primary : Fin r → PrimaryCombination D} (i : Fin r) (rho : ℝ) :
    Function.support (formalDecayRate D (ClockExpression.primary (primary := primary) i) rho).coeff ⊆
      {exponentOfCoordinates m (rho • (primary i).coefficient)} := by
  rw [fast_formalDecayRate_eq_single]
  exact Hilbert16.Retest.CoefficientArray.support_single_subset _ _

theorem fast_mixedMonomialArray_eq {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {C : MixedCertificate K S}
    (A : PrimitiveFlagMap (.mixed S C) D) (t : MixedFastRecipeIndex)
    (lcut wcut : ℕ) :
    mixedMonomialArray A (fastShiftedRecipeMonomial t lcut wcut) =
      (formalDecayRate D (A.clockExpression 0) (t.2.1 : ℝ) *
        formalDecayRate D (A.clockExpression 1) (t.1 : ℝ)) *
        (formalClock D (A.clockExpression 0) ^ (t.2.2.1 + t.2.2.2 - lcut) *
          Ring.inverse (formalClock D (A.clockExpression 1)) ^ (t.2.2.2 + wcut)) := by
  simp [mixedMonomialArray, fastShiftedRecipeMonomial]
  ac_rfl

private def fastClockBaseExponent {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {C : MixedCertificate K S} (A : PrimitiveFlagMap (.mixed S C) D)
    (rL rW : Fin A.primaryCount) (gL gW : Hilbert16.Retest.FlagExponent m)
    (t : MixedFastRecipeIndex) (lcut wcut : ℕ) : Hilbert16.Retest.FlagExponent m :=
  exponentOfCoordinates m ((t.2.1 : ℝ) • (A.primary rL).coefficient) +
    exponentOfCoordinates m ((t.1 : ℝ) • (A.primary rW).coefficient) +
      (t.2.2.1 + t.2.2.2 - lcut) • gL + (t.2.2.2 + wcut) • gW

private theorem fast_mixedTerm_support_base {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {C : MixedCertificate K S} (A : PrimitiveFlagMap (.mixed S C) D)
    (rL rW : Fin A.primaryCount) (hrL : A.clockExpression 0 = .primary rL)
    (hrW : A.clockExpression 1 = .primary rW)
    (gL gW : Hilbert16.Retest.FlagExponent m) (t : MixedFastRecipeIndex)
    (lcut wcut : ℕ)
    (E_L E_W : Set (Hilbert16.Retest.FlagExponent m))
    (hLfactor : formalClock D (A.clockExpression 0) =
      Hilbert16.Retest.CoefficientArray.monomial gL *
        fastClockCorrection gL (formalClock D (A.clockExpression 0)))
    (hWfactor : Ring.inverse (formalClock D (A.clockExpression 1)) =
      Hilbert16.Retest.CoefficientArray.monomial gW *
        fastClockCorrection gW (Ring.inverse (formalClock D (A.clockExpression 1))))
    (hLcorr : Function.support
        (fastClockCorrection gL (formalClock D (A.clockExpression 0))).coeff ⊆
          (AddSubmonoid.closure E_L : Set (Hilbert16.Retest.FlagExponent m)))
    (hWcorr : Function.support
        (fastClockCorrection gW (Ring.inverse (formalClock D (A.clockExpression 1)))).coeff ⊆
          (AddSubmonoid.closure E_W : Set (Hilbert16.Retest.FlagExponent m))) :
    ∀ e ∈ Function.support (mixedMonomialArray A
        (fastShiftedRecipeMonomial t lcut wcut)).coeff,
      ∃ h ∈ (AddSubmonoid.closure (E_L ∪ E_W) : Set (Hilbert16.Retest.FlagExponent m)),
        e = fastClockBaseExponent A rL rW gL gW t lcut wcut + h := by
  let s := t.2.2.1 + t.2.2.2 - lcut
  let u := t.2.2.2 + wcut
  let dL := formalDecayRate D (A.clockExpression 0) (t.2.1 : ℝ)
  let dW := formalDecayRate D (A.clockExpression 1) (t.1 : ℝ)
  let LP := formalClock D (A.clockExpression 0) ^ s
  let WP := Ring.inverse (formalClock D (A.clockExpression 1)) ^ u
  let rLexp := exponentOfCoordinates m ((t.2.1 : ℝ) • (A.primary rL).coefficient)
  let rWexp := exponentOfCoordinates m ((t.1 : ℝ) • (A.primary rW).coefficient)
  have hdecayL : Function.support dL.coeff ⊆ {rLexp} := by
    dsimp [dL, rLexp]
    rw [hrL]
    exact fast_formalDecayRate_support rL (t.2.1 : ℝ)
  have hdecayW : Function.support dW.coeff ⊆ {rWexp} := by
    dsimp [dW, rWexp]
    rw [hrW]
    exact fast_formalDecayRate_support rW (t.1 : ℝ)
  have hLP : Function.support LP.coeff ⊆
      ({s • gL} : Set (Hilbert16.Retest.FlagExponent m)) +
        (AddSubmonoid.closure E_L : Set (Hilbert16.Retest.FlagExponent m)) := by
    dsimp [LP, s]
    exact fast_power_shifted_support gL hLfactor hLcorr _
  have hWP : Function.support WP.coeff ⊆
      ({u • gW} : Set (Hilbert16.Retest.FlagExponent m)) +
        (AddSubmonoid.closure E_W : Set (Hilbert16.Retest.FlagExponent m)) := by
    dsimp [WP, u]
    exact fast_power_shifted_support gW hWfactor hWcorr _
  intro e he
  have harray := fast_mixedMonomialArray_eq A t lcut wcut
  rw [harray] at he
  obtain ⟨eD, heD, eP, heP, hsum⟩ :=
    Hilbert16.Retest.CoefficientArray.support_mul_subset (dL * dW) (LP * WP) he
  change eD + eP = e at hsum
  obtain ⟨eτ, heτ, em, hem, hrate⟩ :=
    Hilbert16.Retest.CoefficientArray.support_mul_subset dL dW heD
  change eτ + em = eD at hrate
  have heτ' : eτ = rLexp := Set.mem_singleton_iff.mp (hdecayL heτ)
  have hem' : em = rWexp := Set.mem_singleton_iff.mp (hdecayW hem)
  obtain ⟨eLP, heLP, eWP, heWP, hclock⟩ :=
    Hilbert16.Retest.CoefficientArray.support_mul_subset LP WP heP
  change eLP + eWP = eP at hclock
  obtain ⟨sL, hsL, cL, hcL, hLPsum⟩ := hLP heLP
  have hsL' : sL = s • gL := Set.mem_singleton_iff.mp hsL
  change sL + cL = eLP at hLPsum
  obtain ⟨uW, huW, cW, hcW, hWPsum⟩ := hWP heWP
  have huW' : uW = u • gW := Set.mem_singleton_iff.mp huW
  change uW + cW = eWP at hWPsum
  have hcL' : cL ∈ (AddSubmonoid.closure (E_L ∪ E_W) : Set _) :=
    AddSubmonoid.closure_mono Set.subset_union_left hcL
  have hcW' : cW ∈ (AddSubmonoid.closure (E_L ∪ E_W) : Set _) :=
    AddSubmonoid.closure_mono Set.subset_union_right hcW
  refine ⟨cL + cW, AddSubmonoid.add_mem _ hcL' hcW', ?_⟩
  calc
    e = eD + eP := hsum.symm
    _ = (eτ + em) + (eLP + eWP) := by rw [← hrate, ← hclock]
    _ = (rLexp + rWexp + s • gL + u • gW) + (cL + cW) := by
      rw [← hLPsum, ← hWPsum, heτ', hem', hsL', huW']
      ac_rfl
    _ = fastClockBaseExponent A rL rW gL gW t lcut wcut + (cL + cW) := by
      simp [fastClockBaseExponent, s, u, rLexp, rWexp]

private theorem fast_clockBase_goodCut {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {C : MixedCertificate K S} (A : PrimitiveFlagMap (.mixed S C) D)
    (rL rW : Fin A.primaryCount) (gL gW : Hilbert16.Retest.FlagExponent m)
    (hgL : gL = exponentOfCoordinates m (-(F.coefficient (fastPrimaryLead (A.primary rL)))) )
    (t : MixedFastRecipeIndex) (lcut wcut : ℕ)
    (hcut : lcut ≤ t.2.2.1 + t.2.2.2) :
    fastClockBaseExponent A rL rW gL gW t lcut wcut =
      fastMainCoreExponent A rL t.2.1 t.2.2.1 +
        exponentOfCoordinates m ((t.1 : ℝ) • (A.primary rW).coefficient) +
        t.2.2.2 • (gL + gW) + (-(lcut • gL) + wcut • gW) := by
  let s := t.2.2.1 + t.2.2.2 - lcut
  let u := t.2.2.2 + wcut
  have hsadd : s + lcut = t.2.2.1 + t.2.2.2 := by
    dsimp [s]
    exact Nat.sub_add_cancel hcut
  have hLpow : s • gL = t.2.2.1 • gL + t.2.2.2 • gL - lcut • gL := by
    calc
      s • gL = (s • gL + lcut • gL) - lcut • gL := by abel
      _ = (s + lcut) • gL - lcut • gL := by rw [add_nsmul]
      _ = (t.2.2.1 + t.2.2.2) • gL - lcut • gL := by rw [hsadd]
      _ = t.2.2.1 • gL + t.2.2.2 • gL - lcut • gL := by rw [add_nsmul]
  have hWpow : u • gW = t.2.2.2 • gW + wcut • gW := by
    dsimp [u]
    rw [add_nsmul]
  have hcore : fastMainCoreExponent A rL t.2.1 t.2.2.1 =
      exponentOfCoordinates m ((t.2.1 : ℝ) • (A.primary rL).coefficient) +
        t.2.2.1 • gL := by
    rw [fastMainCoreExponent, fast_exponentOfCoordinates_sub,
      fast_exponentOfCoordinates_nat_smul]
    rw [hgL, fast_exponentOfCoordinates_neg]
    simp [sub_eq_add_neg]
  calc
    fastClockBaseExponent A rL rW gL gW t lcut wcut =
        exponentOfCoordinates m ((t.2.1 : ℝ) • (A.primary rL).coefficient) +
          exponentOfCoordinates m ((t.1 : ℝ) • (A.primary rW).coefficient) +
            (s • gL + u • gW) := by
              simp [fastClockBaseExponent, s, u]
              abel
    _ = fastMainCoreExponent A rL t.2.1 t.2.2.1 +
          exponentOfCoordinates m ((t.1 : ℝ) • (A.primary rW).coefficient) +
            t.2.2.2 • (gL + gW) + (-(lcut • gL) + wcut • gW) := by
          rw [hLpow, hWpow, hcore, nsmul_add]
          abel

private theorem fast_clockBase_badCut {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {C : MixedCertificate K S} (A : PrimitiveFlagMap (.mixed S C) D)
    (rL rW : Fin A.primaryCount) (gL gW : Hilbert16.Retest.FlagExponent m)
    (t : MixedFastRecipeIndex) (lcut wcut : ℕ)
    (hbad : t.2.2.1 + t.2.2.2 < lcut) :
    fastClockBaseExponent A rL rW gL gW t lcut wcut =
      exponentOfCoordinates m ((t.2.1 : ℝ) • (A.primary rL).coefficient) +
        exponentOfCoordinates m ((t.1 : ℝ) • (A.primary rW).coefficient) +
        (t.2.2.2 + wcut) • gW := by
  have hs : t.2.2.1 + t.2.2.2 - lcut = 0 :=
    Nat.sub_eq_zero_of_le hbad.le
  simp [fastClockBaseExponent, hs]

private theorem fast_finite_pairSum_fiber {I J : Type*}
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
    hP.biUnion (fun ab hab => hfiber ab)
  refine hUnion.subset ?_
  intro p hp
  have hab : (f p.1, g p.2) ∈ P := by
    refine ⟨hf p.1, hg p.2, ?_⟩
    exact hp
  exact Set.mem_iUnion₂.mpr ⟨(f p.1, g p.2), hab, ⟨rfl, rfl⟩⟩

private theorem fast_coreParameter_fiber_finite {a : ℕ} {K : ScalarKernel a}
    {S : MixedSpec} {C : MixedCertificate K S} (h : S.damped = true)
    (delta : ℝ) (hd : 0 < delta) (A : PrimitiveFlagMap (.mixed S C) D)
    (rL : Fin A.primaryCount) (x : Hilbert16.Retest.FlagExponent m) :
    {p : {p : ℚ × ℕ // p ∈ fastCoreParams (S := S) delta} |
      fastMainCoreExponent A rL p.1.1 p.1.2 = x}.Finite := by
  let i₀ := fastPrimaryLead (A.primary rL)
  let c₀ := (A.primary rL).coefficient i₀
  let M : ℝ := exponentCoordinates m x i₀ / c₀
  let N : ℕ := Nat.ceil (M / delta)
  have hc₀ : 0 < c₀ := fastPrimaryLead_spec (A.primary rL) |>.1
  have hTau : {tau : ℚ | fastEndpointCharge S tau ∧ (tau : ℝ) ≤ M}.Finite :=
    fastEndpointCharge_bounded_finite S h M
  have hRaw :
      ({tau : ℚ | fastEndpointCharge S tau ∧ (tau : ℝ) ≤ M} ×ˢ
        {ell : ℕ | ell ≤ N}).Finite := hTau.prod (Set.finite_le_nat N)
  have hPre :
      {p : {p : ℚ × ℕ // p ∈ fastCoreParams (S := S) delta} | p.1 ∈
        ({tau : ℚ | fastEndpointCharge S tau ∧ (tau : ℝ) ≤ M} ×ˢ
          {ell : ℕ | ell ≤ N})}.Finite :=
    hRaw.preimage Subtype.val_injective.injOn
  refine hPre.subset ?_
  intro p hp
  have hcoord := congrArg (fun z => exponentCoordinates m z i₀) hp
  rw [fastMainCoreCoordinate] at hcoord
  have hTauBound : (p.1.1 : ℝ) ≤ M := by
    apply (le_div_iff₀ hc₀).2
    simpa [M] using hcoord.le
  have hEllReal : (p.1.2 : ℝ) ≤ M / delta := by
    apply (le_div_iff₀ hd).2
    have hbal := p.2.2.trans hTauBound
    simpa [mul_comm] using hbal
  have hEllNat : p.1.2 ≤ N := by
    have hle : (p.1.2 : ℝ) ≤ (N : ℝ) := hEllReal.trans (Nat.le_ceil _)
    exact_mod_cast hle
  change p.1.1 ∈ {tau : ℚ | fastEndpointCharge S tau ∧ (tau : ℝ) ≤ M} ∧
    p.1.2 ∈ {ell : ℕ | ell ≤ N}
  exact ⟨⟨p.2.1, hTauBound⟩, hEllNat⟩

private theorem fast_wRate_fiber_finite {a : ℕ} {K : ScalarKernel a}
    {S : MixedSpec} {C : MixedCertificate K S}
    (A : PrimitiveFlagMap (.mixed S C) D) (rW : Fin A.primaryCount)
    (x : Hilbert16.Retest.FlagExponent m) :
    {q : ℕ | exponentOfCoordinates m ((q : ℝ) • (A.primary rW).coefficient) = x}.Finite := by
  let i₀ := fastPrimaryLead (A.primary rW)
  let c₀ := (A.primary rW).coefficient i₀
  have hc₀ : 0 < c₀ := fastPrimaryLead_spec (A.primary rW) |>.1
  by_cases hex : ∃ q : ℕ,
      exponentOfCoordinates m ((q : ℝ) • (A.primary rW).coefficient) = x
  · obtain ⟨q₀, hq₀⟩ := hex
    have hset : {q : ℕ |
        exponentOfCoordinates m ((q : ℝ) • (A.primary rW).coefficient) = x} = {q₀} := by
      ext q
      constructor
      · intro hq
        apply Set.mem_singleton_iff.mpr
        have hEq := hq.trans hq₀.symm
        have hcoord := congrArg (fun z => exponentCoordinates m z i₀) hEq
        simp only [exponentCoordinates_ofCoordinates, Pi.smul_apply] at hcoord
        have hcast : (q : ℝ) = (q₀ : ℝ) :=
          (mul_left_inj' hc₀.ne').mp hcoord
        exact_mod_cast hcast
      · intro hq
        have : q = q₀ := Set.mem_singleton_iff.mp hq
        subst q
        exact hq₀
    rw [hset]
    exact Set.finite_singleton _
  · have hempty : {q : ℕ |
        exponentOfCoordinates m ((q : ℝ) • (A.primary rW).coefficient) = x} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro q hq
      exact hex ⟨q, hq⟩
    rw [hempty]
    exact Set.finite_empty

private theorem fast_ratioRay_fiber_finite
    (r : Hilbert16.Retest.FlagExponent m) (hr : 0 < r)
    (x : Hilbert16.Retest.FlagExponent m) :
    {q : ℕ | q • r = x}.Finite := by
  have hmono : StrictMono (fun q : ℕ => q • r) := nsmul_left_strictMono hr
  have hf := (Set.finite_singleton x).preimage hmono.injective.injOn
  have hset : (fun q : ℕ => q • r) ⁻¹' ({x} : Set _) =
      {q : ℕ | q • r = x} := by
    ext q
    simp
  rw [← hset]
  exact hf

private theorem fast_finite_tripleSum_fiber {I J L : Type*}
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
    exact fast_finite_pairSum_fiber hA.isPWO hB.isPWO f g hf hg hfi hgj x
  exact fast_finite_pairSum_fiber (hA.add hB).isPWO hC.isPWO fg h
    hfg hh hfgfiber hhl z

private theorem fast_finite_quadSum_fiber {I J L M : Type*}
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
    exact fast_finite_tripleSum_fiber hA hB hC f g h hf hg hh hfi hgj hhl x
  exact fast_finite_pairSum_fiber ((hA.add hB).add hC).isPWO hE.isPWO
    fgh k hfgh hk hfghFiber hkm z

private theorem fast_mixedFastRecipeNumbering_injective :
    Function.Injective mixedFastRecipeNumbering := by
  dsimp [mixedFastRecipeNumbering]
  exact (Countable.exists_injective_nat MixedFastRecipeIndex).choose_spec

private theorem fast_goodParameter_fiber_finite {a : ℕ} {K : ScalarKernel a}
    {S : MixedSpec} {C : MixedCertificate K S} (h : S.damped = true)
    (delta : ℝ) (hd : 0 < delta) (A : PrimitiveFlagMap (.mixed S C) D)
    (rL rW : Fin A.primaryCount) (ratio : Hilbert16.Retest.FlagExponent m)
    (hratio : 0 < ratio) (correction : Set (Hilbert16.Retest.FlagExponent m))
    (hCorrection : Hilbert16.Retest.PrefixLeftFinite
      (AddSubmonoid.closure correction : Set (Hilbert16.Retest.FlagExponent m)))
    (lcut : ℕ) (z : Hilbert16.Retest.FlagExponent m) :
    {p : MixedFastRecipeIndex × Hilbert16.Retest.FlagExponent m |
      fastRecipeIndexAllowed S delta p.1 ∧
        lcut ≤ p.1.2.2.1 + p.1.2.2.2 ∧
        p.2 ∈ AddSubmonoid.closure correction ∧
        fastMainCoreExponent A rL p.1.2.1 p.1.2.2.1 +
          exponentOfCoordinates m ((p.1.1 : ℝ) • (A.primary rW).coefficient) +
          p.1.2.2.2 • ratio + p.2 = z}.Finite := by
  let CoreParam := {x : ℚ × ℕ // x ∈ fastCoreParams (S := S) delta}
  let CorrParam := {x : Hilbert16.Retest.FlagExponent m //
    x ∈ (AddSubmonoid.closure correction : Set (Hilbert16.Retest.FlagExponent m))}
  let f : CoreParam → Hilbert16.Retest.FlagExponent m :=
    fun x => fastMainCoreExponent A rL x.1.1 x.1.2
  let g : ℕ → Hilbert16.Retest.FlagExponent m :=
    fun q => exponentOfCoordinates m ((q : ℝ) • (A.primary rW).coefficient)
  let k : ℕ → Hilbert16.Retest.FlagExponent m := fun q => q • ratio
  let v : CorrParam → Hilbert16.Retest.FlagExponent m := fun x => x.1
  have hCorePFL : Hilbert16.Retest.PrefixLeftFinite (fastCoreAll A rL delta) :=
    fast_coreAll_prefixLeftFinite h delta hd A rL
  have hRatePFL : Hilbert16.Retest.PrefixLeftFinite (fastWRateAll A rW) :=
    fastWRateAll_prefixLeftFinite A rW
  have hRatioPFL : Hilbert16.Retest.PrefixLeftFinite
      (AddSubmonoid.closure ({ratio} : Set (Hilbert16.Retest.FlagExponent m)) :
        Set (Hilbert16.Retest.FlagExponent m)) := by
    exact (Hilbert16.Retest.PrefixLeftFinite.of_finite (Set.finite_singleton ratio))
      |>.addSubmonoid_closure (by
        intro e he
        have heq : e = ratio := Set.mem_singleton_iff.mp he
        rw [heq]
        exact hratio)
  have hf : ∀ x : CoreParam, f x ∈ fastCoreAll A rL delta := by
    intro x
    exact Set.mem_iUnion₂.mpr ⟨x.1, x.2, Set.mem_singleton _⟩
  have hg : ∀ q : ℕ, g q ∈ fastWRateAll A rW := fun q => ⟨q, rfl⟩
  have hk : ∀ q : ℕ, k q ∈
      (AddSubmonoid.closure ({ratio} : Set (Hilbert16.Retest.FlagExponent m)) : Set _) := by
    intro q
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (by simp)) _
  have hv : ∀ x : CorrParam, v x ∈
      (AddSubmonoid.closure correction : Set (Hilbert16.Retest.FlagExponent m)) :=
    fun x => x.2
  have hFibF : ∀ x, {p : CoreParam | f p = x}.Finite := by
    intro x
    exact fast_coreParameter_fiber_finite h delta hd A rL x
  have hFibG : ∀ x, {q : ℕ | g q = x}.Finite := by
    intro x
    exact fast_wRate_fiber_finite A rW x
  have hFibK : ∀ x, {q : ℕ | k q = x}.Finite := by
    intro x
    exact fast_ratioRay_fiber_finite ratio hratio x
  have hFibV : ∀ x, {q : CorrParam | v q = x}.Finite := by
    intro x
    have hset : {q : CorrParam | v q = x} = Subtype.val ⁻¹' ({x} : Set _) := by
      ext q
      rfl
    rw [hset]
    exact (Set.finite_singleton x).preimage Subtype.val_injective.injOn
  let QuadFiber := {p : ((CoreParam × ℕ) × ℕ) × CorrParam |
    f p.1.1.1 + g p.1.1.2 + k p.1.2 + v p.2 = z}
  have hQuad : QuadFiber.Finite := by
    exact fast_finite_quadSum_fiber hCorePFL hRatePFL hRatioPFL hCorrection
      f g k v hf hg hk hv hFibF hFibG hFibK hFibV z
  let GoodT := {t : MixedFastRecipeIndex //
    fastRecipeIndexAllowed S delta t ∧ lcut ≤ t.2.2.1 + t.2.2.2}
  let GoodPairs := {x : GoodT × CorrParam //
    f ⟨(x.1.1.2.1, x.1.1.2.2.1), by
      simpa [fastRecipeIndexAllowed, fastCoreParams] using x.1.2.1⟩ +
      g x.1.1.1 + k x.1.1.2.2.2 + v x.2 = z}
  let encode : GoodPairs → ((CoreParam × ℕ) × ℕ) × CorrParam := fun x =>
    (((⟨(x.1.1.1.2.1, x.1.1.1.2.2.1), by
          simpa [fastRecipeIndexAllowed, fastCoreParams] using x.1.1.2.1⟩,
        x.1.1.1.1), x.1.1.1.2.2.2), x.1.2)
  let decode : ((CoreParam × ℕ) × ℕ) × CorrParam → MixedFastRecipeIndex ×
      Hilbert16.Retest.FlagExponent m := fun x =>
    ((x.1.1.2, x.1.1.1.1.1, x.1.1.1.1.2, x.1.2), x.2.1)
  have hdecode : ∀ x : GoodPairs, decode (encode x) = (x.1.1.1, x.1.2.1) := by
    intro x
    rfl
  have hencode : Function.Injective encode := by
    intro x y hxy
    have hraw := congrArg decode hxy
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst hraw)
    · exact Subtype.ext (congrArg Prod.snd hraw)
  have hEncoded : ∀ x : GoodPairs, encode x ∈ QuadFiber := by
    intro x
    change f ⟨(x.1.1.1.2.1, x.1.1.1.2.2.1), _⟩ +
      g x.1.1.1.1 + k x.1.1.1.2.2.2 + v x.1.2 = z
    exact x.2
  have hPreimage : (encode ⁻¹' QuadFiber).Finite := hQuad.preimage hencode.injOn
  have hGoodPairsFinite : (Set.univ : Set GoodPairs).Finite := by
    apply hPreimage.subset
    intro x hx
    exact hEncoded x
  let projectGood : GoodPairs → MixedFastRecipeIndex × Hilbert16.Retest.FlagExponent m :=
    fun x => (x.1.1.1, x.1.2.1)
  have hGoodRaw :
      {p : MixedFastRecipeIndex × Hilbert16.Retest.FlagExponent m |
        fastRecipeIndexAllowed S delta p.1 ∧
          lcut ≤ p.1.2.2.1 + p.1.2.2.2 ∧
          p.2 ∈ AddSubmonoid.closure correction ∧
          fastMainCoreExponent A rL p.1.2.1 p.1.2.2.1 +
            exponentOfCoordinates m ((p.1.1 : ℝ) • (A.primary rW).coefficient) +
          p.1.2.2.2 • ratio + p.2 = z} =
      projectGood '' (Set.univ : Set GoodPairs) := by
    ext p
    constructor
    · intro hp
      let raw : GoodT × CorrParam :=
        (⟨p.1, ⟨hp.1, hp.2.1⟩⟩, ⟨p.2, hp.2.2.1⟩)
      have hraw : f ⟨(p.1.2.1, p.1.2.2.1), by
          simpa [fastRecipeIndexAllowed, fastCoreParams] using hp.1⟩ +
          g p.1.1 + k p.1.2.2.2 + v raw.2 = z := by
        simpa [raw, f, g, k, v] using hp.2.2.2
      refine ⟨⟨raw, hraw⟩, Set.mem_univ _, ?_⟩
      rfl
    · rintro ⟨x, -, rfl⟩
      change fastRecipeIndexAllowed S delta x.1.1.1 ∧
        lcut ≤ x.1.1.1.2.2.1 + x.1.1.1.2.2.2 ∧
        x.1.2.1 ∈ AddSubmonoid.closure correction ∧
        fastMainCoreExponent A rL x.1.1.1.2.1 x.1.1.1.2.2.1 +
          exponentOfCoordinates m ((x.1.1.1.1 : ℝ) • (A.primary rW).coefficient) +
          x.1.1.1.2.2.2 • ratio + x.1.2.1 = z
      refine ⟨x.1.1.2.1, x.1.1.2.2, x.1.2.2, ?_⟩
      simpa [GoodPairs, f, g, k, v] using x.2
  rw [hGoodRaw]
  exact hGoodPairsFinite.image projectGood

private theorem fast_badParameter_section_fiber_finite {a : ℕ} {K : ScalarKernel a}
    {S : MixedSpec} {C : MixedCertificate K S} (h : S.damped = true)
    (delta : ℝ) (hd : 0 < delta) (A : PrimitiveFlagMap (.mixed S C) D)
    (rL rW : Fin A.primaryCount) (correction : Set (Hilbert16.Retest.FlagExponent m))
    (hCorrection : Hilbert16.Retest.PrefixLeftFinite
      (AddSubmonoid.closure correction : Set (Hilbert16.Retest.FlagExponent m)))
    (ell q : ℕ) (z : Hilbert16.Retest.FlagExponent m) :
    {p : MixedFastRecipeIndex × Hilbert16.Retest.FlagExponent m |
      fastRecipeIndexAllowed S delta p.1 ∧ p.1.2.2.1 = ell ∧ p.1.2.2.2 = q ∧
        p.2 ∈ AddSubmonoid.closure correction ∧
        fastMainCoreExponent A rL p.1.2.1 0 +
          exponentOfCoordinates m ((p.1.1 : ℝ) • (A.primary rW).coefficient) + p.2 = z}.Finite := by
  let CoreParam := {x : ℚ × ℕ // x ∈ fastCoreParams (S := S) delta}
  let CorrParam := {x : Hilbert16.Retest.FlagExponent m //
    x ∈ (AddSubmonoid.closure correction : Set (Hilbert16.Retest.FlagExponent m))}
  let f : CoreParam → Hilbert16.Retest.FlagExponent m :=
    fun x => fastMainCoreExponent A rL x.1.1 x.1.2
  let g : ℕ → Hilbert16.Retest.FlagExponent m :=
    fun p => exponentOfCoordinates m ((p : ℝ) • (A.primary rW).coefficient)
  let v : CorrParam → Hilbert16.Retest.FlagExponent m := fun x => x.1
  have hCorePFL : Hilbert16.Retest.PrefixLeftFinite (fastCoreAll A rL delta) :=
    fast_coreAll_prefixLeftFinite h delta hd A rL
  have hRatePFL : Hilbert16.Retest.PrefixLeftFinite (fastWRateAll A rW) :=
    fastWRateAll_prefixLeftFinite A rW
  have hf : ∀ x : CoreParam, f x ∈ fastCoreAll A rL delta := by
    intro x
    exact Set.mem_iUnion₂.mpr ⟨x.1, x.2, Set.mem_singleton _⟩
  have hg : ∀ p : ℕ, g p ∈ fastWRateAll A rW := fun p => ⟨p, rfl⟩
  have hv : ∀ x : CorrParam, v x ∈
      (AddSubmonoid.closure correction : Set (Hilbert16.Retest.FlagExponent m)) :=
    fun x => x.2
  have hFibF : ∀ x, {p : CoreParam | f p = x}.Finite := by
    intro x
    exact fast_coreParameter_fiber_finite h delta hd A rL x
  have hFibG : ∀ x, {p : ℕ | g p = x}.Finite := by
    intro x
    exact fast_wRate_fiber_finite A rW x
  have hFibV : ∀ x, {p : CorrParam | v p = x}.Finite := by
    intro x
    have hset : {p : CorrParam | v p = x} = Subtype.val ⁻¹' ({x} : Set _) := by
      ext p
      rfl
    rw [hset]
    exact (Set.finite_singleton x).preimage Subtype.val_injective.injOn
  let TriFiber := {p : (CoreParam × ℕ) × CorrParam |
    f p.1.1 + g p.1.2 + v p.2 = z}
  have hTri : TriFiber.Finite := by
    exact fast_finite_tripleSum_fiber hCorePFL hRatePFL hCorrection
      f g v hf hg hv hFibF hFibG hFibV z
  let BadT := {t : MixedFastRecipeIndex //
    fastRecipeIndexAllowed S delta t ∧ t.2.2.1 = ell ∧ t.2.2.2 = q}
  let BadPairs := {x : BadT × CorrParam //
    f ⟨(x.1.1.2.1, 0), by
      have hτ := fastEndpointCharge_nonneg h x.1.2.1.1
      refine ⟨x.1.2.1.1, ?_⟩
      simp only [Nat.cast_zero, mul_zero]
      exact hτ⟩ + g x.1.1.1 + v x.2 = z}
  let encode : BadPairs → (CoreParam × ℕ) × CorrParam := fun x =>
    ((⟨(x.1.1.1.2.1, 0), by
        have hτ := fastEndpointCharge_nonneg h x.1.1.2.1.1
        refine ⟨x.1.1.2.1.1, ?_⟩
        simp only [Nat.cast_zero, mul_zero]
        exact hτ⟩, x.1.1.1.1), x.1.2)
  let decode : (CoreParam × ℕ) × CorrParam →
      MixedFastRecipeIndex × Hilbert16.Retest.FlagExponent m := fun x =>
    ((x.1.2, x.1.1.1.1, ell, q), x.2.1)
  have hdecode : ∀ x : BadPairs, decode (encode x) = (x.1.1.1, x.1.2.1) := by
    intro x
    have hell : x.1.1.1.2.2.1 = ell := x.1.1.2.2.1
    have hq : x.1.1.1.2.2.2 = q := x.1.1.2.2.2
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · apply Prod.ext
        · rfl
        · apply Prod.ext
          · exact hell.symm
          · exact hq.symm
    · rfl
  have hencode : Function.Injective encode := by
    intro x y hxy
    have hraw := congrArg decode hxy
    rw [hdecode x, hdecode y] at hraw
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst hraw)
    · exact Subtype.ext (congrArg Prod.snd hraw)
  have hEncoded : ∀ x : BadPairs, encode x ∈ TriFiber := by
    intro x
    change f ⟨(x.1.1.1.2.1, 0), _⟩ + g x.1.1.1.1 + v x.1.2 = z
    exact x.2
  have hPreimage : (encode ⁻¹' TriFiber).Finite := hTri.preimage hencode.injOn
  have hBadPairsFinite : (Set.univ : Set BadPairs).Finite := by
    apply hPreimage.subset
    intro x hx
    exact hEncoded x
  let projectBad : BadPairs → MixedFastRecipeIndex × Hilbert16.Retest.FlagExponent m :=
    fun x => (x.1.1.1, x.1.2.1)
  have hBadRaw :
      {p : MixedFastRecipeIndex × Hilbert16.Retest.FlagExponent m |
        fastRecipeIndexAllowed S delta p.1 ∧ p.1.2.2.1 = ell ∧ p.1.2.2.2 = q ∧
          p.2 ∈ AddSubmonoid.closure correction ∧
          fastMainCoreExponent A rL p.1.2.1 0 +
            exponentOfCoordinates m ((p.1.1 : ℝ) • (A.primary rW).coefficient) + p.2 = z} =
      projectBad '' (Set.univ : Set BadPairs) := by
    ext p
    constructor
    · intro hp
      let raw : BadT × CorrParam :=
        (⟨p.1, ⟨hp.1, hp.2.1, hp.2.2.1⟩⟩, ⟨p.2, hp.2.2.2.1⟩)
      have hraw : f ⟨(p.1.2.1, 0), by
          have hτ := fastEndpointCharge_nonneg h hp.1.1
          exact ⟨hp.1.1, by simp only [Nat.cast_zero, mul_zero]; exact hτ⟩⟩ +
          g p.1.1 + v raw.2 = z := by
        simpa [raw, f, g, v] using hp.2.2.2.2
      refine ⟨⟨raw, hraw⟩, Set.mem_univ _, ?_⟩
      rfl
    · rintro ⟨x, -, rfl⟩
      change fastRecipeIndexAllowed S delta x.1.1.1 ∧
        x.1.1.1.2.2.1 = ell ∧ x.1.1.1.2.2.2 = q ∧
        x.1.2.1 ∈ AddSubmonoid.closure correction ∧
        fastMainCoreExponent A rL x.1.1.1.2.1 0 +
          exponentOfCoordinates m ((x.1.1.1.1 : ℝ) • (A.primary rW).coefficient) +
          x.1.2.1 = z
      refine ⟨x.1.1.2.1, x.1.1.2.2.1, x.1.1.2.2.2, x.1.2.2, ?_⟩
      simpa [BadPairs, f, g, v] using x.2
  rw [hBadRaw]
  exact hBadPairsFinite.image projectBad

private def fastGoodBaseEnvelope {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {C : MixedCertificate K S} (A : PrimitiveFlagMap (.mixed S C) D)
    (rL : Fin A.primaryCount) (delta : ℝ) (rW : Fin A.primaryCount)
    (ratio : Hilbert16.Retest.FlagExponent m)
    (correction : Set (Hilbert16.Retest.FlagExponent m)) :
    Set (Hilbert16.Retest.FlagExponent m) :=
  (fastCoreAll A rL delta + fastWRateAll A rW) +
    ((AddSubmonoid.closure ({ratio} : Set (Hilbert16.Retest.FlagExponent m)) : Set _) +
      (AddSubmonoid.closure correction : Set _))

private def fastBadBaseEnvelope {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {C : MixedCertificate K S} (A : PrimitiveFlagMap (.mixed S C) D)
    (rL : Fin A.primaryCount) (delta : ℝ) (rW : Fin A.primaryCount)
    (correction : Set (Hilbert16.Retest.FlagExponent m)) :
    Set (Hilbert16.Retest.FlagExponent m) :=
  (fastCoreAll A rL delta + fastWRateAll A rW) +
    (AddSubmonoid.closure correction : Set _)

private theorem fast_mixedTerm_support_envelope {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {C : MixedCertificate K S} (h : S.damped = true) (delta : ℝ) (hd : 0 < delta)
    (A : PrimitiveFlagMap (.mixed S C) D) (rL rW : Fin A.primaryCount)
    (hrL : A.clockExpression 0 = .primary rL) (hrW : A.clockExpression 1 = .primary rW)
    (t : MixedFastRecipeIndex) (lcut wcut : ℕ)
    (ht : fastRecipeIndexAllowed S delta t)
    (gL gW : Hilbert16.Retest.FlagExponent m)
    (hgL : gL = exponentOfCoordinates m (-(F.coefficient (fastPrimaryLead (A.primary rL)))))
    (hgW : gW = exponentOfCoordinates m (F.coefficient (fastPrimaryLead (A.primary rW))))
    (ratio : Hilbert16.Retest.FlagExponent m) (hratio : ratio = gL + gW)
    (correction : Set (Hilbert16.Retest.FlagExponent m))
    (hLfactor : formalClock D (A.clockExpression 0) =
      Hilbert16.Retest.CoefficientArray.monomial gL *
        fastClockCorrection gL (formalClock D (A.clockExpression 0)))
    (hWfactor : Ring.inverse (formalClock D (A.clockExpression 1)) =
      Hilbert16.Retest.CoefficientArray.monomial gW *
        fastClockCorrection gW (Ring.inverse (formalClock D (A.clockExpression 1))))
    (hLcorr : Function.support
        (fastClockCorrection gL (formalClock D (A.clockExpression 0))).coeff ⊆
          (AddSubmonoid.closure correction : Set _))
    (hWcorr : Function.support
        (fastClockCorrection gW (Ring.inverse (formalClock D (A.clockExpression 1)))).coeff ⊆
          (AddSubmonoid.closure correction : Set _)) :
    Function.support (mixedMonomialArray A (fastShiftedRecipeMonomial t lcut wcut)).coeff ⊆
      ({-(lcut • gL) + wcut • gW} : Set (Hilbert16.Retest.FlagExponent m)) +
          fastGoodBaseEnvelope A rL delta rW ratio correction ∪
        ⋃ q ∈ {q : ℕ | q < lcut},
          ({(q + wcut) • gW} : Set (Hilbert16.Retest.FlagExponent m)) +
            fastBadBaseEnvelope A rL delta rW correction := by
  intro e he
  obtain ⟨c, hc, hebase⟩ := fast_mixedTerm_support_base A rL rW hrL hrW
    gL gW t lcut wcut correction correction hLfactor hWfactor hLcorr hWcorr e he
  have hcorr : c ∈ (AddSubmonoid.closure correction : Set _) := by
    simpa [Set.union_self] using hc
  by_cases hcut : lcut ≤ t.2.2.1 + t.2.2.2
  · let core := fastMainCoreExponent A rL t.2.1 t.2.2.1
    let wrate := exponentOfCoordinates m ((t.1 : ℝ) • (A.primary rW).coefficient)
    let qrate := t.2.2.2 • ratio
    have hcore : core ∈ fastCoreAll A rL delta := by
      refine Set.mem_iUnion₂.mpr ⟨(t.2.1, t.2.2.1), ?_, Set.mem_singleton _⟩
      exact ht
    have hwrate : wrate ∈ fastWRateAll A rW := ⟨t.1, rfl⟩
    have hqrate : qrate ∈ AddSubmonoid.closure ({ratio} : Set _) := by
      exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (by simp)) _
    have hgood :
        core + wrate + qrate + c ∈ fastGoodBaseEnvelope A rL delta rW ratio correction := by
      refine ⟨core + wrate, ⟨core, hcore, wrate, hwrate, rfl⟩,
        qrate + c, ⟨qrate, hqrate, c, hcorr, rfl⟩, ?_⟩
      abel
    have hbase := fast_clockBase_goodCut A rL rW gL gW hgL t lcut wcut hcut
    have hrepr : e = (-(lcut • gL) + wcut • gW) + (core + wrate + qrate + c) := by
      calc
        e = fastClockBaseExponent A rL rW gL gW t lcut wcut + c := hebase
        _ = (fastMainCoreExponent A rL t.2.1 t.2.2.1 +
              exponentOfCoordinates m ((t.1 : ℝ) • (A.primary rW).coefficient) +
              t.2.2.2 • (gL + gW) + (-(lcut • gL) + wcut • gW)) + c :=
                congrArg (fun z => z + c) hbase
        _ = (-(lcut • gL) + wcut • gW) + (core + wrate + qrate + c) := by
          dsimp [core, wrate, qrate]
          rw [hratio]
          abel
    have hgoodExp : e ∈
        ({-(lcut • gL) + wcut • gW} : Set _) +
          fastGoodBaseEnvelope A rL delta rW ratio correction := by
      exact ⟨-(lcut • gL) + wcut • gW, Set.mem_singleton _,
        core + wrate + qrate + c, hgood, hrepr.symm⟩
    exact Set.mem_union_left _ hgoodExp
  · let core := fastMainCoreExponent A rL t.2.1 0
    let wrate := exponentOfCoordinates m ((t.1 : ℝ) • (A.primary rW).coefficient)
    let qshift := (t.2.2.2 + wcut) • gW
    have hcore : core ∈ fastCoreAll A rL delta := by
      have hτ : 0 ≤ (t.2.1 : ℝ) := fastEndpointCharge_nonneg h ht.1
      have hp : (t.2.1, 0) ∈ fastCoreParams (S := S) delta := by
        refine ⟨ht.1, ?_⟩
        simp only [Nat.cast_zero, mul_zero]
        exact hτ
      exact Set.mem_iUnion₂.mpr ⟨(t.2.1, 0), hp, Set.mem_singleton _⟩
    have hwrate : wrate ∈ fastWRateAll A rW := ⟨t.1, rfl⟩
    have hbad :
        core + wrate + c ∈ fastBadBaseEnvelope A rL delta rW correction := by
      refine ⟨core + wrate, ⟨core, hcore, wrate, hwrate, rfl⟩, c, hcorr, rfl⟩
    have hcoreEq : core = exponentOfCoordinates m ((t.2.1 : ℝ) • (A.primary rL).coefficient) := by
      simp [core, fastMainCoreExponent, exponentOfCoordinates_zero]
    have hbase := fast_clockBase_badCut A rL rW gL gW t lcut wcut (Nat.not_le.mp hcut)
    have hrepr : e = qshift + (core + wrate + c) := by
      calc
        e = fastClockBaseExponent A rL rW gL gW t lcut wcut + c := hebase
        _ = (exponentOfCoordinates m ((t.2.1 : ℝ) • (A.primary rL).coefficient) +
              exponentOfCoordinates m ((t.1 : ℝ) • (A.primary rW).coefficient) +
              (t.2.2.2 + wcut) • gW) + c := congrArg (fun z => z + c) hbase
        _ = qshift + (core + wrate + c) := by
          rw [← hcoreEq]
          dsimp [wrate, qshift]
          abel
    have hq : t.2.2.2 < lcut := by omega
    have hshiftMem : qshift ∈ ({(t.2.2.2 + wcut) • gW} : Set _) := Set.mem_singleton _
    exact Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨t.2.2.2, hq,
      ⟨qshift, hshiftMem, core + wrate + c, hbad, hrepr.symm⟩⟩)

/-- The shifted fast monomial families are summable before their analytic coefficients are inserted.
Source: `08-mixed.tex:1166–1183,1368–1379`. -/
theorem fastFormalFamily_summable (h : S.damped = true) (delta : ℝ) (hd : 0 < delta)
    (reg : MixedRegime) (hreg : reg.order = .gt) (A : PrimitiveFlagMap (.mixed S C) D)
    (hA : mixedRegime A = reg) (lcut wcut : ℕ) :
    FlagFamilySummable (fastFormalFamily delta A lcut wcut) := by
  classical
  obtain ⟨rL, rW, hrL, hrW, hnodes⟩ := fast_mixed_leads_order reg hreg A hA
  let iL := fastPrimaryLead (A.primary rL)
  let iW := fastPrimaryLead (A.primary rW)
  let gL : Hilbert16.Retest.FlagExponent m :=
    exponentOfCoordinates m (-(F.coefficient iL))
  let gW : Hilbert16.Retest.FlagExponent m :=
    exponentOfCoordinates m (F.coefficient iW)
  let ratio : Hilbert16.Retest.FlagExponent m := gL + gW
  have hgL : gL = exponentOfCoordinates m (-(F.coefficient (fastPrimaryLead (A.primary rL)))) := rfl
  have hgW : gW = exponentOfCoordinates m (F.coefficient (fastPrimaryLead (A.primary rW))) := rfl
  have hgap : 0 < exponentOfCoordinates m (F.coefficient iW - F.coefficient iL) := by
    have hiW := fastPrimaryLead_spec (A.primary rW)
    have hiL := fastPrimaryLead_spec (A.primary rL)
    exact fast_primary_scale_gap_positive D iW iL hnodes
      ((A.primary rW).primary_logs iW (ne_of_gt hiW.1))
      ((A.primary rL).primary_logs iL (ne_of_gt hiL.1))
  have hratio : ratio = exponentOfCoordinates m (F.coefficient iW - F.coefficient iL) := by
    dsimp [ratio, gL, gW]
    calc
      exponentOfCoordinates m (-(F.coefficient iL)) +
          exponentOfCoordinates m (F.coefficient iW) =
          exponentOfCoordinates m (-(F.coefficient iL) + F.coefficient iW) :=
            (fast_exponentOfCoordinates_add _ _).symm
      _ = exponentOfCoordinates m (F.coefficient iW - F.coefficient iL) := by
        congr 1
        ext i
        simp
        ring
  have hratioPos : 0 < ratio := by rw [hratio]; exact hgap
  let qL := formalClock D (A.clockExpression 0)
  let qWInv := Ring.inverse (formalClock D (A.clockExpression 1))
  have hLfloor : ∀ e ∈ Function.support qL.coeff, gL ≤ e := by
    intro e he
    dsimp [qL] at he
    rw [hrL] at he
    simpa [gL, iL] using fast_primaryClock_support_lower A.primary rL e he
  have hWfloor : ∀ e ∈ Function.support qWInv.coeff, gW ≤ e := by
    intro e he
    dsimp [qWInv] at he
    simpa [gW, iW] using fast_primaryClock_inverse_lower A 1 hrW e he
  let E_L := fastCorrectionAlphabet gL qL
  let E_W := fastCorrectionAlphabet gW qWInv
  let correction := E_L ∪ E_W
  have hLdata := fast_clockCorrection_data gL qL hLfloor
  have hWdata := fast_clockCorrection_data gW qWInv hWfloor
  have hLfactor : qL = Hilbert16.Retest.CoefficientArray.monomial gL *
      fastClockCorrection gL qL := by
    simpa [fastClockCorrection] using (fast_monomial_shift_cancel gL qL).symm
  have hWfactor : qWInv = Hilbert16.Retest.CoefficientArray.monomial gW *
      fastClockCorrection gW qWInv := by
    simpa [fastClockCorrection] using (fast_monomial_shift_cancel gW qWInv).symm
  have hLcorr : Function.support (fastClockCorrection gL qL).coeff ⊆
      (AddSubmonoid.closure correction : Set _) := by
    intro e he
    exact AddSubmonoid.closure_mono Set.subset_union_left (hLdata.2.2 he)
  have hWcorr : Function.support (fastClockCorrection gW qWInv).coeff ⊆
      (AddSubmonoid.closure correction : Set _) := by
    intro e he
    exact AddSubmonoid.closure_mono Set.subset_union_right (hWdata.2.2 he)
  have hCorrectionPFL : Hilbert16.Retest.PrefixLeftFinite
      (AddSubmonoid.closure correction : Set (Hilbert16.Retest.FlagExponent m)) := by
    have hEpos : ∀ e ∈ correction, 0 < e := by
      intro e he
      change e ∈ E_L ∪ E_W at he
      rcases he with hEL | hEW
      · exact hLdata.2.1 e hEL
      · exact hWdata.2.1 e hEW
    have hClosure := Hilbert16.Retest.PrefixLeftFinite.addSubmonoid_closure
      (hLdata.1.union hWdata.1) hEpos
    simpa [correction, E_L, E_W] using hClosure
  have hRatioPFL : Hilbert16.Retest.PrefixLeftFinite
      (AddSubmonoid.closure ({ratio} : Set (Hilbert16.Retest.FlagExponent m)) :
        Set (Hilbert16.Retest.FlagExponent m)) := by
    apply (Hilbert16.Retest.PrefixLeftFinite.of_finite (Set.finite_singleton ratio))
      |>.addSubmonoid_closure
    intro e he
    have her : e = ratio := Set.mem_singleton_iff.mp he
    rw [her]
    exact hratioPos
  have hCorePFL : Hilbert16.Retest.PrefixLeftFinite (fastCoreAll A rL delta) :=
    fast_coreAll_prefixLeftFinite h delta hd A rL
  have hWRatePFL : Hilbert16.Retest.PrefixLeftFinite (fastWRateAll A rW) :=
    fastWRateAll_prefixLeftFinite A rW
  have hGoodPFL : Hilbert16.Retest.PrefixLeftFinite
      (fastGoodBaseEnvelope A rL delta rW ratio correction) := by
    unfold fastGoodBaseEnvelope
    exact (hCorePFL.add hWRatePFL).add (hRatioPFL.add hCorrectionPFL)
  have hBadPFL : Hilbert16.Retest.PrefixLeftFinite
      (fastBadBaseEnvelope A rL delta rW correction) := by
    unfold fastBadBaseEnvelope
    exact (hCorePFL.add hWRatePFL).add hCorrectionPFL
  let badQ : Set ℕ := {q | q < lcut}
  have hBadUnionPFL : Hilbert16.Retest.PrefixLeftFinite
      (⋃ q ∈ badQ, ({(q + wcut) • gW} : Set _) +
        fastBadBaseEnvelope A rL delta rW correction) := by
    apply Hilbert16.Retest.PrefixLeftFinite.biUnion (Set.finite_lt_nat lcut)
    intro q hq
    exact (Hilbert16.Retest.PrefixLeftFinite.of_finite (Set.finite_singleton _)).add hBadPFL
  let fixedShift := -(lcut • gL) + wcut • gW
  have hEnvelopePFL : Hilbert16.Retest.PrefixLeftFinite
      (({fixedShift} : Set _) + fastGoodBaseEnvelope A rL delta rW ratio correction ∪
        ⋃ q ∈ badQ, ({(q + wcut) • gW} : Set _) +
          fastBadBaseEnvelope A rL delta rW correction) := by
    apply (Hilbert16.Retest.PrefixLeftFinite.of_finite
      (Set.finite_singleton fixedShift)).add hGoodPFL |>.union hBadUnionPFL
  have hSupportSubset :
      (⋃ p, Function.support (fastFormalFamily delta A lcut wcut p).coeff) ⊆
        ({fixedShift} : Set _) + fastGoodBaseEnvelope A rL delta rW ratio correction ∪
          ⋃ q ∈ badQ, ({(q + wcut) • gW} : Set _) +
            fastBadBaseEnvelope A rL delta rW correction := by
    intro e he
    rcases Set.mem_iUnion.mp he with ⟨p, hp⟩
    change (fastFormalFamily delta A lcut wcut p).coeff e ≠ 0 at hp
    by_cases hex : ∃ t, mixedFastRecipeNumbering t = p ∧ fastRecipeIndexAllowed S delta t
    · have hp' : (mixedMonomialArray A
          (fastShiftedRecipeMonomial hex.choose lcut wcut)).coeff e ≠ 0 := by
        simpa [fastFormalFamily, hex] using hp
      apply fast_mixedTerm_support_envelope h delta hd A rL rW hrL hrW
        hex.choose lcut wcut hex.choose_spec.2 gL gW hgL hgW ratio rfl correction
        hLfactor hWfactor hLcorr hWcorr
      exact Function.mem_support.mpr hp'
    · simp [fastFormalFamily, hex] at hp
  have hSupportPFL : Hilbert16.Retest.PrefixLeftFinite
      (⋃ p, Function.support (fastFormalFamily delta A lcut wcut p).coeff) :=
    hEnvelopePFL.mono hSupportSubset
  have hIndexFiber : ∀ e, {p | (fastFormalFamily delta A lcut wcut p).coeff e ≠ 0}.Finite := by
    intro e
    let GoodRaw : Set (MixedFastRecipeIndex × Hilbert16.Retest.FlagExponent m) :=
      {p | fastRecipeIndexAllowed S delta p.1 ∧
        lcut ≤ p.1.2.2.1 + p.1.2.2.2 ∧
        p.2 ∈ AddSubmonoid.closure correction ∧
        fastMainCoreExponent A rL p.1.2.1 p.1.2.2.1 +
          exponentOfCoordinates m ((p.1.1 : ℝ) • (A.primary rW).coefficient) +
          p.1.2.2.2 • ratio + p.2 = e - fixedShift}
    have hGoodRawFinite := fast_goodParameter_fiber_finite h delta hd A rL rW
      ratio hratioPos correction hCorrectionPFL lcut (e - fixedShift)
    let GoodParams : Set MixedFastRecipeIndex := Prod.fst '' GoodRaw
    have hGoodParamsFinite : GoodParams.Finite := by
      exact hGoodRawFinite.image Prod.fst
    let BadRaw : ℕ → ℕ → Set (MixedFastRecipeIndex × Hilbert16.Retest.FlagExponent m) :=
      fun ell q => {p | fastRecipeIndexAllowed S delta p.1 ∧
        p.1.2.2.1 = ell ∧ p.1.2.2.2 = q ∧
        p.2 ∈ AddSubmonoid.closure correction ∧
        fastMainCoreExponent A rL p.1.2.1 0 +
          exponentOfCoordinates m ((p.1.1 : ℝ) • (A.primary rW).coefficient) + p.2 =
            e - ((q + wcut) • gW)}
    let BadParams : Set MixedFastRecipeIndex :=
      ⋃ ell ∈ badQ, ⋃ q ∈ badQ, Prod.fst '' BadRaw ell q
    have hBadParamsFinite : BadParams.Finite := by
      dsimp [BadParams]
      apply (Set.finite_lt_nat lcut).biUnion
      intro ell hell
      apply (Set.finite_lt_nat lcut).biUnion
      intro q hq
      exact (fast_badParameter_section_fiber_finite h delta hd A rL rW
        correction hCorrectionPFL ell q (e - ((q + wcut) • gW))).image Prod.fst
    have hParamsFinite : (GoodParams ∪ BadParams).Finite :=
      hGoodParamsFinite.union hBadParamsFinite
    refine (hParamsFinite.image mixedFastRecipeNumbering).subset ?_
    intro p hp
    change (fastFormalFamily delta A lcut wcut p).coeff e ≠ 0 at hp
    by_cases hx : ∃ t, mixedFastRecipeNumbering t = p ∧ fastRecipeIndexAllowed S delta t
    · obtain ⟨t, hnum, ht⟩ := hx
      have hterm : (mixedMonomialArray A
          (fastShiftedRecipeMonomial t lcut wcut)).coeff e ≠ 0 := by
        let hEx : ∃ t, mixedFastRecipeNumbering t = p ∧ fastRecipeIndexAllowed S delta t :=
          ⟨t, hnum, ht⟩
        have hp' := hp
        rw [fastFormalFamily, dif_pos hEx] at hp'
        have hchoose : hEx.choose = t := by
          apply fast_mixedFastRecipeNumbering_injective
          exact hEx.choose_spec.1.trans hnum.symm
        rw [hchoose] at hp'
        exact hp'
      obtain ⟨c, hc, hebase⟩ := fast_mixedTerm_support_base A rL rW hrL hrW
        gL gW t lcut wcut E_L E_W hLfactor hWfactor hLdata.2.2 hWdata.2.2 e
        (Function.mem_support.mpr hterm)
      by_cases hcut : lcut ≤ t.2.2.1 + t.2.2.2
      · have hbase := fast_clockBase_goodCut A rL rW gL gW hgL t lcut wcut hcut
        have hsum : fastMainCoreExponent A rL t.2.1 t.2.2.1 +
            exponentOfCoordinates m ((t.1 : ℝ) • (A.primary rW).coefficient) +
            t.2.2.2 • ratio + c = e - fixedShift := by
          rw [hebase, hbase]
          simp only [ratio]
          dsimp [fixedShift]
          abel
        have hgood : (t, c) ∈ GoodRaw := ⟨ht, hcut, hc, hsum⟩
        have hmem : t ∈ GoodParams := ⟨(t, c), hgood, rfl⟩
        exact ⟨t, Or.inl hmem, hnum⟩
      · have hbase := fast_clockBase_badCut A rL rW gL gW t lcut wcut
          (Nat.not_le.mp hcut)
        have hcoreEq : fastMainCoreExponent A rL t.2.1 0 =
            exponentOfCoordinates m ((t.2.1 : ℝ) • (A.primary rL).coefficient) := by
          simp [fastMainCoreExponent]
        have hsum : fastMainCoreExponent A rL t.2.1 0 +
            exponentOfCoordinates m ((t.1 : ℝ) • (A.primary rW).coefficient) + c =
              e - ((t.2.2.2 + wcut) • gW) := by
          rw [hebase, hbase, hcoreEq]
          abel
        have hell : t.2.2.1 < lcut := by omega
        have hq : t.2.2.2 < lcut := by omega
        have hbad : (t, c) ∈ BadRaw t.2.2.1 t.2.2.2 :=
          ⟨ht, rfl, rfl, hc, hsum⟩
        have hmem : t ∈ BadParams := by
          dsimp [BadParams]
          exact Set.mem_iUnion₂.mpr ⟨t.2.2.1, hell,
            Set.mem_iUnion₂.mpr ⟨t.2.2.2, hq,
              ⟨(t, c), hbad, rfl⟩⟩⟩
        exact ⟨t, Or.inr hmem, hnum⟩
    · simp [fastFormalFamily, hx] at hp
  exact ⟨hSupportPFL, hIndexFiber⟩

end Hilbert16.MixedLayers
