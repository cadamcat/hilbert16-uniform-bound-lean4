import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorGerm
/-!
# The formal primary clock is a unit with positive inverse
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem exponentOfCoordinates_add (x y : Space m) :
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

private theorem exponentOfCoordinates_neg (x : Space m) :
    exponentOfCoordinates m (-x) = -exponentOfCoordinates m x := by
  have hsum : exponentOfCoordinates m (-x) + exponentOfCoordinates m x = 0 := by
    rw [← exponentOfCoordinates_add]
    simp [exponentOfCoordinates_zero]
  exact (eq_neg_iff_add_eq_zero).2 hsum

private theorem exponentOfCoordinates_sub (x y : Space m) :
    exponentOfCoordinates m (x - y) =
      exponentOfCoordinates m x - exponentOfCoordinates m y := by
  rw [sub_eq_add_neg, exponentOfCoordinates_add, exponentOfCoordinates_neg, sub_eq_add_neg]

private theorem exponentCoordinates_neg (ν : Hilbert16.Retest.FlagExponent m) :
    exponentCoordinates m (-ν) = -exponentCoordinates m ν := by
  have hleft := exponentOfCoordinates_coordinates m (-ν)
  have hright : exponentOfCoordinates m (-exponentCoordinates m ν) = -ν := by
    rw [exponentOfCoordinates_neg, exponentOfCoordinates_coordinates]
  have h := congrArg (exponentCoordinates m) (hleft.trans hright.symm)
  simpa only [exponentCoordinates_ofCoordinates] using h

private theorem exponentCoordinates_zero (m : ℕ) :
    exponentCoordinates m (0 : Hilbert16.Retest.FlagExponent m) = 0 := by
  simpa only [exponentOfCoordinates_zero] using
    (exponentCoordinates_ofCoordinates m (0 : Space m))

private theorem exponentOfCoordinates_pos_of_first_positive :
    ∀ {m : ℕ} (x : Space m) (i : Fin m), 0 < x i →
      (∀ j, j < i → x j = 0) → 0 < exponentOfCoordinates m x
  | 0, _, i, hi, _ => Fin.elim0 i
  | m + 1, x, i, hi, hzero => by
      cases i using Fin.cases with
      | zero =>
          change 0 < toLex (x 0, exponentOfCoordinates m (Fin.tail x))
          exact Prod.Lex.lt_iff.mpr (Or.inl hi)
      | succ i =>
          have hx0 : x 0 = 0 := hzero 0 (by simp)
          have htail : 0 < exponentOfCoordinates m (Fin.tail x) :=
            exponentOfCoordinates_pos_of_first_positive (Fin.tail x) i
              (by change 0 < x (Fin.succ i); exact hi) (by
                intro l hl
                apply hzero (Fin.succ l)
                exact Fin.succ_lt_succ_iff.mpr hl)
          change 0 < toLex (x 0, exponentOfCoordinates m (Fin.tail x))
          rw [hx0]
          exact Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, htail⟩)

private theorem exists_first_positive_of_exponent_pos :
    ∀ {m : ℕ} {ν : Hilbert16.Retest.FlagExponent m}, 0 < ν →
      ∃ i₀ : Fin m, 0 < exponentCoordinates m ν i₀ ∧
        ∀ j : Fin m, j < i₀ → exponentCoordinates m ν j = 0
  | 0, ν, hν => False.elim (lt_irrefl _ hν)
  | m + 1, ν, hν => by
      have hlex : (0 : ℝ ×ₗ Hilbert16.Retest.FlagExponent m) < ν := hν
      rcases Prod.Lex.lt_iff.mp hlex with hhead | ⟨hhead, htail⟩
      · refine ⟨0, ?_, fun j hj => False.elim (Nat.not_lt_zero j.val hj)⟩
        simpa [exponentCoordinates] using hhead
      · obtain ⟨i₀, hi₀, hzero⟩ :=
          exists_first_positive_of_exponent_pos htail
        refine ⟨i₀.succ, ?_, ?_⟩
        · simpa [exponentCoordinates] using hi₀
        · refine Fin.cases ?_ ?_
          · intro _
            simpa [exponentCoordinates] using hhead.symm
          · intro j hj
            have hj' : j < i₀ := Fin.succ_lt_succ_iff.mp hj
            simpa [exponentCoordinates] using hzero j hj'

private theorem flagSequence_tendsto_exponent_sum
    (S : FlagSequence F) {ν : Hilbert16.Retest.FlagExponent m} (hν : 0 < ν) :
    Tendsto (fun q => ∑ i, exponentCoordinates m ν i * S.scale q i) atTop atTop := by
  obtain ⟨i₀, hi₀, hbefore⟩ := exists_first_positive_of_exponent_pos hν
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

private theorem reference_log_scale
    (D : RealFlagCoordinates F n b) (q : ℕ) (i : Fin m)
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

private theorem primary_scale_gap_positive
    (D : RealFlagCoordinates F n b) (i₀ j : Fin m) (hij : i₀ < j)
    (hi₀ : i₀ ∉ Set.range F.freeNode) (hj : j ∉ Set.range F.freeNode) :
    0 < exponentOfCoordinates m (F.coefficient i₀ - F.coefficient j) := by
  let ν := exponentOfCoordinates m (F.coefficient i₀ - F.coefficient j)
  let μ := -ν
  have hcoord : exponentCoordinates m ν = F.coefficient i₀ - F.coefficient j := by
    simp [ν]
  have hcoordNeg : exponentCoordinates m μ = F.coefficient j - F.coefficient i₀ := by
    dsimp [μ]
    rw [exponentCoordinates_neg, hcoord]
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
            have hlogj := reference_log_scale D q j hj
            have hlogi := reference_log_scale D q i₀ hi₀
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
        exact exponentCoordinates_zero m
      exact Eventually.of_forall fun q => by simp [hcoordZero]
    · have hμpos : 0 < μ := lt_of_le_of_ne hμ (Ne.symm hμ0)
      exact (flagSequence_tendsto_exponent_sum D.flag hμpos).eventually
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

private theorem complexOrdinaryGerm_isUnit_of_nonzero
    {n : ℕ} {b : Space n} (f : Space n → ℂ)
    (hf : AnalyticAt ℝ f b) (hfb : f b ≠ 0) :
    IsUnit (ComplexOrdinaryGerm.ofFun f hf) := by
  let g : Space n → ℂ := fun t => (f t)⁻¹
  have hg : AnalyticAt ℝ g b := hf.inv hfb
  apply IsUnit.of_mul_eq_one (ComplexOrdinaryGerm.ofFun g hg)
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards [hf.continuousAt.eventually_ne hfb] with t ht
  simp [g, ht]

private noncomputable def positiveGeometricStep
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

private noncomputable def positiveGeometricCoeffOn
    {Γ R : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ]
    [CommRing R] {S : Set Γ} (hS : S.IsPWO)
    (x : HahnSeries Γ R) (hpos : ∀ g ∈ x.support, 0 < g) :
    {g // g ∈ S} → R := by
  exact hS.isWF.fix (positiveGeometricStep hS x hpos)

private theorem positiveGeometricCoeffOn_eq
    {Γ R : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ]
    [CommRing R] {S : Set Γ} (hS : S.IsPWO)
    (x : HahnSeries Γ R) (hpos : ∀ g ∈ x.support, 0 < g)
    (e : {g // g ∈ S}) :
    positiveGeometricCoeffOn hS x hpos e =
      positiveGeometricStep hS x hpos e
        (fun b _ => positiveGeometricCoeffOn hS x hpos b) := by
  exact hS.isWF.fix_eq (positiveGeometricStep hS x hpos) e

private theorem nonneg_of_mem_addSubmonoid_closure
    {Γ : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]
    {A : Set Γ} (hA : ∀ a ∈ A, 0 < a) {x : Γ}
    (hx : x ∈ AddSubmonoid.closure A) : 0 ≤ x := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx => exact (hA x hx).le
  | zero => exact le_rfl
  | add x y _ _ ihx ihy => exact add_nonneg ihx ihy

private theorem array_unit_of_leading_term
    (q : FlagArray m n b) (g : Hilbert16.Retest.FlagExponent m)
    (a : ComplexOrdinaryGerm b) (hg : 0 < -g)
    (hlower : ∀ e ∈ Function.support q.coeff, g ≤ e)
    (hlead : q.coeff g = a) (ha : IsUnit a) :
    IsUnit q ∧ ArrayPositive (Ring.inverse q) := by
  classical
  let qH : HahnSeries (Hilbert16.Retest.FlagExponent m) (ComplexOrdinaryGerm b) :=
    q.toHahnSeries
  let u : HahnSeries (Hilbert16.Retest.FlagExponent m) (ComplexOrdinaryGerm b) :=
    HahnSeries.single (-g) (Ring.inverse a)
  let x : HahnSeries (Hilbert16.Retest.FlagExponent m) (ComplexOrdinaryGerm b) :=
    1 - u * qH
  have hcancel : (u * qH).coeff 0 = 1 := by
    rw [HahnSeries.coeff_single_mul]
    have hcoeff : qH.coeff g = a := by
      simpa [qH, Hilbert16.Retest.CoefficientArray.toHahnSeries] using hlead
    have heq : (0 : Hilbert16.Retest.FlagExponent m) - (-g) = g := by simp
    rw [heq, hcoeff, Ring.inverse_mul_cancel a ha]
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
    positiveGeometricCoeffOn hSPWO x hxPositive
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
      pOn e = positiveGeometricStep hSPWO x hxPositive e (fun q _ => pOn q) :=
    positiveGeometricCoeffOn_eq hSPWO x hxPositive e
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
      _ = positiveGeometricStep hSPWO x hxPositive eS (fun q _ => pOn q) := hpOnEq eS
      _ = (Finset.antidiagonal x.isPWO_support hSPWO e).attach.sum
          (fun p => x.coeff p.1.1 * pH.coeff p.1.2) := by
        have heS0 : eS.val ≠ 0 := by simpa [eS] using he0
        simp [positiveGeometricStep, eS, heS0]
        apply Finset.sum_congr rfl
        intro p hp
        have hp' := Finset.mem_antidiagonal.mp p.2
        simp [pH, pCoeff, hp'.2.1]
  have hzeroS : (0 : Hilbert16.Retest.FlagExponent m) ∈ S := by simp [S]
  let eZero : {g // g ∈ S} := ⟨0, hzeroS⟩
  have hpOnZero : pOn eZero = 1 := by
    calc
      pOn eZero = positiveGeometricStep hSPWO x hxPositive eZero (fun q _ => pOn q) :=
        hpOnEq eZero
      _ = 1 := by simp [positiveGeometricStep, eZero]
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
    have hpNonneg := nonneg_of_mem_addSubmonoid_closure hxPositive hp'.2.1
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
    have he₂nonneg := nonneg_of_mem_addSubmonoid_closure hxPositive he₂closure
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
  exact ⟨hqUnit, by
    rw [hinv]
    simpa [v, ArrayPositive] using hvPositive⟩

private theorem coeff_constantHom_mul
    {R : Type*} [Ring R] (a : R) (x : Hilbert16.Retest.CoefficientArray m R)
    (g : Hilbert16.Retest.FlagExponent m) :
    (Hilbert16.Retest.CoefficientArray.constantHom m R a * x).coeff g =
      a * x.coeff g := by
  rw [← Hilbert16.Retest.CoefficientArray.single_zero_exponent,
    Hilbert16.Retest.CoefficientArray.coeff_single_mul, sub_zero]

private theorem flagArray_coeff_sum
    {ι : Type*} [Fintype ι] (f : ι → FlagArray m n b)
    (e : Hilbert16.Retest.FlagExponent m) :
    (∑ i, f i).coeff e = ∑ i, (f i).coeff e := by
  classical
  have hsum (s : Finset ι) :
      (∑ i ∈ s, f i).coeff e = ∑ i ∈ s, (f i).coeff e := by
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert i s hi ih =>
        simp only [Finset.sum_insert hi,
          Hilbert16.Retest.CoefficientArray.coeff_add, Pi.add_apply, ih]
  simpa using hsum (Finset.univ : Finset ι)

private theorem ordinaryGermAt_zero (b : Space n) :
    ordinaryGermAt b (fun _ => (0 : ℂ)) = 0 := by
  classical
  dsimp [ordinaryGermAt]
  split_ifs with h
  · apply Subtype.ext
    exact Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => rfl)
  · rfl

private theorem function_support_sum_subset_iUnion
    {ι α β : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid β]
    (f : ι → α → β) :
    Function.support (fun x => ∑ i, f i x) ⊆ ⋃ i, Function.support (f i) := by
  intro x hx
  change (∑ i, f i x) ≠ 0 at hx
  by_contra h
  have hz : ∀ i, f i x = 0 := by
    intro i
    have hi : x ∉ Function.support (f i) := by
      intro hxi
      exact h (Set.mem_iUnion.mpr ⟨i, hxi⟩)
    simpa [Function.mem_support] using hi
  exact hx (Fintype.sum_eq_zero (fun i => f i x) (fun i => hz i))

/-- On the open unit ball the Taylor partial sums of `Real.exp` converge to it. -/
private theorem real_exp_hasSum_of_norm_lt_one {y : ℝ} (hy : ‖y‖ < 1) :
    HasSum (fun n : ℕ => y ^ n / Nat.factorial n) (Real.exp y) := by
  have hnorm : Summable fun n : ℕ => ‖y ^ n / Nat.factorial n‖ := by
    refine (Real.summable_pow_div_factorial ‖y‖).congr fun n => ?_
    have hfact : ‖(Nat.factorial n : ℝ)‖ = (Nat.factorial n : ℝ) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    conv_lhs => rw [← hfact, ← norm_pow, ← norm_div]
  rw [hasSum_iff_tendsto_nat_of_summable_norm hnorm, Metric.tendsto_atTop]
  intro ε hε
  have hvanish : Tendsto (fun n : ℕ => ‖y‖ ^ n * Real.exp ‖y‖) atTop (𝓝 0) := by
    have hpow := (summable_geometric_of_lt_one (norm_nonneg y) hy).tendsto_atTop_zero
    have hconst : Tendsto (fun _ : ℕ => Real.exp ‖y‖) atTop (𝓝 (Real.exp ‖y‖)) :=
      tendsto_const_nhds
    simpa [zero_mul] using hpow.mul hconst
  rcases Metric.tendsto_atTop.mp hvanish ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have hsum : ((∑ m ∈ Finset.range n, y ^ m / Nat.factorial m : ℝ) : ℂ) =
      ∑ m ∈ Finset.range n, (y : ℂ) ^ m / Nat.factorial m := by
    rw [← Complex.ofRealHom_eq_coe, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Complex.ofRealHom_eq_coe, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_natCast]
  have hnormEq :
      ‖(∑ m ∈ Finset.range n, y ^ m / Nat.factorial m) - Real.exp y‖ =
        ‖Complex.exp (y : ℂ) - ∑ m ∈ Finset.range n, (y : ℂ) ^ m / Nat.factorial m‖ := by
    rw [norm_sub_rev, ← Complex.norm_real, Complex.ofReal_sub, hsum, Complex.ofReal_exp]
  have hlt : ‖y‖ ^ n * Real.exp ‖y‖ < ε := by
    have hdist := hN n hn
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg y) _)
      (Real.exp_nonneg _))] at hdist
    exact hdist
  calc
    ‖(∑ m ∈ Finset.range n, y ^ m / Nat.factorial m) - Real.exp y‖
        = ‖Complex.exp (y : ℂ) - ∑ m ∈ Finset.range n, (y : ℂ) ^ m / Nat.factorial m‖ := hnormEq
    _ ≤ ‖(y : ℂ)‖ ^ n * Real.exp ‖(y : ℂ)‖ :=
      Complex.norm_exp_sub_sum_le_norm_mul_exp (y : ℂ) n
    _ = ‖y‖ ^ n * Real.exp ‖y‖ := by simp [Complex.norm_real]
    _ < ε := hlt

/-- `Real.exp` is real analytic, by its Taylor series of radius at least one. -/
private theorem analyticAt_real_exp (x : ℝ) : AnalyticAt ℝ Real.exp x := by
  let c : ℕ → ℝ := fun n => Real.exp x / Nat.factorial n
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  have hradius : (1 : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_summable_norm (r := (1 : NNReal)) ?_
    refine ((Real.summable_pow_div_factorial (1 : ℝ)).mul_left (Real.exp x)).congr fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs,
      abs_of_pos (div_pos (Real.exp_pos x) (Nat.cast_pos.mpr (Nat.factorial_pos n)))]
    have hr : ((1 : NNReal) : ℝ) ^ n = 1 := by simp
    rw [hr]
    ring
  have hpower : HasFPowerSeriesAt Real.exp p x := by
    refine ⟨(1 : ENNReal), ?_⟩
    refine ⟨hradius, zero_lt_one, ?_⟩
    intro y hy
    have hynorm : ‖y‖ < 1 := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right,
        ENNReal.ofReal_lt_iff_lt_toReal (norm_nonneg y) ENNReal.one_ne_top] at hy
      simpa [ENNReal.toReal_one] using hy
    have hmul := (real_exp_hasSum_of_norm_lt_one hynorm).mul_left (Real.exp x)
    have hterm : (fun n => p n fun _ : Fin n => y) =
        fun n => Real.exp x * (y ^ n / Nat.factorial n) := by
      funext n
      rw [FormalMultilinearSeries.ofScalars_apply_eq]
      simp only [c]
      ring
    rw [hterm, Real.exp_add]
    exact hmul
  exact hpower.analyticAt

/- Proof sketch. Let `i₀` be the first index with `c i₀ ≠ 0` (`positive_leading`, `c i₀ > 0`); it is not free (`primary_logs`). Write `q = C(c_{i₀} e^{β_{i₀}}) monomial(-F_{i₀}) (1 + Θ)` with `Θ = ∑_{j > i₀, c_j ≠ 0} C(c_j e^{β_j - β_{i₀}}/c_{i₀}) monomial(F_{i₀} - F_j) + C(o e^{-β_{i₀}}/c_{i₀}) monomial(F_{i₀})` (`monomial_mul`). `F_{i₀}` is lexicographically positive (`F.leading`). For `j > i₀` primary, `F_{i₀} - F_j` is lexicographically positive: along the reference (`D.reference_scale`, `D.dependency`, `background_bounded`) `Z_j / Z_{i₀} = exp ((F_j - F_{i₀})·Z + β_j - β_{i₀}) → 0` (`hierarchy`), while a zero or lexicographically negative difference would keep this ratio bounded below (hierarchical divergence of the scales, as in `flag_bounded_combination_eq_zero`). So `Θ` is positive; `1 + Θ` is a unit with inverse `∑_r (-Θ)^r` (summable coefficientwise, support in `AddSubmonoid.closure (supp Θ)`, prefix left finite by `PrefixLeftFinite.addSubmonoid_closure`); monomials are units (`monomial_mul`, `monomial_zero`); `c_{i₀} e^{β_{i₀}}` is a unit germ (nonvanishing analytic). The inverse `monomial(F_{i₀}) C(...)⁻¹ (1 + Θ)⁻¹` has support in `F_{i₀} + closure`, positive. -/
/-- For a primary clock the formal clock `q` is a unit and the formal inverse clock `q⁻¹` has strictly positive support. Source: `07-regular.tex:436–447,459–466`. -/
theorem primary_formalClock_unit {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
    {D : RealFlagCoordinates F n b} (A : PrimitiveFlagMap model D) (j : Fin 2) {r : Fin A.primaryCount}
    (hr : A.clockExpression j = .primary r) :
    IsUnit (formalClock D (A.clockExpression j)) ∧
      ArrayPositive (Ring.inverse (formalClock D (A.clockExpression j))) := by
  rw [hr]
  let P := A.primary r
  let c := P.coefficient
  obtain ⟨i₀, hci₀, hbefore⟩ := P.positive_leading
  have hci₀ne : c i₀ ≠ 0 := ne_of_gt hci₀
  have hi₀free : i₀ ∉ Set.range F.freeNode := P.primary_logs i₀ hci₀ne
  let gi : Fin m → Hilbert16.Retest.FlagExponent m :=
    fun i => exponentOfCoordinates m (-F.coefficient i)
  let g₀ := gi i₀
  have hF₀pos : 0 < exponentOfCoordinates m (F.coefficient i₀) := by
    obtain ⟨l, hl, hpos, hzero⟩ := F.leading i₀ hi₀free
    exact exponentOfCoordinates_pos_of_first_positive (F.coefficient i₀) l hpos hzero
  have hg₀ : 0 < -g₀ := by
    simpa [g₀, gi, exponentOfCoordinates_neg] using hF₀pos
  have hgiGap : ∀ i, i₀ < i → c i ≠ 0 → g₀ < gi i := by
    intro i hlt hci
    have hrow := primary_scale_gap_positive D i₀ i hlt hi₀free (P.primary_logs i hci)
    have hdiff : gi i - gi i₀ =
        exponentOfCoordinates m (F.coefficient i₀ - F.coefficient i) := by
      dsimp [gi]
      calc
        exponentOfCoordinates m (-F.coefficient i) -
            exponentOfCoordinates m (-F.coefficient i₀) =
            exponentOfCoordinates m ((-F.coefficient i) - (-F.coefficient i₀)) :=
              (exponentOfCoordinates_sub _ _).symm
        _ = exponentOfCoordinates m (F.coefficient i₀ - F.coefficient i) := by
          congr 1
          ext l
          simp
          ring
    have hdiffpos : 0 < gi i - gi i₀ := by rw [hdiff]; exact hrow
    exact sub_pos.mp hdiffpos
  let coefficientGerm : Fin m → ComplexOrdinaryGerm b := fun i =>
    ordinaryGermAt b (fun _ => ((c i : ℝ) : ℂ))
  let backgroundGerm : Fin m → ComplexOrdinaryGerm b := fun i =>
    ordinaryGermAt b (fun t => ((Real.exp (D.background t i) : ℝ) : ℂ))
  let term : Fin m → FlagArray m n b := fun i =>
    flagConstant m (fun _ => ((c i : ℝ) : ℂ)) * formalScale D i
  let ordinary : FlagArray m n b :=
    flagConstant m (fun t => ((P.ordinary.value t : ℝ) : ℂ))
  let q : FlagArray m n b :=
    @formalClock m n k F b D A.primaryCount A.primary (.primary r)
  have hqEq : q = (∑ i, term i) + ordinary := rfl
  have htermCoeff (i : Fin m) (e : Hilbert16.Retest.FlagExponent m) :
      (term i).coeff e = coefficientGerm i *
        (if e = gi i then backgroundGerm i else 0) := by
    change (Hilbert16.Retest.CoefficientArray.constantHom m _ _ *
      formalScale D i).coeff e = _
    rw [coeff_constantHom_mul]
    simp [formalScale, flagMonomial, backgroundGerm, gi,
      Hilbert16.Retest.CoefficientArray.monomial,
      Hilbert16.Retest.CoefficientArray.coeff_single_mul,
      Hilbert16.Retest.CoefficientArray.coeff_constantHom,
      coefficientGerm, flagConstant, sub_eq_zero]
  have htermSupport (i : Fin m) :
      Function.support (term i).coeff ⊆ {gi i} := by
    intro e he
    change (term i).coeff e ≠ 0 at he
    rw [htermCoeff i e] at he
    by_cases hgi : e = gi i
    · exact Set.mem_singleton_iff.mpr hgi
    · simp [hgi] at he
  let a₀ := coefficientGerm i₀ * backgroundGerm i₀
  let g₀const : ComplexOrdinaryGerm b := a₀
  have hconstAnalytic : AnalyticAt ℝ (fun _ : Space n => ((c i₀ : ℝ) : ℂ)) b :=
    analyticAt_const
  have hconstGerm : coefficientGerm i₀ =
      ComplexOrdinaryGerm.ofFun (fun _ : Space n => ((c i₀ : ℝ) : ℂ)) hconstAnalytic := by
    simp [coefficientGerm, ordinaryGermAt, hconstAnalytic]
  have hbackgroundAnalytic : AnalyticAt ℝ
      (fun t => ((Real.exp (D.background t i₀) : ℝ) : ℂ)) b := by
    have hcoord : AnalyticAt ℝ (fun t => D.background t i₀) b :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i₀).analyticAt _).comp
        (D.background_analytic b D.ordinary_contains)
    have hexp : AnalyticAt ℝ (fun t => Real.exp (D.background t i₀)) b :=
      AnalyticAt.comp_of_eq (f := fun t => D.background t i₀) (g := Real.exp)
        (analyticAt_real_exp (D.background b i₀)) hcoord rfl
    exact AnalyticAt.comp_of_eq (f := fun t => Real.exp (D.background t i₀))
      (g := fun z : ℝ => (z : ℂ))
      (Complex.ofRealCLM.analyticAt (Real.exp (D.background b i₀))) hexp rfl
  have hbackgroundGerm : backgroundGerm i₀ = ComplexOrdinaryGerm.ofFun
      (fun t => ((Real.exp (D.background t i₀) : ℝ) : ℂ)) hbackgroundAnalytic := by
    dsimp [backgroundGerm, ordinaryGermAt]
    rw [dif_pos hbackgroundAnalytic]
  have hconstUnit : IsUnit (coefficientGerm i₀) := by
    rw [hconstGerm]
    apply complexOrdinaryGerm_isUnit_of_nonzero _ hconstAnalytic
    exact Complex.ofReal_ne_zero.mpr hci₀ne
  have hbackgroundUnit : IsUnit (backgroundGerm i₀) := by
    rw [hbackgroundGerm]
    apply complexOrdinaryGerm_isUnit_of_nonzero _ hbackgroundAnalytic
    exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have ha₀ : IsUnit a₀ := by
    dsimp [a₀]
    exact hconstUnit.mul hbackgroundUnit
  have hg₀lt0 : g₀ < 0 := neg_pos.mp hg₀
  have hordinarySupport : Function.support ordinary.coeff ⊆ {0} := by
    dsimp [ordinary, flagConstant]
    exact Hilbert16.Retest.CoefficientArray.support_constantHom_subset _
  have hqLower : ∀ e ∈ Function.support q.coeff, g₀ ≤ e := by
    intro e he
    have he' : e ∈ Function.support ((∑ i, term i).coeff + ordinary.coeff) := by
      simpa [q, hqEq, Hilbert16.Retest.CoefficientArray.coeff_add] using he
    rcases Function.support_add _ _ he' with hrow | hOrd
    · have hrow' : e ∈ Function.support (fun x => ∑ i, (term i).coeff x) := by
        change (∑ i, term i).coeff e ≠ 0 at hrow
        rw [flagArray_coeff_sum] at hrow
        exact hrow
      have hsumMem := function_support_sum_subset_iUnion
        (fun i e => (term i).coeff e) hrow'
      rcases Set.mem_iUnion.mp hsumMem with ⟨i, hterm⟩
      have hegi : e = gi i := Set.mem_singleton_iff.mp (htermSupport i hterm)
      have hci : c i ≠ 0 := by
        intro hzero
        change (term i).coeff e ≠ 0 at hterm
        rw [htermCoeff i e] at hterm
        have hcGerm : coefficientGerm i = 0 := by
          simpa [coefficientGerm, hzero, Complex.ofReal_zero] using
            (ordinaryGermAt_zero b)
        simp [hcGerm] at hterm
      have hindex : i₀ ≤ i := le_of_not_gt fun hlt => hci (hbefore i hlt)
      rcases eq_or_lt_of_le hindex with heq | hlt
      · subst i
        rw [hegi]
      · rw [hegi]
        exact (hgiGap i hlt hci).le
    · have he0 : e = 0 := Set.mem_singleton_iff.mp (hordinarySupport hOrd)
      rw [he0]
      exact hg₀lt0.le
  have hcoeffSum (e : Hilbert16.Retest.FlagExponent m) :
      (∑ i, term i).coeff e = ∑ i, (term i).coeff e := by
    exact flagArray_coeff_sum term e
  have hordinaryZero : ordinary.coeff g₀ = 0 := by
    have hg₀ne : g₀ ≠ 0 := ne_of_lt hg₀lt0
    simp [ordinary, flagConstant, Hilbert16.Retest.CoefficientArray.coeff_constantHom,
      hg₀ne]
  have hleadTerm : (term i₀).coeff g₀ = a₀ := by
    rw [htermCoeff]
    simp [a₀, g₀, gi]
  have hlead : q.coeff g₀ = g₀const := by
    rw [hqEq, Hilbert16.Retest.CoefficientArray.coeff_add, Pi.add_apply,
      hordinaryZero, hcoeffSum]
    rw [Finset.sum_eq_single i₀]
    · simpa [g₀const] using hleadTerm
    · intro i hi hne
      rw [htermCoeff]
      by_cases hci : c i = 0
      · have hcGerm : coefficientGerm i = 0 := by
          simpa [coefficientGerm, hci, Complex.ofReal_zero] using
            (ordinaryGermAt_zero b)
        simp [hcGerm]
      · have hle : i₀ ≤ i := le_of_not_gt fun hlt => hci (hbefore i hlt)
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact (hne heq.symm).elim
        · have hltg : g₀ < gi i := hgiGap i hlt hci
          simp [ne_of_lt hltg]
    · intro hnot
      exact (hnot (Finset.mem_univ i₀)).elim
  exact array_unit_of_leading_term q g₀ g₀const hg₀ hqLower hlead ha₀

end Hilbert16.OneRateLayers
