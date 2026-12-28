import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.Dimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.Index
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalEquations
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerImbalance
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerLeftCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRightCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerTailRequest
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.ComparisonDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# One slow order of the reduced transform on the layer trajectory

Retained fast indices with a vanishing left part are summed as the pure one-side
tail `.left 0`, and those with a vanishing right part as `.right 0`; both are
majorized by the amplitude room. A mixed retained index has both charges
positive, so its profile monomial carries the layer exponential `exp (-q)`, and
the finite set of side indices of charge at most `K` bounds the remaining rows.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination


private lemma layerFastProfile_coord_norm_le {S : LayerSpec}
    {amplitude inputRadius parameterRadius : ℝ}
    (w : LayerBoundedPoint S)
    (hw : w ∈ layerBoundedBox S amplitude inputRadius parameterRadius)
    {q D : ℂ} (hD : 0 ≤ D.re) (hDq : D.re ≤ q.re) :
    ∀ i, ‖layerFastProfile S q D w i‖ ≤ amplitude := by
  intro i
  refine Fin.addCases (motive := fun i => ‖layerFastProfile S q D w i‖ ≤ amplitude) ?_ ?_ i
  · intro i
    simp only [layerFastProfile, Fin.append_left]
    rw [norm_mul, Complex.norm_exp]
    have hcoord : ‖w.1 i‖ ≤ amplitude := (norm_le_pi_norm w.1 i).trans hw.1.le
    have hexp : Real.exp (-(S.left.weight i : ℂ) * D).re ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have hre : (-(S.left.weight i : ℂ) * D).re =
          - (S.left.weight i : ℝ) * D.re := by simp
      rw [hre]
      have hweight : 0 ≤ (S.left.weight i : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_nonneg hweight hD]
    calc
      ‖w.1 i‖ * Real.exp (-(S.left.weight i : ℂ) * D).re ≤
          amplitude * Real.exp (-(S.left.weight i : ℂ) * D).re :=
        mul_le_mul_of_nonneg_right hcoord (by positivity)
      _ ≤ amplitude * 1 :=
        mul_le_mul_of_nonneg_left hexp (le_trans (norm_nonneg _) hcoord)
      _ = amplitude := by ring
  · intro i
    simp only [layerFastProfile, Fin.append_right]
    rw [norm_mul, Complex.norm_exp]
    have hcoord : ‖w.2.1 i‖ ≤ amplitude := (norm_le_pi_norm w.2.1 i).trans hw.2.1.le
    have hexp : Real.exp (-(S.right.weight i : ℂ) * (q - D)).re ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have hre : (-(S.right.weight i : ℂ) * (q - D)).re =
          - (S.right.weight i : ℝ) * (q.re - D.re) := by simp
      rw [hre]
      have hweight : 0 ≤ (S.right.weight i : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_nonneg hweight (sub_nonneg.mpr hDq)]
    calc
      ‖w.2.1 i‖ * Real.exp (-(S.right.weight i : ℂ) * (q - D)).re ≤
          amplitude * Real.exp (-(S.right.weight i : ℂ) * (q - D)).re :=
        mul_le_mul_of_nonneg_right hcoord (by positivity)
      _ ≤ amplitude * 1 :=
        mul_le_mul_of_nonneg_left hexp (le_trans (norm_nonneg _) hcoord)
      _ = amplitude := by ring

private lemma norm_fastMonomial_le_of_coord_bound {n : ℕ} (v : ComplexSpace n)
    {amplitude : ℝ} (hv : ∀ i, ‖v i‖ ≤ amplitude)
    (μ : Fin n → ℕ) :
    ‖fastMonomial v μ‖ ≤ amplitude ^ additiveFastDegree μ := by
  dsimp [fastMonomial, additiveFastDegree]
  rw [norm_prod]
  simp only [norm_pow]
  calc
    ∏ i, ‖v i‖ ^ μ i ≤ ∏ i : Fin n, amplitude ^ μ i := by
      refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
      · exact pow_nonneg (norm_nonneg _) _
      · exact pow_le_pow_left₀ (norm_nonneg _) (hv i) _
    _ = amplitude ^ ∑ i, μ i := by rw [Finset.prod_pow_eq_pow_sum]

private lemma layerChargeList_zero_iff {C : Hilbert16.Blueprint.ChargeList}
    (m : Fin C.count → ℕ) :
    (∑ i, C.weight i * m i) = 0 ↔ m = 0 := by
  constructor
  · intro hz
    funext i
    have hi := (Finset.sum_eq_zero_iff.mp hz) i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi with hw | hm
    · exact (False.elim ((Nat.ne_of_gt (C.positive i)) hw))
    · exact hm
  · rintro rfl
    simp

private lemma layerLeftCharge_append {S : LayerSpec}
    (m : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ) :
    layerLeftCharge S (Fin.append m n) = ∑ i, S.left.weight i * m i := by
  simp [layerLeftCharge]

private lemma layerRightCharge_append {S : LayerSpec}
    (m : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ) :
    layerRightCharge S (Fin.append m n) = ∑ i, S.right.weight i * n i := by
  simp [layerRightCharge]

private lemma additiveFastDegree_append_layer {S : LayerSpec}
    (m : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ) :
    additiveFastDegree (Fin.append m n) = additiveFastDegree m + additiveFastDegree n := by
  simp [additiveFastDegree, Fin.sum_univ_add]

private lemma layerAppend_zero_zero (S : LayerSpec) :
    Fin.append (0 : Fin S.left.count → ℕ) (0 : Fin S.right.count → ℕ) =
      (0 : LayerFastIndex S) := by
  funext i
  refine Fin.addCases (motive := fun i : Fin (S.left.count + S.right.count) =>
      Fin.append (0 : Fin S.left.count → ℕ) (0 : Fin S.right.count → ℕ) i =
        (0 : Fin (S.left.count + S.right.count) → ℕ) i) ?_ ?_ i
  · intro i
    simp [Fin.append_left]
  · intro i
    simp [Fin.append_right]

private lemma additiveFastDegree_pos_of_ne_zero {n : ℕ} {μ : Fin n → ℕ}
    (hμ : μ ≠ 0) : 0 < additiveFastDegree μ := by
  unfold additiveFastDegree
  by_contra hz
  apply hμ
  funext i
  exact (Finset.sum_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hz)) i (Finset.mem_univ i)

private lemma pow_le_scaled_pow {a r : ℝ} {d : ℕ}
    (ha : 0 ≤ a) (hr : 0 < r) (har : a ≤ r) (hd : 1 ≤ d) :
    a ^ d ≤ (a / r) * r ^ d := by
  have hd' : d - 1 + 1 = d := Nat.sub_add_cancel hd
  calc
    a ^ d = a ^ (d - 1) * a := by rw [← pow_succ, hd']
    _ ≤ r ^ (d - 1) * a :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha har _) ha
    _ = (a / r) * r ^ d := by
      calc
        r ^ (d - 1) * a = a * r ^ (d - 1) := by ring
        _ = (a / r) * r ^ d := by
          rw [show d = (d - 1) + 1 by omega, pow_succ]
          field_simp [hr.ne']
          congr 2 <;> omega

private lemma fastMonomial_layerFastProfile_eq {S : LayerSpec}
    (w : LayerBoundedPoint S) (q D : ℂ)
    (m : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ) :
    fastMonomial (layerFastProfile S q D w) (Fin.append m n) =
      fastMonomial (Fin.append w.1 w.2.1) (Fin.append m n) *
        Complex.exp (-(layerLeftCharge S (Fin.append m n) : ℂ) * D) *
        Complex.exp (-(layerRightCharge S (Fin.append m n) : ℂ) * (q - D)) := by
  have hleftarg :
      (∑ i, (m i : ℂ) * (-(S.left.weight i : ℂ) * D)) =
        -((layerLeftCharge S (Fin.append m n) : ℂ) * D) := by
    rw [layerLeftCharge_append]
    push_cast
    calc
      (∑ i, (m i : ℂ) * (-(S.left.weight i : ℂ) * D)) =
          ∑ i, (-((S.left.weight i : ℂ) * (m i : ℂ))) * D := by
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = -((∑ i, (S.left.weight i : ℂ) * (m i : ℂ)) * D) := by
            calc
              ∑ i, (-((S.left.weight i : ℂ) * (m i : ℂ))) * D =
                  ∑ i, -(((S.left.weight i : ℂ) * (m i : ℂ)) * D) := by
                    apply Finset.sum_congr rfl
                    intro i _
                    ring
              _ = -(∑ i, ((S.left.weight i : ℂ) * (m i : ℂ)) * D) := by
                    rw [Finset.sum_neg_distrib]
              _ = -((∑ i, (S.left.weight i : ℂ) * (m i : ℂ)) * D) := by
                    rw [Finset.sum_mul]
  have hrightarg :
      (∑ i, (n i : ℂ) * (-(S.right.weight i : ℂ) * (q - D))) =
        -((layerRightCharge S (Fin.append m n) : ℂ) * (q - D)) := by
    rw [layerRightCharge_append]
    push_cast
    calc
      (∑ i, (n i : ℂ) * (-(S.right.weight i : ℂ) * (q - D))) =
          ∑ i, (-((S.right.weight i : ℂ) * (n i : ℂ))) * (q - D) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = -((∑ i, (S.right.weight i : ℂ) * (n i : ℂ)) * (q - D)) := by
            calc
              ∑ i, (-((S.right.weight i : ℂ) * (n i : ℂ))) * (q - D) =
                  ∑ i, -(((S.right.weight i : ℂ) * (n i : ℂ)) * (q - D)) := by
                    apply Finset.sum_congr rfl
                    intro i _
                    ring
              _ = -(∑ i, ((S.right.weight i : ℂ) * (n i : ℂ)) * (q - D)) := by
                    rw [Finset.sum_neg_distrib]
              _ = -((∑ i, (S.right.weight i : ℂ) * (n i : ℂ)) * (q - D)) := by
                    rw [Finset.sum_mul]
  have hleft :
      (∏ i, (w.1 i * Complex.exp (-(S.left.weight i : ℂ) * D)) ^ m i) =
        (∏ i, w.1 i ^ m i) *
          Complex.exp (-(layerLeftCharge S (Fin.append m n) : ℂ) * D) := by
    calc
      (∏ i, (w.1 i * Complex.exp (-(S.left.weight i : ℂ) * D)) ^ m i) =
          (∏ i, w.1 i ^ m i) *
            ∏ i, Complex.exp (-(S.left.weight i : ℂ) * D) ^ m i := by
              simp_rw [mul_pow]
              exact Finset.prod_mul_distrib
      _ = (∏ i, w.1 i ^ m i) *
          Complex.exp (∑ i, (m i : ℂ) * (-(S.left.weight i : ℂ) * D)) := by
              congr 1
              simp only [← Complex.exp_nat_mul, ← Complex.exp_sum]
      _ = (∏ i, w.1 i ^ m i) *
          Complex.exp (-(layerLeftCharge S (Fin.append m n) : ℂ) * D) := by
            rw [hleftarg]
            congr 2 <;> ring
  have hright :
      (∏ i, (w.2.1 i * Complex.exp (-(S.right.weight i : ℂ) * (q - D))) ^ n i) =
        (∏ i, w.2.1 i ^ n i) *
          Complex.exp (-(layerRightCharge S (Fin.append m n) : ℂ) * (q - D)) := by
    calc
      (∏ i, (w.2.1 i * Complex.exp (-(S.right.weight i : ℂ) * (q - D))) ^ n i) =
          (∏ i, w.2.1 i ^ n i) *
            ∏ i, Complex.exp (-(S.right.weight i : ℂ) * (q - D)) ^ n i := by
              simp_rw [mul_pow]
              exact Finset.prod_mul_distrib
      _ = (∏ i, w.2.1 i ^ n i) *
          Complex.exp (∑ i, (n i : ℂ) * (-(S.right.weight i : ℂ) * (q - D))) := by
              congr 1
              simp only [← Complex.exp_nat_mul, ← Complex.exp_sum]
      _ = (∏ i, w.2.1 i ^ n i) *
          Complex.exp (-(layerRightCharge S (Fin.append m n) : ℂ) * (q - D)) := by
            rw [hrightarg]
            congr 2 <;> ring
  dsimp only [fastMonomial, layerFastProfile, layerFastDimension]
  simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  rw [hleft, hright]
  ring

private lemma layerFastProfile_monomial_norm_le {S : LayerSpec}
    {amplitude inputRadius parameterRadius : ℝ} (w : LayerBoundedPoint S)
    (hw : w ∈ layerBoundedBox S amplitude inputRadius parameterRadius)
    {q D : ℂ} (hD : 0 ≤ D.re) (hDq : D.re ≤ q.re)
    (μ : LayerFastIndex S) :
    ‖fastMonomial (layerFastProfile S q D w) μ‖ ≤ amplitude ^ additiveFastDegree μ := by
  exact norm_fastMonomial_le_of_coord_bound _
    (layerFastProfile_coord_norm_le w hw hD hDq) μ

private lemma layerFastProfile_mixed_monomial_norm_le {S : LayerSpec}
    {amplitude inputRadius parameterRadius : ℝ} (w : LayerBoundedPoint S)
    (hw : w ∈ layerBoundedBox S amplitude inputRadius parameterRadius)
    (hamplitude : 0 ≤ amplitude)
    {q D : ℂ} (hD : 0 ≤ D.re) (hDq : D.re ≤ q.re)
    (m : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ)
    (hm : m ≠ 0) (hn : n ≠ 0) :
    ‖fastMonomial (layerFastProfile S q D w) (Fin.append m n)‖ ≤
      amplitude ^ additiveFastDegree (Fin.append m n) * ‖Complex.exp (-q)‖ := by
  let μ : LayerFastIndex S := Fin.append m n
  have hleft : 1 ≤ layerLeftCharge S μ := by
    have hz : layerLeftCharge S μ ≠ 0 := by
      intro h
      have heq : (∑ i, S.left.weight i * m i) = 0 := by
        simpa [μ, layerLeftCharge_append] using h
      exact hm ((layerChargeList_zero_iff m).mp heq)
    exact Nat.one_le_iff_ne_zero.mpr hz
  have hright : 1 ≤ layerRightCharge S μ := by
    have hz : layerRightCharge S μ ≠ 0 := by
      intro h
      have heq : (∑ i, S.right.weight i * n i) = 0 := by
        simpa [μ, layerRightCharge_append] using h
      exact hn ((layerChargeList_zero_iff n).mp heq)
    exact Nat.one_le_iff_ne_zero.mpr hz
  have hbase :
      ‖fastMonomial (Fin.append w.1 w.2.1) μ‖ ≤ amplitude ^ additiveFastDegree μ := by
    apply norm_fastMonomial_le_of_coord_bound
    intro i
    refine Fin.addCases (motive := fun i => ‖Fin.append w.1 w.2.1 i‖ ≤ amplitude) ?_ ?_ i
    · intro i
      rw [Fin.append_left]
      exact (norm_le_pi_norm w.1 i).trans hw.1.le
    · intro i
      rw [Fin.append_right]
      exact (norm_le_pi_norm w.2.1 i).trans hw.2.1.le
  have hleftRe : (-(layerLeftCharge S μ : ℂ) * D).re =
      -(layerLeftCharge S μ : ℝ) * D.re := by simp
  have hrightRe : (-(layerRightCharge S μ : ℂ) * (q - D)).re =
      -(layerRightCharge S μ : ℝ) * (q.re - D.re) := by simp
  have hexp :
      Real.exp (-(layerLeftCharge S μ : ℝ) * D.re) *
          Real.exp (-(layerRightCharge S μ : ℝ) * (q.re - D.re)) ≤ Real.exp (-q.re) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hL : (1 : ℝ) ≤ layerLeftCharge S μ := by exact_mod_cast hleft
    have hR : (1 : ℝ) ≤ layerRightCharge S μ := by exact_mod_cast hright
    nlinarith [mul_nonneg (show 0 ≤ (layerLeftCharge S μ : ℝ) - 1 by linarith) hD,
      mul_nonneg (show 0 ≤ (layerRightCharge S μ : ℝ) - 1 by linarith)
        (sub_nonneg.mpr hDq)]
  calc
    ‖fastMonomial (layerFastProfile S q D w) μ‖ =
        ‖fastMonomial (Fin.append w.1 w.2.1) μ‖ *
          (Real.exp (-(layerLeftCharge S μ : ℝ) * D.re) *
            Real.exp (-(layerRightCharge S μ : ℝ) * (q.re - D.re))) := by
              rw [fastMonomial_layerFastProfile_eq]
              rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp,
                hleftRe, hrightRe]
              ring
    _ ≤ amplitude ^ additiveFastDegree μ * Real.exp (-q.re) := by
          calc
            ‖fastMonomial (Fin.append w.1 w.2.1) μ‖ *
                (Real.exp (-(layerLeftCharge S μ : ℝ) * D.re) *
                  Real.exp (-(layerRightCharge S μ : ℝ) * (q.re - D.re)))
                ≤ amplitude ^ additiveFastDegree μ *
                    (Real.exp (-(layerLeftCharge S μ : ℝ) * D.re) *
                      Real.exp (-(layerRightCharge S μ : ℝ) * (q.re - D.re))) :=
              mul_le_mul_of_nonneg_right hbase (by positivity)
            _ ≤ amplitude ^ additiveFastDegree μ * Real.exp (-q.re) :=
              mul_le_mul_of_nonneg_left hexp (pow_nonneg hamplitude _)
    _ = amplitude ^ additiveFastDegree μ * ‖Complex.exp (-q)‖ := by
          simp [Complex.norm_exp]

private def layerFastIndexEquiv (S : LayerSpec) :
    LayerFastIndex S ≃
      (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) where
  toFun μ := (fun i => μ (Fin.castAdd S.right.count i),
    fun i => μ (Fin.natAdd S.left.count i))
  invFun p := Fin.append p.1 p.2
  left_inv μ := Fin.append_castAdd_natAdd
  right_inv p := by
    rcases p with ⟨m, n⟩
    apply Prod.ext <;> funext i <;> simp [Fin.append_left, Fin.append_right]

private def boundedSideIndices (d K : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset (fun _ : Fin d => Finset.range (K + 1))

private theorem mem_boundedSideIndices {d K : ℕ} (m : Fin d → ℕ) :
    m ∈ boundedSideIndices d K ↔ ∀ i, m i ≤ K := by
  simp [boundedSideIndices, Finset.mem_range]

private theorem sideCoordinate_le_charge {C : Hilbert16.Blueprint.ChargeList}
    (m : Fin C.count → ℕ) (i : Fin C.count) :
    m i ≤ ∑ j, C.weight j * m j := by
  have hw : 1 ≤ C.weight i := Nat.succ_le_of_lt (C.positive i)
  calc
    m i = 1 * m i := by simp
    _ ≤ C.weight i * m i := Nat.mul_le_mul_right _ hw
    _ ≤ ∑ j, C.weight j * m j :=
      Finset.single_le_sum (f := fun j : Fin C.count => C.weight j * m j)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)

private def splitFirstEquiv {α β : Type*} [DecidableEq α] (a : α) :
    (α × β) ≃ β ⊕ {p : α × β // p.1 ≠ a} where
  toFun p := if h : p.1 = a then Sum.inl p.2 else Sum.inr ⟨p, h⟩
  invFun
    | Sum.inl b => (a, b)
    | Sum.inr p => p.1
  left_inv p := by
    rcases p with ⟨x, y⟩
    by_cases h : x = a
    · subst x
      simp
    · simp [h]
  right_inv s := by
    cases s with
    | inl b => simp
    | inr p => simp [p.2]

private lemma summable_single_row {α β : Type*} [DecidableEq α]
    (a : α) (f : β → ℝ) (hf : Summable f) :
    Summable (fun p : α × β => if p.1 = a then f p.2 else 0) := by
  let e := splitFirstEquiv (α := α) (β := β) a
  have hs : Summable (Sum.elim f (fun _ : {p : α × β // p.1 ≠ a} => (0 : ℝ))) :=
    Summable.sum _ hf summable_zero
  have hcomp : Summable (fun p : α × β =>
      Sum.elim f (fun _ : {p : α × β // p.1 ≠ a} => (0 : ℝ)) (e p)) :=
    e.summable_iff.mpr hs
  refine hcomp.congr ?_
  intro p
  by_cases h : p.1 = a <;> simp [e, splitFirstEquiv, h]

private lemma tsum_single_row {α β : Type*} [DecidableEq α] [T2Space ℝ]
    (a : α) (f : β → ℝ) (hf : Summable f) :
    (∑' p : α × β, if p.1 = a then f p.2 else 0) = ∑' b, f b := by
  let e := splitFirstEquiv (α := α) (β := β) a
  have hEq : (fun p : α × β => if p.1 = a then f p.2 else 0) =
      fun p => Sum.elim f (fun _ : {p : α × β // p.1 ≠ a} => (0 : ℝ)) (e p) := by
    funext p
    by_cases h : p.1 = a <;> simp [e, splitFirstEquiv, h]
  calc
    (∑' p : α × β, if p.1 = a then f p.2 else 0) =
        ∑' p, Sum.elim f (fun _ : {p : α × β // p.1 ≠ a} => (0 : ℝ)) (e p) := by
          exact tsum_congr fun p => congrFun hEq p
    _ = ∑' p, Sum.elim f (fun _ : {p : α × β // p.1 ≠ a} => (0 : ℝ)) p :=
          e.tsum_eq _
    _ = (∑' b, f b) + ∑' p : {p : α × β // p.1 ≠ a}, (0 : ℝ) :=
          Summable.tsum_sum (f := Sum.elim f
            (fun _ : {p : α × β // p.1 ≠ a} => (0 : ℝ))) hf summable_zero
    _ = ∑' b, f b := by simp

private lemma summable_finiteRows_left {α β : Type*} [DecidableEq α]
    (s : Finset α) (f : α → β → ℝ)
    (hrows : ∀ a ∈ s, Summable (fun b => f a b)) :
    Summable (fun p : α × β => if p.1 ∈ s then f p.1 p.2 else 0) := by
  have hsum : ∀ t : Finset α, (∀ a ∈ t, Summable (fun b => f a b)) →
      Summable (fun p : α × β => ∑ a ∈ t, if p.1 = a then f a p.2 else 0) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        intro _
        simpa using (summable_zero : Summable (fun _ : α × β => (0 : ℝ)))
    | @insert a t ha ih =>
        intro ht
        have hhead : Summable (fun p : α × β => if p.1 = a then f a p.2 else 0) :=
          summable_single_row a (f a) (ht a (Finset.mem_insert_self ..))
        have htail : Summable (fun p : α × β =>
            ∑ b ∈ t, if p.1 = b then f b p.2 else 0) :=
          ih (fun b hb => ht b (Finset.mem_insert_of_mem hb))
        have hadd := hhead.add htail
        simpa [Finset.sum_insert ha] using hadd
  have hpoint : (fun p : α × β => if p.1 ∈ s then f p.1 p.2 else 0) =
      fun p => ∑ a ∈ s, if p.1 = a then f a p.2 else 0 := by
    funext p
    by_cases hp : p.1 ∈ s
    · rw [if_pos hp, Finset.sum_eq_single p.1]
      · simp
      · intro a ha hne
        simp [hne.symm]
      · intro hnot
        exact (hnot hp).elim
    · rw [if_neg hp, Finset.sum_eq_zero]
      intro a ha
      simp [show p.1 ≠ a from fun h => hp (h ▸ ha)]
  rw [hpoint]
  exact hsum s hrows

private lemma summable_finiteRows_right {α β : Type*} [DecidableEq β]
    (s : Finset β) (f : β → α → ℝ)
    (hrows : ∀ b ∈ s, Summable (fun a => f b a)) :
    Summable (fun p : α × β => if p.2 ∈ s then f p.2 p.1 else 0) := by
  apply (Equiv.prodComm β α).summable_iff.mp
  change Summable (fun p : β × α => if p.1 ∈ s then f p.1 p.2 else 0)
  exact summable_finiteRows_left s f hrows

private lemma tsum_finiteRows_left_le {α β : Type*} [DecidableEq α]
    (s : Finset α) (f : α → β → ℝ) (upper : α → ℝ)
    (hrows : ∀ a ∈ s, Summable (fun b => f a b))
    (hupper : ∀ a ∈ s, (∑' b, f a b) ≤ upper a) :
    (∑' p : α × β, if p.1 ∈ s then f p.1 p.2 else 0) ≤ ∑ a ∈ s, upper a := by
  let g : α × β → ℝ := fun p => if p.1 ∈ s then f p.1 p.2 else 0
  have hgs : Summable g := by
    exact summable_finiteRows_left s f hrows
  have hEq : g = fun p => ∑ a ∈ s, if p.1 = a then f a p.2 else 0 := by
    funext p
    dsimp [g]
    by_cases hp : p.1 ∈ s
    · rw [if_pos hp]
      rw [Finset.sum_eq_single p.1]
      · simp
      · intro a ha hne
        simp [hne.symm]
      · intro hnot
        exact (hnot hp).elim
    · rw [if_neg hp]
      rw [Finset.sum_eq_zero]
      intro a ha
      simp [show p.1 ≠ a from fun h => hp (h ▸ ha)]
  calc
    (∑' p : α × β, g p) = ∑' p : α × β, ∑ a ∈ s, if p.1 = a then f a p.2 else 0 := by rw [hEq]
    _ = ∑ a ∈ s, ∑' p : α × β, if p.1 = a then f a p.2 else 0 :=
      Summable.tsum_finsetSum (fun a ha => summable_single_row a (f a) (hrows a ha))
    _ = ∑ a ∈ s, ∑' b, f a b := by
      refine Finset.sum_congr rfl ?_
      intro a ha
      rw [tsum_single_row a (f a) (hrows a ha)]
    _ ≤ ∑ a ∈ s, upper a := Finset.sum_le_sum fun a ha => hupper a ha

private lemma tsum_finiteRows_right_le {α β : Type*} [DecidableEq β]
    (s : Finset β) (f : β → α → ℝ) (upper : β → ℝ)
    (hrows : ∀ b ∈ s, Summable (fun a => f b a))
    (hupper : ∀ b ∈ s, (∑' a, f b a) ≤ upper b) :
    (∑' p : α × β, if p.2 ∈ s then f p.2 p.1 else 0) ≤ ∑ b ∈ s, upper b := by
  have heq :
      (∑' p : α × β, if p.2 ∈ s then f p.2 p.1 else 0) =
        ∑' p : β × α, if p.1 ∈ s then f p.1 p.2 else 0 := by
    let g : α × β → ℝ := fun p => if p.2 ∈ s then f p.2 p.1 else 0
    calc
      (∑' p : α × β, g p) = ∑' p : β × α, g (Equiv.prodComm β α p) :=
        (Equiv.prodComm β α).tsum_eq g |>.symm
      _ = ∑' p : β × α, if p.1 ∈ s then f p.1 p.2 else 0 := by
        congr 1
  rw [heq]
  exact tsum_finiteRows_left_le s f upper hrows hupper

private lemma sum_half_pows_le (J : ℕ) :
    ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have hpow : 0 ≤ (1 / 2 : ℝ) ^ J := by positivity
  have hformula :
      ((1 / 2 : ℝ) ^ J - 1) / ((1 / 2 : ℝ) - 1) = 2 - 2 * (1 / 2 : ℝ) ^ J := by ring
  rw [hformula]
  linarith

private lemma gevrey_slow_sum_le {J : ℕ} {h C δ : ℝ}
    (hC : 0 ≤ C) (hh : ‖h‖ * (J + 1) ≤ δ) (hδ : δ * C ≤ 1 / 2) :
    ∑ j ∈ Finset.range J, ‖h‖ ^ j * C ^ (j + 1) * (j.factorial : ℝ) ≤ 2 * C := by
  have hterm : ∀ j ∈ Finset.range J,
      ‖h‖ ^ j * C ^ (j + 1) * (j.factorial : ℝ) ≤ C * (1 / 2 : ℝ) ^ j := by
    intro j hj
    have hjlt : j < J := Finset.mem_range.mp hj
    have hfact : (j.factorial : ℝ) ≤ ((J + 1 : ℕ) : ℝ) ^ j := by
      have h₁ : (j.factorial : ℝ) ≤ (j : ℝ) ^ j := by
        exact_mod_cast Nat.factorial_le_pow j
      have hbase : (j : ℝ) ≤ ((J + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show j ≤ J + 1 by omega)
      have h₂ : (j : ℝ) ^ j ≤ ((J + 1 : ℕ) : ℝ) ^ j := by
        gcongr
      exact h₁.trans h₂
    have hr : ‖h‖ * (J + 1) * C ≤ 1 / 2 := by
      calc
        ‖h‖ * (J + 1) * C ≤ δ * C := mul_le_mul_of_nonneg_right hh hC
        _ ≤ 1 / 2 := hδ
    calc
      ‖h‖ ^ j * C ^ (j + 1) * (j.factorial : ℝ) ≤
          ‖h‖ ^ j * C ^ (j + 1) * ((J + 1 : ℕ) : ℝ) ^ j := by
            gcongr
      _ = C * (‖h‖ * (J + 1) * C) ^ j := by
            rw [pow_succ]
            have hpow : (‖h‖ * (J + 1) * C) ^ j =
                ‖h‖ ^ j * ((J + 1 : ℕ) : ℝ) ^ j * C ^ j := by
              rw [mul_pow, mul_pow]
              simp only [Nat.cast_add, Nat.cast_one]
            calc
              ‖h‖ ^ j * (C ^ j * C) * ((J + 1 : ℕ) : ℝ) ^ j =
                  C * (‖h‖ ^ j * ((J + 1 : ℕ) : ℝ) ^ j * C ^ j) := by ring
              _ = C * (‖h‖ * (J + 1) * C) ^ j := by rw [← hpow]
      _ ≤ C * (1 / 2 : ℝ) ^ j :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr _) hC
  calc
    ∑ j ∈ Finset.range J, ‖h‖ ^ j * C ^ (j + 1) * (j.factorial : ℝ) ≤
        ∑ j ∈ Finset.range J, C * (1 / 2 : ℝ) ^ j :=
      Finset.sum_le_sum fun j hj => hterm j hj
    _ = C * ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j := by
      rw [← Finset.mul_sum]
    _ ≤ C * 2 := mul_le_mul_of_nonneg_left (sum_half_pows_le J) hC
    _ = 2 * C := by ring

private lemma gevrey_slow_sum_le_add {J : ℕ} {h C₁ C₂ δ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hh : ‖h‖ * (J + 1) ≤ δ) (hδ₁ : δ * C₁ ≤ 1 / 2)
    (hδ₂ : δ * C₂ ≤ 1 / 2) :
    ∑ j ∈ Finset.range J,
      ‖h‖ ^ j * (C₁ ^ (j + 1) + C₂ ^ (j + 1)) * (j.factorial : ℝ) ≤
        2 * (C₁ + C₂) := by
  have h₁ := gevrey_slow_sum_le hC₁ hh hδ₁
  have h₂ := gevrey_slow_sum_le hC₂ hh hδ₂
  calc
    Finset.sum (Finset.range J) (fun j : ℕ =>
        ‖h‖ ^ j * (C₁ ^ (j + 1) + C₂ ^ (j + 1)) * (j.factorial : ℝ)) =
      Finset.sum (Finset.range J) (fun j : ℕ =>
        (‖h‖ ^ j * C₁ ^ (j + 1) * (j.factorial : ℝ)) +
          (‖h‖ ^ j * C₂ ^ (j + 1) * (j.factorial : ℝ)) ) :=
      Finset.sum_congr rfl (by
        intro j hj
        ring)
    _ = Finset.sum (Finset.range J)
          (fun j : ℕ => ‖h‖ ^ j * C₁ ^ (j + 1) * (j.factorial : ℝ)) +
        Finset.sum (Finset.range J)
          (fun j : ℕ => ‖h‖ ^ j * C₂ ^ (j + 1) * (j.factorial : ℝ)) := by
            rw [Finset.sum_add_distrib]
    _ ≤ 2 * C₁ + 2 * C₂ := add_le_add h₁ h₂
    _ = 2 * (C₁ + C₂) := by ring


set_option maxHeartbeats 0


private def layerTransformTerm {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K j : ℕ) (x : OneRatePoint S.ordinaryDimension)
    (E : ComplexSpace (layerFastDimension S)) (μ : LayerFastIndex S) : ℂ :=
  if chargeRetained S K μ then N.transform j μ x * fastMonomial E μ else 0

private lemma layerTransformTerm_tsum_le {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} (B : LayerLibrarySize N)
    (hB : B.amplitude ≤ layerChargeAmplitude N) (K j : ℕ)
    (q D : ℂ) (w : LayerBoundedPoint S)
    (hw : w ∈ layerBoundedBox S B.amplitude B.inputRadius B.parameterRadius)
    (x : OneRatePoint S.ordinaryDimension)
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius))
    (hD : 0 ≤ D.re) (hDq : D.re ≤ q.re) :
    Summable (fun μ => ‖layerTransformTerm N K j x
      (layerFastProfile S q D w) μ‖) ∧
      (∑' μ, ‖layerTransformTerm N K j x (layerFastProfile S q D w) μ‖) ≤
        (B.amplitude / N.fastRadius) *
            (N.constant true (.left 0) ^ (j + 1) +
              N.constant true (.right 0) ^ (j + 1)) * (j.factorial : ℝ) +
          Real.exp (-q.re) *
            ((∑ m ∈ boundedSideIndices S.left.count K,
                N.fastRadius ^ additiveFastDegree m *
                  (N.constant true (.left m) ^ (j + 1) * (j.factorial : ℝ))) +
              ∑ n ∈ boundedSideIndices S.right.count K,
                N.fastRadius ^ additiveFastDegree n *
                  (N.constant true (.right n) ^ (j + 1) * (j.factorial : ℝ))) := by
  let r : ℝ := N.fastRadius
  let a : ℝ := B.amplitude
  let ρ : ℝ := a / r
  let e : ℝ := Real.exp (-q.re)
  let L : Fin S.left.count → ℕ := 0
  let R₀ : Fin S.right.count → ℕ := 0
  let Lset := boundedSideIndices S.left.count K
  let Rset := boundedSideIndices S.right.count K
  let pureR : (Fin S.left.count → ℕ) → (Fin S.right.count → ℕ) → ℝ :=
    fun m n => if m = L then ρ *
      (N.majorant true (.left L) j n * r ^ additiveFastDegree n) else 0
  let pureL : (Fin S.left.count → ℕ) → (Fin S.right.count → ℕ) → ℝ :=
    fun m n => if n = R₀ then ρ *
      (N.majorant true (.right R₀) j m * r ^ additiveFastDegree m) else 0
  let mixedLRow : (Fin S.left.count → ℕ) → (Fin S.right.count → ℕ) → ℝ :=
    fun m n => (e * r ^ additiveFastDegree m) *
      (N.majorant true (.left m) j n * r ^ additiveFastDegree n)
  let mixedRRow : (Fin S.right.count → ℕ) → (Fin S.left.count → ℕ) → ℝ :=
    fun n m => (e * r ^ additiveFastDegree n) *
      (N.majorant true (.right n) j m * r ^ additiveFastDegree m)
  let mixedL : (Fin S.left.count → ℕ) → (Fin S.right.count → ℕ) → ℝ :=
    fun m n => if m ∈ Lset then mixedLRow m n else 0
  let mixedR : (Fin S.left.count → ℕ) → (Fin S.right.count → ℕ) → ℝ :=
    fun m n => if n ∈ Rset then mixedRRow n m else 0
  let pairBound : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) → ℝ :=
    fun p => pureR p.1 p.2 + pureL p.1 p.2 + mixedL p.1 p.2 + mixedR p.1 p.2
  let pairTerm : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) → ℂ :=
    fun p => layerTransformTerm N K j x (layerFastProfile S q D w) (Fin.append p.1 p.2)
  have hr : 0 < r := N.fast_positive
  have ha : 0 ≤ a := B.amplitude_positive.le
  have har : a ≤ r := by
    have hroom : 16 * a < r := by
      have hmin : min S.profileRadius (min R.fastRadius N.fastRadius) ≤ N.fastRadius :=
        (min_le_right _ _).trans (min_le_right _ _)
      exact lt_of_lt_of_le B.amplitude_room hmin
    nlinarith
  have hρ : 0 ≤ ρ := div_nonneg ha hr.le
  have hL0 : L ∈ Lset := by simp [Lset, L, boundedSideIndices]
  have hR0 : R₀ ∈ Rset := by simp [Rset, R₀, boundedSideIndices]
  have hPureRRows : ∀ m ∈ ({L} : Finset (Fin S.left.count → ℕ)),
      Summable (fun n => ρ *
        (N.majorant true (.left L) j n * r ^ additiveFastDegree n)) := by
    intro m hm
    have hm0 : m = L := Finset.mem_singleton.mp hm
    subst m
    simpa [LayerTailRequest.dimension] using (N.summable true (.left L) j).mul_left ρ
  have hPureLRows : ∀ n ∈ ({R₀} : Finset (Fin S.right.count → ℕ)),
      Summable (fun m => ρ *
        (N.majorant true (.right R₀) j m * r ^ additiveFastDegree m)) := by
    intro n hn
    have hn0 : n = R₀ := Finset.mem_singleton.mp hn
    subst n
    simpa [LayerTailRequest.dimension] using (N.summable true (.right R₀) j).mul_left ρ
  have hMixedLRows : ∀ m ∈ Lset, Summable (fun n => mixedLRow m n) := by
    intro m hm
    simpa [mixedLRow, r, e, LayerTailRequest.dimension] using
      (N.summable true (.left m) j).mul_left (Real.exp (-q.re) * N.fastRadius ^ additiveFastDegree m)
  have hMixedRRows : ∀ n ∈ Rset, Summable (fun m => mixedRRow n m) := by
    intro n hn
    simpa [mixedRRow, r, e, LayerTailRequest.dimension] using
      (N.summable true (.right n) j).mul_left (Real.exp (-q.re) * N.fastRadius ^ additiveFastDegree n)
  have hPureR : Summable (fun p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) => pureR p.1 p.2) := by
    simpa [pureR, Finset.mem_singleton, LayerTailRequest.dimension] using
      (summable_finiteRows_left {L}
        (fun _ n => ρ * (N.majorant true (.left L) j n * r ^ additiveFastDegree n))
        hPureRRows)
  have hPureL : Summable (fun p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) => pureL p.1 p.2) := by
    simpa [pureL, Finset.mem_singleton, LayerTailRequest.dimension] using
      (summable_finiteRows_right {R₀}
        (fun _ m => ρ * (N.majorant true (.right R₀) j m * r ^ additiveFastDegree m))
        hPureLRows)
  have hMixedL : Summable (fun p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) => mixedL p.1 p.2) := by
    simpa [mixedL] using (summable_finiteRows_left Lset mixedLRow hMixedLRows)
  have hMixedR : Summable (fun p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) => mixedR p.1 p.2) := by
    simpa [mixedR] using (summable_finiteRows_right Rset mixedRRow hMixedRRows)
  have hPairBound : Summable pairBound := by
    dsimp [pairBound]
    exact ((hPureR.add hPureL).add hMixedL).add hMixedR
  have hPureRUpper :
      ∑' p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ), pureR p.1 p.2 ≤
        ρ * (N.constant true (.left 0) ^ (j + 1) * (j.factorial : ℝ)) := by
    have hRows := tsum_finiteRows_left_le {L}
      (fun (_ : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ) =>
        ρ * (N.majorant true (.left L) j n * r ^ additiveFastDegree n))
      (fun _ => ρ * (N.constant true (.left L) ^ (j + 1) * (j.factorial : ℝ)))
      hPureRRows (by
        intro m hm
        have hm0 : m = L := Finset.mem_singleton.mp hm
        subst m
        have hbase : Summable (fun n : Fin S.right.count → ℕ =>
            N.majorant true (.left L) j n * N.fastRadius ^ additiveFastDegree n) := by
          simpa [LayerTailRequest.dimension] using N.summable true (.left L) j
        rw [Summable.tsum_mul_left ρ hbase]
        exact mul_le_mul_of_nonneg_left
          (by simpa [LayerTailRequest.dimension] using N.gevrey true (.left L) j) hρ)
    simpa [pureR, L, LayerTailRequest.dimension] using hRows
  have hPureLUpper :
      ∑' p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ), pureL p.1 p.2 ≤
        ρ * (N.constant true (.right 0) ^ (j + 1) * (j.factorial : ℝ)) := by
    have hRows := tsum_finiteRows_right_le {R₀}
      (fun (_ : Fin S.right.count → ℕ) (m : Fin S.left.count → ℕ) =>
        ρ * (N.majorant true (.right R₀) j m * r ^ additiveFastDegree m))
      (fun _ => ρ * (N.constant true (.right R₀) ^ (j + 1) * (j.factorial : ℝ)))
      hPureLRows (by
        intro n hn
        have hn0 : n = R₀ := Finset.mem_singleton.mp hn
        subst n
        have hbase : Summable (fun m : Fin S.left.count → ℕ =>
            N.majorant true (.right R₀) j m * N.fastRadius ^ additiveFastDegree m) := by
          simpa [LayerTailRequest.dimension] using N.summable true (.right R₀) j
        rw [Summable.tsum_mul_left ρ hbase]
        exact mul_le_mul_of_nonneg_left
          (by simpa [LayerTailRequest.dimension] using N.gevrey true (.right R₀) j) hρ)
    simpa [pureL, R₀, LayerTailRequest.dimension] using hRows
  have hMixedLUpper :
      ∑' p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ), mixedL p.1 p.2 ≤
        ∑ m ∈ Lset, e * r ^ additiveFastDegree m *
          (N.constant true (.left m) ^ (j + 1) * (j.factorial : ℝ)) := by
    apply tsum_finiteRows_left_le Lset mixedLRow
      (fun m => e * r ^ additiveFastDegree m *
        (N.constant true (.left m) ^ (j + 1) * (j.factorial : ℝ))) hMixedLRows
    intro m hm
    have hbase : Summable (fun n : Fin S.right.count → ℕ =>
        N.majorant true (.left m) j n * N.fastRadius ^ additiveFastDegree n) := by
      simpa [LayerTailRequest.dimension] using N.summable true (.left m) j
    have hgev : (∑' n : Fin S.right.count → ℕ,
        N.majorant true (.left m) j n * N.fastRadius ^ additiveFastDegree n) ≤
        N.constant true (.left m) ^ (j + 1) * (j.factorial : ℝ) := by
      simpa [LayerTailRequest.dimension] using N.gevrey true (.left m) j
    change (∑' n : Fin S.right.count → ℕ, (e * r ^ additiveFastDegree m) *
      (N.majorant true (.left m) j n * N.fastRadius ^ additiveFastDegree n)) ≤ _
    rw [Summable.tsum_mul_left (e * r ^ additiveFastDegree m) hbase]
    exact mul_le_mul_of_nonneg_left hgev
      (mul_nonneg (Real.exp_pos _).le (pow_nonneg hr.le _))
  have hMixedRUpper :
      ∑' p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ), mixedR p.1 p.2 ≤
        ∑ n ∈ Rset, e * r ^ additiveFastDegree n *
          (N.constant true (.right n) ^ (j + 1) * (j.factorial : ℝ)) := by
    apply tsum_finiteRows_right_le Rset mixedRRow
      (fun n => e * r ^ additiveFastDegree n *
        (N.constant true (.right n) ^ (j + 1) * (j.factorial : ℝ))) hMixedRRows
    intro n hn
    have hbase : Summable (fun m : Fin S.left.count → ℕ =>
        N.majorant true (.right n) j m * N.fastRadius ^ additiveFastDegree m) := by
      simpa [LayerTailRequest.dimension] using N.summable true (.right n) j
    have hgev : (∑' m : Fin S.left.count → ℕ,
        N.majorant true (.right n) j m * N.fastRadius ^ additiveFastDegree m) ≤
        N.constant true (.right n) ^ (j + 1) * (j.factorial : ℝ) := by
      simpa [LayerTailRequest.dimension] using N.gevrey true (.right n) j
    change (∑' m : Fin S.left.count → ℕ, (e * r ^ additiveFastDegree n) *
      (N.majorant true (.right n) j m * N.fastRadius ^ additiveFastDegree m)) ≤ _
    rw [Summable.tsum_mul_left (e * r ^ additiveFastDegree n) hbase]
    exact mul_le_mul_of_nonneg_left hgev
      (mul_nonneg (Real.exp_pos _).le (pow_nonneg hr.le _))
  have hNonnegParts : ∀ p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ),
      0 ≤ pureR p.1 p.2 ∧ 0 ≤ pureL p.1 p.2 ∧
      0 ≤ mixedL p.1 p.2 ∧ 0 ≤ mixedR p.1 p.2 := by
    rintro ⟨m, n⟩
    have hmajL0 := N.majorant_nonnegative true (.left L) j n
    have hmajR0 := N.majorant_nonnegative true (.right R₀) j m
    have hmajL := N.majorant_nonnegative true (.left m) j n
    have hmajR := N.majorant_nonnegative true (.right n) j m
    constructor
    · simp only [pureR]
      split_ifs <;> positivity
    constructor
    · simp only [pureL]
      split_ifs <;> positivity
    constructor
    · simp only [mixedL]
      split_ifs <;> positivity
    · simp only [mixedR]
      split_ifs <;> positivity
  have hPairBoundNonneg : ∀ p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ),
      0 ≤ pairBound p := by
    intro p
    rcases hNonnegParts p with ⟨h₁, h₂, h₃, h₄⟩
    dsimp [pairBound]
    positivity
  have hDom : ∀ p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ),
      ‖pairTerm p‖ ≤ pairBound p := by
    rintro ⟨m, n⟩
    by_cases hm : m = L
    · subst m
      by_cases hn : n = R₀
      · subst n
        have hbal : layerImbalance S (0 : LayerFastIndex S) = 0 := by
          simp [layerImbalance, layerLeftCharge, layerRightCharge]
        have hzero := N.equations.transform_balanced j 0 x hx hbal
        have happend := layerAppend_zero_zero S
        have hterm : layerTransformTerm N K j x (layerFastProfile S q D w)
            (Fin.append L R₀) = 0 := by
          have hzero' : N.transform j (Fin.append L R₀) x = 0 := by
            simpa [L, R₀, layerAppend_zero_zero S] using hzero
          by_cases hc : chargeRetained S K (Fin.append L R₀)
          · simp only [layerTransformTerm, hc, if_true, hzero', zero_mul]
          · simp only [layerTransformTerm, hc, if_false]
        simpa [pairTerm, L, R₀, hterm] using hPairBoundNonneg (L, R₀)
      · have hret : chargeRetained S K (Fin.append L n) := by
          change layerLeftCharge S (Fin.append L n) ≤ K ∨ _
          left
          rw [layerLeftCharge_append]
          simp [L]
        have hcoeff : ‖N.transform j (Fin.append L n) x‖ ≤
            N.majorant true (.left L) j n := by
          simpa [LayerTailRequest.index] using N.majorizes true (.left L) j n x hx
        have hmono := layerFastProfile_monomial_norm_le w hw hD hDq (Fin.append L n)
        have hmaj0 : 0 ≤ N.majorant true (.left L) j n :=
          N.majorant_nonnegative true (.left L) j n
        have hdeg : 1 ≤ additiveFastDegree (Fin.append L n) := by
          have hnpos := additiveFastDegree_pos_of_ne_zero hn
          simp [additiveFastDegree_append_layer, L]
          omega
        have hpower := pow_le_scaled_pow ha hr har hdeg
        have hpower' : a ^ additiveFastDegree (Fin.append L n) ≤
            ρ * r ^ additiveFastDegree n := by
            have hdegL : additiveFastDegree (Fin.append L n) = additiveFastDegree n := by
              have h0 : additiveFastDegree L = 0 := by simp [L, additiveFastDegree]
              rw [additiveFastDegree_append_layer, h0, zero_add]
            rw [hdegL] at hpower ⊢
            simpa only [ρ, r] using hpower
        have hprod : ‖N.transform j (Fin.append L n) x *
            fastMonomial (layerFastProfile S q D w) (Fin.append L n)‖ ≤
              ρ * (N.majorant true (.left L) j n * r ^ additiveFastDegree n) := by
          rw [norm_mul]
          calc
            ‖N.transform j (Fin.append L n) x‖ *
                ‖fastMonomial (layerFastProfile S q D w) (Fin.append L n)‖ ≤
                  N.majorant true (.left L) j n *
                    ‖fastMonomial (layerFastProfile S q D w) (Fin.append L n)‖ :=
              mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
            _ ≤ N.majorant true (.left L) j n *
                  (a ^ additiveFastDegree (Fin.append L n)) :=
              mul_le_mul_of_nonneg_left hmono hmaj0
            _ ≤ N.majorant true (.left L) j n *
                  (ρ * r ^ additiveFastDegree n) :=
              mul_le_mul_of_nonneg_left hpower' hmaj0
            _ = ρ * (N.majorant true (.left L) j n * r ^ additiveFastDegree n) := by ring
        have hfirst : ‖pairTerm (L, n)‖ ≤ pureR L n := by
          simpa [pairTerm, layerTransformTerm, hret, pureR, L] using hprod
        have hrest : 0 ≤ pureL L n + mixedL L n + mixedR L n := by
          have hp := hNonnegParts (L, n)
          rcases hp with ⟨_, h₂, h₃, h₄⟩
          positivity
        calc
          ‖pairTerm (L, n)‖ ≤ pureR L n := hfirst
          _ ≤ pureR L n + (pureL L n + mixedL L n + mixedR L n) :=
            le_add_of_nonneg_right hrest
          _ = pairBound (L, n) := by ring
    · by_cases hn : n = R₀
      · subst n
        have hret : chargeRetained S K (Fin.append m R₀) := by
          change _ ∨ layerRightCharge S (Fin.append m R₀) ≤ K
          right
          rw [layerRightCharge_append]
          simp [R₀]
        have hcoeff : ‖N.transform j (Fin.append m R₀) x‖ ≤
            N.majorant true (.right R₀) j m := by
          simpa [LayerTailRequest.index] using N.majorizes true (.right R₀) j m x hx
        have hmono := layerFastProfile_monomial_norm_le w hw hD hDq (Fin.append m R₀)
        have hmaj0 : 0 ≤ N.majorant true (.right R₀) j m :=
          N.majorant_nonnegative true (.right R₀) j m
        have hdeg : 1 ≤ additiveFastDegree (Fin.append m R₀) := by
          have hmpos := additiveFastDegree_pos_of_ne_zero hm
          simp [additiveFastDegree_append_layer, R₀]
          omega
        have hpower := pow_le_scaled_pow ha hr har hdeg
        have hpower' : a ^ additiveFastDegree (Fin.append m R₀) ≤
            ρ * r ^ additiveFastDegree m := by
            have hdegR : additiveFastDegree (Fin.append m R₀) = additiveFastDegree m := by
              have h0 : additiveFastDegree R₀ = 0 := by simp [R₀, additiveFastDegree]
              rw [additiveFastDegree_append_layer, h0, add_zero]
            rw [hdegR] at hpower ⊢
            simpa only [ρ, r] using hpower
        have hprod : ‖N.transform j (Fin.append m R₀) x *
            fastMonomial (layerFastProfile S q D w) (Fin.append m R₀)‖ ≤
              ρ * (N.majorant true (.right R₀) j m * r ^ additiveFastDegree m) := by
          rw [norm_mul]
          calc
            ‖N.transform j (Fin.append m R₀) x‖ *
                ‖fastMonomial (layerFastProfile S q D w) (Fin.append m R₀)‖ ≤
                  N.majorant true (.right R₀) j m *
                    ‖fastMonomial (layerFastProfile S q D w) (Fin.append m R₀)‖ :=
              mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
            _ ≤ N.majorant true (.right R₀) j m *
                  a ^ additiveFastDegree (Fin.append m R₀) :=
              mul_le_mul_of_nonneg_left hmono hmaj0
            _ ≤ N.majorant true (.right R₀) j m *
                  (ρ * r ^ additiveFastDegree m) :=
              mul_le_mul_of_nonneg_left hpower' hmaj0
            _ = ρ * (N.majorant true (.right R₀) j m * r ^ additiveFastDegree m) := by ring
        have hfirst : ‖pairTerm (m, R₀)‖ ≤ pureL m R₀ := by
          simpa [pairTerm, layerTransformTerm, hret, pureL, R₀] using hprod
        have hrest : 0 ≤ pureR m R₀ + mixedL m R₀ + mixedR m R₀ := by
          rcases hNonnegParts (m, R₀) with ⟨h₁, _, h₃, h₄⟩
          positivity
        calc
          ‖pairTerm (m, R₀)‖ ≤ pureL m R₀ := hfirst
          _ ≤ pureL m R₀ + (pureR m R₀ + mixedL m R₀ + mixedR m R₀) :=
            le_add_of_nonneg_right hrest
          _ = pairBound (m, R₀) := by ring
      · by_cases hret : chargeRetained S K (Fin.append m n)
        · change layerLeftCharge S (Fin.append m n) ≤ K ∨
            layerRightCharge S (Fin.append m n) ≤ K at hret
          rcases hret with hleft | hright
          · have hretL : chargeRetained S K (Fin.append m n) := Or.inl hleft
            have hmL : m ∈ Lset := by
              rw [mem_boundedSideIndices]
              intro i
              have hc := sideCoordinate_le_charge (C := S.left) m i
              rw [layerLeftCharge_append] at hleft
              exact (hc.trans hleft)
            have hcoeff : ‖N.transform j (Fin.append m n) x‖ ≤
                N.majorant true (.left m) j n := by
              simpa [LayerTailRequest.index] using N.majorizes true (.left m) j n x hx
            have hmono := layerFastProfile_mixed_monomial_norm_le w hw ha hD hDq m n
              (by simpa using hm) (by simpa using hn)
            have hmaj0 : 0 ≤ N.majorant true (.left m) j n :=
              N.majorant_nonnegative true (.left m) j n
            have hdeg : additiveFastDegree (Fin.append m n) =
                additiveFastDegree m + additiveFastDegree n := additiveFastDegree_append_layer m n
            have hpow : a ^ additiveFastDegree (Fin.append m n) ≤
                r ^ additiveFastDegree m * r ^ additiveFastDegree n := by
              calc
                a ^ additiveFastDegree (Fin.append m n) ≤
                    r ^ additiveFastDegree (Fin.append m n) :=
                  pow_le_pow_left₀ ha har _
                _ = r ^ additiveFastDegree m * r ^ additiveFastDegree n := by
                  rw [hdeg, pow_add]
            have hprod : ‖N.transform j (Fin.append m n) x *
                fastMonomial (layerFastProfile S q D w) (Fin.append m n)‖ ≤ mixedLRow m n := by
              rw [norm_mul]
              calc
                ‖N.transform j (Fin.append m n) x‖ *
                    ‖fastMonomial (layerFastProfile S q D w) (Fin.append m n)‖ ≤
                      N.majorant true (.left m) j n *
                        ‖fastMonomial (layerFastProfile S q D w) (Fin.append m n)‖ :=
                  mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
                _ ≤ N.majorant true (.left m) j n *
                    (a ^ additiveFastDegree (Fin.append m n) * ‖Complex.exp (-q)‖) :=
                  mul_le_mul_of_nonneg_left hmono hmaj0
                _ ≤ N.majorant true (.left m) j n *
                    (r ^ additiveFastDegree m * r ^ additiveFastDegree n * e) := by
                  apply mul_le_mul_of_nonneg_left
                  simpa [e, Complex.norm_exp] using
                    mul_le_mul_of_nonneg_right hpow (norm_nonneg (Complex.exp (-q)))
                  exact hmaj0
                _ = mixedLRow m n := by
                  simp [mixedLRow, e, r]
                  ring
            have hfirst : ‖pairTerm (m, n)‖ ≤ mixedL m n := by
              simpa [pairTerm, layerTransformTerm, hretL, mixedL, hmL] using hprod
            have hrest : 0 ≤ pureR m n + pureL m n + mixedR m n := by
              rcases hNonnegParts (m, n) with ⟨h₁, h₂, _, h₄⟩
              positivity
            dsimp [pairBound]
            nlinarith [hfirst, hrest]
          · have hretR : chargeRetained S K (Fin.append m n) := Or.inr hright
            have hnR : n ∈ Rset := by
              rw [mem_boundedSideIndices]
              intro i
              have hc := sideCoordinate_le_charge (C := S.right) n i
              rw [layerRightCharge_append] at hright
              exact (hc.trans hright)
            have hcoeff : ‖N.transform j (Fin.append m n) x‖ ≤
                N.majorant true (.right n) j m := by
              simpa [LayerTailRequest.index] using N.majorizes true (.right n) j m x hx
            have hmono := layerFastProfile_mixed_monomial_norm_le w hw ha hD hDq m n
              (by simpa using hm) (by simpa using hn)
            have hmaj0 : 0 ≤ N.majorant true (.right n) j m :=
              N.majorant_nonnegative true (.right n) j m
            have hdeg : additiveFastDegree (Fin.append m n) =
                additiveFastDegree m + additiveFastDegree n := additiveFastDegree_append_layer m n
            have hpow : a ^ additiveFastDegree (Fin.append m n) ≤
                r ^ additiveFastDegree m * r ^ additiveFastDegree n := by
              calc
                a ^ additiveFastDegree (Fin.append m n) ≤
                    r ^ additiveFastDegree (Fin.append m n) :=
                  pow_le_pow_left₀ ha har _
                _ = r ^ additiveFastDegree m * r ^ additiveFastDegree n := by
                  rw [hdeg, pow_add]
            have hprod : ‖N.transform j (Fin.append m n) x *
                fastMonomial (layerFastProfile S q D w) (Fin.append m n)‖ ≤ mixedRRow n m := by
              rw [norm_mul]
              calc
                ‖N.transform j (Fin.append m n) x‖ *
                    ‖fastMonomial (layerFastProfile S q D w) (Fin.append m n)‖ ≤
                      N.majorant true (.right n) j m *
                        ‖fastMonomial (layerFastProfile S q D w) (Fin.append m n)‖ :=
                  mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
                _ ≤ N.majorant true (.right n) j m *
                    (a ^ additiveFastDegree (Fin.append m n) * ‖Complex.exp (-q)‖) :=
                  mul_le_mul_of_nonneg_left hmono hmaj0
                _ ≤ N.majorant true (.right n) j m *
                    (r ^ additiveFastDegree m * r ^ additiveFastDegree n * e) := by
                  apply mul_le_mul_of_nonneg_left
                  simpa [e, Complex.norm_exp] using
                    mul_le_mul_of_nonneg_right hpow (norm_nonneg (Complex.exp (-q)))
                  exact hmaj0
                _ = mixedRRow n m := by
                  simp [mixedRRow, e, r]
                  ring
            have hfirst : ‖pairTerm (m, n)‖ ≤ mixedR m n := by
              simpa [pairTerm, layerTransformTerm, hretR, mixedR, hnR] using hprod
            have hrest : 0 ≤ pureR m n + pureL m n + mixedL m n := by
              rcases hNonnegParts (m, n) with ⟨h₁, h₂, h₃, _⟩
              positivity
            dsimp [pairBound]
            nlinarith [hfirst, hrest]
        · simp [pairTerm, layerTransformTerm, hret]
          exact hPairBoundNonneg (m, n)
  have hNormPair : Summable (fun p : (Fin S.left.count → ℕ) ×
      (Fin S.right.count → ℕ) => ‖pairTerm p‖) := by
    apply Summable.of_norm_bounded hPairBound
    intro p
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (pairTerm p))]
    exact hDom p
  have hNormMu : Summable (fun μ => ‖layerTransformTerm N K j x
      (layerFastProfile S q D w) μ‖) := by
    have hcomp : Summable (fun μ => ‖pairTerm (layerFastIndexEquiv S μ)‖) :=
      (layerFastIndexEquiv S).summable_iff.mpr hNormPair
    have htermEq : ∀ μ, ‖layerTransformTerm N K j x (layerFastProfile S q D w) μ‖ =
        ‖pairTerm (layerFastIndexEquiv S μ)‖ := by
      intro μ
      have e1 : (layerFastIndexEquiv S μ).1 =
          (fun i : Fin S.left.count => μ (Fin.castAdd S.right.count i)) := rfl
      have e2 : (layerFastIndexEquiv S μ).2 =
          (fun i : Fin S.right.count => μ (Fin.natAdd S.left.count i)) := rfl
      simp only [pairTerm]
      rw [e1, e2, Fin.append_castAdd_natAdd (f := μ)]
    have hfun : (fun μ => ‖layerTransformTerm N K j x
        (layerFastProfile S q D w) μ‖) =
        (fun μ => ‖pairTerm (layerFastIndexEquiv S μ)‖) := funext htermEq
    rw [hfun]
    exact hcomp
  have hTsumEq :
      (∑' μ, ‖layerTransformTerm N K j x (layerFastProfile S q D w) μ‖) =
        ∑' p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ), ‖pairTerm p‖ := by
    have htermEq : ∀ μ, ‖layerTransformTerm N K j x (layerFastProfile S q D w) μ‖ =
        ‖pairTerm (layerFastIndexEquiv S μ)‖ := by
      intro μ
      have e1 : (layerFastIndexEquiv S μ).1 =
          (fun i : Fin S.left.count => μ (Fin.castAdd S.right.count i)) := rfl
      have e2 : (layerFastIndexEquiv S μ).2 =
          (fun i : Fin S.right.count => μ (Fin.natAdd S.left.count i)) := rfl
      simp only [pairTerm]
      rw [e1, e2, Fin.append_castAdd_natAdd (f := μ)]
    calc
      (∑' μ, ‖layerTransformTerm N K j x (layerFastProfile S q D w) μ‖) =
          ∑' μ, ‖pairTerm (layerFastIndexEquiv S μ)‖ := tsum_congr htermEq
      _ = ∑' p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ), ‖pairTerm p‖ :=
        (layerFastIndexEquiv S).tsum_eq (fun p => ‖pairTerm p‖)
  have hPairTsum :
      (∑' p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ), ‖pairTerm p‖) ≤
      (∑' p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ), pureR p.1 p.2) +
        (∑' p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ), pureL p.1 p.2) +
          (∑' p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ), mixedL p.1 p.2) +
            (∑' p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ), mixedR p.1 p.2) := by
    have h1 := hNormPair.tsum_le_tsum hDom hPairBound
    have hsplit : (∑' p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ), pairBound p) =
        ((∑' p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ), pureR p.1 p.2) +
          (∑' p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ), pureL p.1 p.2)) +
        ((∑' p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ), mixedL p.1 p.2) +
          (∑' p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ), mixedR p.1 p.2)) := by
      have hcongr : (∑' p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ), pairBound p) =
          ∑' p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ), ((pureR p.1 p.2 + pureL p.1 p.2) + (mixedL p.1 p.2 + mixedR p.1 p.2)) := by
        refine tsum_congr fun p => ?_
        simp only [pairBound]
        ring
      rw [hcongr, Summable.tsum_add (hPureR.add hPureL) (hMixedL.add hMixedR),
        Summable.tsum_add hPureR hPureL, Summable.tsum_add hMixedL hMixedR]
    calc
      (∑' p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ), ‖pairTerm p‖) ≤
          ∑' p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ), pairBound p := h1
      _ = _ := by rw [hsplit]; ring
  refine ⟨hNormMu, ?_⟩
  rw [hTsumEq]
  calc
    (∑' p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ), ‖pairTerm p‖) ≤
        (∑' p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ), pureR p.1 p.2) +
          (∑' p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ), pureL p.1 p.2) +
          (∑' p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ), mixedL p.1 p.2) +
          (∑' p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ), mixedR p.1 p.2) := hPairTsum
    _ ≤ ρ * (N.constant true (.left 0) ^ (j + 1) +
          N.constant true (.right 0) ^ (j + 1)) * (j.factorial : ℝ) +
        e * ((∑ m ∈ Lset, r ^ additiveFastDegree m *
          (N.constant true (.left m) ^ (j + 1) * (j.factorial : ℝ))) +
          (∑ n ∈ Rset, r ^ additiveFastDegree n *
                (N.constant true (.right n) ^ (j + 1) * (j.factorial : ℝ)))) := by
      have hleft :
          (∑ m ∈ Lset, e * r ^ additiveFastDegree m *
            (N.constant true (.left m) ^ (j + 1) * (j.factorial : ℝ))) =
            e * (∑ m ∈ Lset, r ^ additiveFastDegree m *
              (N.constant true (.left m) ^ (j + 1) * (j.factorial : ℝ))) := by
        calc
          _ = ∑ m ∈ Lset, e * (r ^ additiveFastDegree m *
                (N.constant true (.left m) ^ (j + 1) * (j.factorial : ℝ))) := by
              apply Finset.sum_congr rfl
              intro m hm
              ring
          _ = _ := by rw [Finset.mul_sum]
      have hright :
          (∑ n ∈ Rset, e * r ^ additiveFastDegree n *
            (N.constant true (.right n) ^ (j + 1) * (j.factorial : ℝ))) =
            e * (∑ n ∈ Rset, r ^ additiveFastDegree n *
              (N.constant true (.right n) ^ (j + 1) * (j.factorial : ℝ))) := by
        calc
          _ = ∑ n ∈ Rset, e * (r ^ additiveFastDegree n *
                (N.constant true (.right n) ^ (j + 1) * (j.factorial : ℝ))) := by
              apply Finset.sum_congr rfl
              intro n hn
              ring
          _ = _ := by rw [Finset.mul_sum]
      calc
        _ = ((∑' p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ), pureR p.1 p.2) +
              (∑' p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ), pureL p.1 p.2)) +
            ((∑' p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ), mixedL p.1 p.2) +
              (∑' p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ), mixedR p.1 p.2)) := by
                ring
        _ ≤ (ρ * (N.constant true (.left L) ^ (j + 1) * (j.factorial : ℝ)) +
              ρ * (N.constant true (.right R₀) ^ (j + 1) * (j.factorial : ℝ))) +
            ((∑ m ∈ Lset, e * r ^ additiveFastDegree m *
                (N.constant true (.left m) ^ (j + 1) * (j.factorial : ℝ))) +
              ∑ n ∈ Rset, e * r ^ additiveFastDegree n *
                (N.constant true (.right n) ^ (j + 1) * (j.factorial : ℝ))) := by
                exact add_le_add (add_le_add hPureRUpper hPureLUpper)
                  (add_le_add hMixedLUpper hMixedRUpper)
        _ = _ := by
          simp only [L, R₀]
          rw [hleft, hright]
          ring

/-- At one slow order, the retained part of the reduced transform on the layer profile is bounded by the pure
one-side Gevrey tails, small by the amplitude, plus the layer exponential times a Gevrey bound of the mixed rows. -/
theorem chargeTransform_order_bound {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} (B : LayerLibrarySize N)
    (hB : B.amplitude ≤ layerChargeAmplitude N) (K : ℕ) :
    ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ (j : ℕ) (q D : ℂ), 0 ≤ D.re → D.re ≤ q.re →
      ∀ w ∈ layerBoundedBox S B.amplitude B.inputRadius B.parameterRadius,
      ∀ x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter (4 * N.timeRadius)
        (4 * N.stateRadius) (4 * N.parameterRadius),
      Summable (fun μ : LayerFastIndex S => ‖if chargeRetained S K μ then
        N.transform j μ x * fastMonomial (layerFastProfile S q D w) μ else 0‖) ∧
      ∑' μ : LayerFastIndex S, ‖if chargeRetained S K μ then
        N.transform j μ x * fastMonomial (layerFastProfile S q D w) μ else 0‖ ≤
        (B.amplitude / N.fastRadius) *
            (N.constant true (.left 0) ^ (j + 1) + N.constant true (.right 0) ^ (j + 1)) *
            (j.factorial : ℝ) +
          Real.exp (-q.re) * M * C ^ (j + 1) * (j.factorial : ℝ) := by
  classical
  let Lset := boundedSideIndices S.left.count K
  let Rset := boundedSideIndices S.right.count K
  let CL := N.constant true (.left 0)
  let CR := N.constant true (.right 0)
  let C : ℝ := 1 + CL + CR +
    (∑ m ∈ Lset, N.constant true (.left m)) +
    ∑ n ∈ Rset, N.constant true (.right n)
  let M : ℝ := 1 +
    (∑ m ∈ Lset, N.fastRadius ^ additiveFastDegree m) +
    ∑ n ∈ Rset, N.fastRadius ^ additiveFastDegree n
  have hCL : 0 < CL := N.constant_positive true (.left 0)
  have hCR : 0 < CR := N.constant_positive true (.right 0)
  have hConstL : 0 ≤ ∑ m ∈ Lset, N.constant true (.left m) :=
    Finset.sum_nonneg fun m hm => (N.constant_positive true (.left m)).le
  have hConstR : 0 ≤ ∑ n ∈ Rset, N.constant true (.right n) :=
    Finset.sum_nonneg fun n hn => (N.constant_positive true (.right n)).le
  have hRadiusL : 0 ≤ ∑ m ∈ Lset, N.fastRadius ^ additiveFastDegree m :=
    Finset.sum_nonneg fun m hm => pow_nonneg N.fast_positive.le _
  have hRadiusR : 0 ≤ ∑ n ∈ Rset, N.fastRadius ^ additiveFastDegree n :=
    Finset.sum_nonneg fun n hn => pow_nonneg N.fast_positive.le _
  have hCpos : 0 < C := by
    dsimp [C, CL, CR]
    positivity
  have hCnonneg : 0 ≤ C := hCpos.le
  have hMpos : 0 < M := by
    dsimp [M]
    linarith
  have hMnonneg : 0 ≤ M := hMpos.le
  have hMass :
      (∑ m ∈ Lset, N.fastRadius ^ additiveFastDegree m) +
        ∑ n ∈ Rset, N.fastRadius ^ additiveFastDegree n ≤ M := by
    dsimp [M]
    linarith
  have hConstBoundL : ∀ m ∈ Lset, N.constant true (.left m) ≤ C := by
    intro m hm
    have hsingle : N.constant true (.left m) ≤
        ∑ m ∈ Lset, N.constant true (.left m) :=
      Finset.single_le_sum (fun m hm => (N.constant_positive true (.left m)).le) hm
    dsimp [C]
    nlinarith [hCL, hCR, hConstR]
  have hConstBoundR : ∀ n ∈ Rset, N.constant true (.right n) ≤ C := by
    intro n hn
    have hsingle : N.constant true (.right n) ≤
        ∑ n ∈ Rset, N.constant true (.right n) :=
      Finset.single_le_sum (fun n hn => (N.constant_positive true (.right n)).le) hn
    dsimp [C]
    nlinarith [hCL, hCR, hConstL]
  have hMixRowsBound : ∀ j : ℕ,
      (∑ m ∈ Lset, N.fastRadius ^ additiveFastDegree m *
          (N.constant true (.left m) ^ (j + 1) * (j.factorial : ℝ))) +
        (∑ n ∈ Rset, N.fastRadius ^ additiveFastDegree n *
          (N.constant true (.right n) ^ (j + 1) * (j.factorial : ℝ))) ≤
        M * C ^ (j + 1) * (j.factorial : ℝ) := by
    intro j
    have hLeftPow : ∀ m ∈ Lset,
        N.constant true (.left m) ^ (j + 1) ≤ C ^ (j + 1) := by
      intro m hm
      exact pow_le_pow_left₀ (N.constant_positive true (.left m)).le (hConstBoundL m hm) _
    have hRightPow : ∀ n ∈ Rset,
        N.constant true (.right n) ^ (j + 1) ≤ C ^ (j + 1) := by
      intro n hn
      exact pow_le_pow_left₀ (N.constant_positive true (.right n)).le (hConstBoundR n hn) _
    have hLeftSum :
        ∑ m ∈ Lset, N.fastRadius ^ additiveFastDegree m *
          (N.constant true (.left m) ^ (j + 1) * (j.factorial : ℝ)) ≤
          (∑ m ∈ Lset, N.fastRadius ^ additiveFastDegree m) *
            (C ^ (j + 1) * (j.factorial : ℝ)) := by
      calc
        ∑ m ∈ Lset, N.fastRadius ^ additiveFastDegree m *
            (N.constant true (.left m) ^ (j + 1) * (j.factorial : ℝ)) ≤
            ∑ m ∈ Lset, N.fastRadius ^ additiveFastDegree m *
              (C ^ (j + 1) * (j.factorial : ℝ)) :=
          Finset.sum_le_sum fun m hm => by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hLeftPow m hm) (Nat.cast_nonneg _))
              (pow_nonneg N.fast_positive.le _)
        _ = (∑ m ∈ Lset, N.fastRadius ^ additiveFastDegree m) *
            (C ^ (j + 1) * (j.factorial : ℝ)) := by rw [Finset.sum_mul]
    have hRightSum :
        ∑ n ∈ Rset, N.fastRadius ^ additiveFastDegree n *
          (N.constant true (.right n) ^ (j + 1) * (j.factorial : ℝ)) ≤
          (∑ n ∈ Rset, N.fastRadius ^ additiveFastDegree n) *
            (C ^ (j + 1) * (j.factorial : ℝ)) := by
      calc
        ∑ n ∈ Rset, N.fastRadius ^ additiveFastDegree n *
            (N.constant true (.right n) ^ (j + 1) * (j.factorial : ℝ)) ≤
            ∑ n ∈ Rset, N.fastRadius ^ additiveFastDegree n *
              (C ^ (j + 1) * (j.factorial : ℝ)) :=
          Finset.sum_le_sum fun n hn => by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hRightPow n hn) (Nat.cast_nonneg _))
              (pow_nonneg N.fast_positive.le _)
        _ = (∑ n ∈ Rset, N.fastRadius ^ additiveFastDegree n) *
            (C ^ (j + 1) * (j.factorial : ℝ)) := by rw [Finset.sum_mul]
    calc
      _ ≤ ((∑ m ∈ Lset, N.fastRadius ^ additiveFastDegree m) +
            ∑ n ∈ Rset, N.fastRadius ^ additiveFastDegree n) *
            (C ^ (j + 1) * (j.factorial : ℝ)) := by
              calc
                _ ≤ (∑ m ∈ Lset, N.fastRadius ^ additiveFastDegree m) *
                      (C ^ (j + 1) * (j.factorial : ℝ)) +
                    (∑ n ∈ Rset, N.fastRadius ^ additiveFastDegree n) *
                      (C ^ (j + 1) * (j.factorial : ℝ)) := add_le_add hLeftSum hRightSum
                _ = _ := by ring
      _ ≤ M * (C ^ (j + 1) * (j.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right hMass (by positivity)
      _ = M * C ^ (j + 1) * (j.factorial : ℝ) := by ring
  refine ⟨C, M, hCnonneg, hMnonneg, ?_⟩
  intro j q D hD hDq w hw x hx
  obtain ⟨hs, hb⟩ := layerTransformTerm_tsum_le B hB K j q D w hw x hx hD hDq
  refine ⟨by simpa only [layerTransformTerm] using hs, ?_⟩
  have hρ : 0 ≤ B.amplitude / N.fastRadius :=
    div_nonneg B.amplitude_positive.le N.fast_positive.le
  have hmain :
      (∑' μ, ‖layerTransformTerm N K j x (layerFastProfile S q D w) μ‖) ≤
        (B.amplitude / N.fastRadius) *
            (CL ^ (j + 1) + CR ^ (j + 1)) * (j.factorial : ℝ) +
          Real.exp (-q.re) *
            ((∑ m ∈ Lset, N.fastRadius ^ additiveFastDegree m *
                (N.constant true (.left m) ^ (j + 1) * (j.factorial : ℝ))) +
              ∑ n ∈ Rset, N.fastRadius ^ additiveFastDegree n *
                (N.constant true (.right n) ^ (j + 1) * (j.factorial : ℝ))) := by
    simpa only [CL, CR, Lset, Rset] using hb
  have := hMixRowsBound j
  have hexp : 0 ≤ Real.exp (-q.re) := (Real.exp_pos _).le
  calc
    (∑' μ, ‖if chargeRetained S K μ then
        N.transform j μ x * fastMonomial (layerFastProfile S q D w) μ else 0‖) =
        ∑' μ, ‖layerTransformTerm N K j x (layerFastProfile S q D w) μ‖ := by
      exact tsum_congr fun μ => by simp only [layerTransformTerm]
    _ ≤ (B.amplitude / N.fastRadius) *
            (CL ^ (j + 1) + CR ^ (j + 1)) * (j.factorial : ℝ) +
          Real.exp (-q.re) *
            ((∑ m ∈ Lset, N.fastRadius ^ additiveFastDegree m *
                (N.constant true (.left m) ^ (j + 1) * (j.factorial : ℝ))) +
              ∑ n ∈ Rset, N.fastRadius ^ additiveFastDegree n *
                (N.constant true (.right n) ^ (j + 1) * (j.factorial : ℝ))) := hmain
    _ ≤ (B.amplitude / N.fastRadius) *
            (N.constant true (.left 0) ^ (j + 1) + N.constant true (.right 0) ^ (j + 1)) *
            (j.factorial : ℝ) +
          Real.exp (-q.re) * M * C ^ (j + 1) * (j.factorial : ℝ) := by
      have hstep := mul_le_mul_of_nonneg_left this hexp
      calc
        _ ≤ (B.amplitude / N.fastRadius) *
              (CL ^ (j + 1) + CR ^ (j + 1)) * (j.factorial : ℝ) +
            Real.exp (-q.re) * (M * C ^ (j + 1) * (j.factorial : ℝ)) :=
          add_le_add le_rfl hstep
        _ = _ := by
          simp only [CL, CR]
          ring

end Hilbert16.OneRateLayers
