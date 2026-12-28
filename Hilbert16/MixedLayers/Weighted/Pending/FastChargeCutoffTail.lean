import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleMargin
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartStateArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientAnalytic
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChart
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputCoordinate
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputUnit
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.Pending.FastChargeCutoffTail.CauchyCoeff
import Hilbert16.MixedLayers.Weighted.Pending.FastChargeCutoffTail.DiskMargin
import Hilbert16.MixedLayers.Weighted.Pending.FastChargeCutoffTail.ExpLipschitz
import Hilbert16.MixedLayers.Weighted.Pending.FastChargeCutoffTail.UnitCongr
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
/-!
# Omitted charges of neighbouring cutoff charts

Two charts of the library with cutoffs `N ≤ N'` give charge terms that differ only through the charges at least `N`:
omitted output left charges, omitted input right charges and omitted balanced terms. Each carries the power
`D^{⌊N/ω⌋ - 1}` of the damping argument, so at actual endpoints (`D = e^{-ω L}`) the difference has size
`e^{-a N Re L}`, with the finite pole loss of the meromorphic endpoint operations.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {S : MixedSpec}

/-! ### Cutoff tail: auxiliary lemmas -/
open scoped ENNReal NNReal BigOperators Topology

section

section CutoffCopied

/-! ### Charge lattice divisibility and damping-step superadditivity -/

private theorem prod_den_mul_rat_eq_int {d : ℕ} (f : Fin d → ℚ) (i : Fin d) :
    ∃ z : ℤ, ((∏ j : Fin d, (f j).den : ℕ) : ℚ) * f i = (z : ℚ) := by
  obtain ⟨q_div, hq_div⟩ :=
    Finset.dvd_prod_of_mem (fun j => (f j).den) (Finset.mem_univ i)
  refine ⟨(f i).num * (q_div : ℤ), ?_⟩
  have hden : ((f i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (f i).den_ne_zero
  calc
    ((∏ j : Fin d, (f j).den : ℕ) : ℚ) * f i =
        (((f i).den * q_div : ℕ) : ℚ) * ((f i).num / (f i).den) := by
      rw [hq_div, (f i).num_div_den]
    _ = (((f i).num : ℚ) / ((f i).den : ℚ) * ((f i).den : ℚ)) * (q_div : ℚ) := by
      push_cast; ring
    _ = ((f i).num * (q_div : ℤ) : ℤ) := by
      rw [div_mul_cancel₀ _ hden]
      push_cast; ring

private def fastOmegaDen (Sp : MixedSpec) : ℕ :=
  (∏ j, (Sp.left.intercept j).den) * ∏ j, (Sp.right.intercept j).den

private theorem fastOmegaDen_pos (Sp : MixedSpec) : 0 < fastOmegaDen Sp := by
  unfold fastOmegaDen
  exact Nat.mul_pos
    (Finset.prod_pos fun j _ => (Sp.left.intercept j).den_pos)
    (Finset.prod_pos fun j _ => (Sp.right.intercept j).den_pos)

private theorem fastOmega_eq_inv_den (Sp : MixedSpec) :
    fastOmega Sp = 1 / (fastOmegaDen Sp : ℚ) := by
  unfold fastOmega fastOmegaDen
  push_cast
  rfl

private theorem leftCharge_mul_den_eq_int (Sp : MixedSpec) (μ : MixedFastIndex Sp) :
    ∃ z : ℤ, (fastOmegaDen Sp : ℚ) * mixedChartLeftCharge Sp μ = (z : ℚ) := by
  choose zL hzL using prod_den_mul_rat_eq_int Sp.left.intercept
  let pR : ℕ := ∏ j, (Sp.right.intercept j).den
  refine ⟨∑ j, zL j * (pR : ℤ) * (μ (Fin.castAdd Sp.right.count j) : ℤ), ?_⟩
  unfold mixedChartLeftCharge mixedLeftCost fastOmegaDen
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.mul_sum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h1 := hzL j
  calc
    (((∏ i, (Sp.left.intercept i).den) * pR : ℕ) : ℚ) *
        (Sp.left.intercept j * (μ (Fin.castAdd Sp.right.count j) : ℚ)) =
      (((∏ i, (Sp.left.intercept i).den : ℕ) : ℚ) * Sp.left.intercept j) *
        (pR : ℚ) * (μ (Fin.castAdd Sp.right.count j) : ℚ) := by
      push_cast; ring
    _ = ((zL j * (pR : ℤ) * (μ (Fin.castAdd Sp.right.count j) : ℤ) : ℤ) : ℚ) := by
      rw [h1]; push_cast; ring

private theorem rightCharge_mul_den_eq_int (Sp : MixedSpec) (μ : MixedFastIndex Sp) :
    ∃ z : ℤ, (fastOmegaDen Sp : ℚ) * mixedChartRightCharge Sp μ = (z : ℚ) := by
  choose zR hzR using prod_den_mul_rat_eq_int Sp.right.intercept
  let pL : ℕ := ∏ j, (Sp.left.intercept j).den
  refine ⟨∑ j, (pL : ℤ) * zR j * (μ (Fin.natAdd Sp.left.count j) : ℤ), ?_⟩
  unfold mixedChartRightCharge mixedRightCost fastOmegaDen
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.mul_sum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h1 := hzR j
  calc
    ((pL * ∏ i, (Sp.right.intercept i).den : ℕ) : ℚ) *
        (Sp.right.intercept j * (μ (Fin.natAdd Sp.left.count j) : ℚ)) =
      (pL : ℚ) * (((∏ i, (Sp.right.intercept i).den : ℕ) : ℚ) * Sp.right.intercept j) *
        (μ (Fin.natAdd Sp.left.count j) : ℚ) := by
      push_cast; ring
    _ = (((pL : ℤ) * zR j * (μ (Fin.natAdd Sp.left.count j) : ℤ) : ℤ) : ℚ) := by
      rw [h1]; push_cast; ring

private theorem fastDampingSteps_superadd (Sp : MixedSpec) (hSp : Sp.damped = true)
    (input : Bool) (μ₁ μ₂ : MixedFastIndex Sp) :
    fastDampingSteps Sp input μ₁ + fastDampingSteps Sp input μ₂ ≤
      fastDampingSteps Sp input (μ₁ + μ₂) := by
  have hdamped := Sp.damped_rates hSp
  have hω_pos : (0 : ℚ) < fastOmega Sp := by
    rw [fastOmega_eq_inv_den]
    have : (0 : ℚ) < (fastOmegaDen Sp : ℚ) := Nat.cast_pos.mpr (fastOmegaDen_pos Sp)
    positivity
  have hcharge_nonneg : ∀ ν : MixedFastIndex Sp,
      0 ≤ (if input then mixedChartRightCharge Sp ν else mixedChartLeftCharge Sp ν) := by
    intro ν
    cases input
    · simp only [Bool.false_eq_true, ↓reduceIte, mixedChartLeftCharge, mixedLeftCost]
      exact Finset.sum_nonneg fun j _ =>
        mul_nonneg (hdamped.1 j).2.1.le (Nat.cast_nonneg _)
    · simp only [↓reduceIte, mixedChartRightCharge, mixedRightCost]
      exact Finset.sum_nonneg fun j _ =>
        mul_nonneg (hdamped.2 j).2.1.le (Nat.cast_nonneg _)
  have hcharge_add :
      (if input then mixedChartRightCharge Sp (μ₁ + μ₂) else mixedChartLeftCharge Sp (μ₁ + μ₂)) =
        (if input then mixedChartRightCharge Sp μ₁ else mixedChartLeftCharge Sp μ₁) +
          (if input then mixedChartRightCharge Sp μ₂ else mixedChartLeftCharge Sp μ₂) := by
    cases input <;>
      simp [mixedChartLeftCharge, mixedChartRightCharge, mixedLeftCost, mixedRightCost,
        Pi.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]
  unfold fastDampingSteps
  rw [hcharge_add, add_div]
  have hx1 : (0 : ℚ) ≤ (if input then mixedChartRightCharge Sp μ₁ else mixedChartLeftCharge Sp μ₁) /
      fastOmega Sp := div_nonneg (hcharge_nonneg μ₁) hω_pos.le
  have hx2 : (0 : ℚ) ≤ (if input then mixedChartRightCharge Sp μ₂ else mixedChartLeftCharge Sp μ₂) /
      fastOmega Sp := div_nonneg (hcharge_nonneg μ₂) hω_pos.le
  apply Nat.le_floor
  push_cast
  exact add_le_add (Nat.floor_le hx1) (Nat.floor_le hx2)

private theorem one_le_fastDampingSteps_of_balanced_ne_zero (Sp : MixedSpec)
    (hSp : Sp.damped = true) (input : Bool) {μ : MixedFastIndex Sp}
    (hμ0 : μ ≠ 0) (hbal : mixedChartImbalance Sp μ = 0) :
    1 ≤ fastDampingSteps Sp input μ := by
  have hdamped := Sp.damped_rates hSp
  have hexists : ∃ i, μ i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hμ0 (funext hall)
  obtain ⟨i₀, hi₀⟩ := hexists
  have hpos_both : 0 < mixedChartLeftCharge Sp μ ∧ 0 < mixedChartRightCharge Sp μ := by
    have heq_charges : mixedChartRightCharge Sp μ = mixedChartLeftCharge Sp μ :=
      sub_eq_zero.mp hbal
    refine Fin.addCases (m := Sp.left.count) (n := Sp.right.count)
      (motive := fun i => μ i ≠ 0 → 0 < mixedChartLeftCharge Sp μ ∧ 0 < mixedChartRightCharge Sp μ)
      (fun j hj => ?_) (fun j hj => ?_) i₀ hi₀
    · have hterm_pos : (0 : ℚ) < Sp.left.intercept j * (μ (Fin.castAdd Sp.right.count j) : ℚ) :=
        mul_pos (hdamped.1 j).2.1 (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj))
      have hL : 0 < mixedChartLeftCharge Sp μ := by
        unfold mixedChartLeftCharge mixedLeftCost
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum
          (fun j' _ => mul_nonneg (hdamped.1 j').2.1.le (Nat.cast_nonneg _))
          (Finset.mem_univ j))
      exact ⟨hL, heq_charges.symm ▸ hL⟩
    · have hterm_pos : (0 : ℚ) < Sp.right.intercept j * (μ (Fin.natAdd Sp.left.count j) : ℚ) :=
        mul_pos (hdamped.2 j).2.1 (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj))
      have hR : 0 < mixedChartRightCharge Sp μ := by
        unfold mixedChartRightCharge mixedRightCost
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum
          (fun j' _ => mul_nonneg (hdamped.2 j').2.1.le (Nat.cast_nonneg _))
          (Finset.mem_univ j))
      exact ⟨heq_charges ▸ hR, hR⟩
  have hP_pos : (0 : ℚ) < (fastOmegaDen Sp : ℚ) := Nat.cast_pos.mpr (fastOmegaDen_pos Sp)
  unfold fastDampingSteps
  apply Nat.le_floor
  rw [Nat.cast_one, fastOmega_eq_inv_den, one_div, div_inv_eq_mul]
  cases input
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨zL, hzL⟩ := leftCharge_mul_den_eq_int Sp μ
    rw [mul_comm, hzL]
    have hz_pos : (0 : ℚ) < (zL : ℚ) := by rw [← hzL]; exact mul_pos hP_pos hpos_both.1
    have hz_int : 1 ≤ zL := by
      have : 0 < zL := by exact_mod_cast hz_pos
      omega
    exact_mod_cast hz_int
  · simp only [↓reduceIte]
    obtain ⟨zR, hzR⟩ := rightCharge_mul_den_eq_int Sp μ
    rw [mul_comm, hzR]
    have hz_pos : (0 : ℚ) < (zR : ℚ) := by rw [← hzR]; exact mul_pos hP_pos hpos_both.2
    have hz_int : 1 ≤ zR := by
      have : 0 < zR := by exact_mod_cast hz_pos
      omega
    exact_mod_cast hz_int

/-! ### Exact expansion of `mixedStateComposition` and additive constant split -/

private theorem coeff_pow_eq_zero_of_sum_lt {d : ℕ} (P : MvPolynomial (Fin d) ℂ)
    (hP0 : P.coeff 0 = 0) :
    ∀ (r : ℕ) (ν : Fin d →₀ ℕ), (∑ i, ν i) < r → (P ^ r).coeff ν = 0 := by
  intro r
  induction r with
  | zero =>
      intro ν hlt
      omega
  | succ r ih =>
      intro ν hlt
      rw [pow_succ, MvPolynomial.coeff_mul]
      apply Finset.sum_eq_zero
      intro q hq
      have hqadd : q.1 + q.2 = ν := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      have hsum : (∑ i, q.1 i) + (∑ i, q.2 i) = ∑ i, ν i := by
        rw [← hqadd]
        simp [Finset.sum_add_distrib]
      by_cases hq2 : q.2 = 0
      · rw [hq2, hP0, mul_zero]
      · have hexists : ∃ i₀ : Fin d, q.2 i₀ ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hq2
          ext i
          exact hall i
        obtain ⟨i₀, hi₀⟩ := hexists
        have hpos : 1 ≤ ∑ i, q.2 i :=
          (Nat.one_le_iff_ne_zero.mpr hi₀).trans
            (Finset.single_le_sum (fun i _ => Nat.zero_le (q.2 i)) (Finset.mem_univ i₀))
        rw [ih q.1 (by omega), zero_mul]

private theorem eval₂_last_monomial_local {d : ℕ} (P : MvPolynomial (Fin d) ℂ)
    (ν : Fin (d + 1) →₀ ℕ) (c : ℂ) :
    MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => if h : i.val < d then MvPolynomial.X ⟨i.val, h⟩ else P)
        (MvPolynomial.monomial ν c) =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))) c *
        P ^ ν (Fin.last d) := by
  classical
  let f : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))
  let g : Fin (d + 1) → MvPolynomial (Fin d) ℂ :=
    fun i => if h : i.val < d then MvPolynomial.X ⟨i.val, h⟩ else P
  have hcast (i : Fin d) : g (Fin.castSucc i) = MvPolynomial.X i := by simp [g]
  have hlast : g (Fin.last d) = P := by simp [g]
  have hmon : MvPolynomial.monomial f c =
      MvPolynomial.C c * ∏ i : Fin d, MvPolynomial.X i ^ ν (Fin.castSucc i) := by
    rw [MvPolynomial.monomial_eq]
    rw [Finsupp.prod_fintype f (fun i e => MvPolynomial.X i ^ e) (by intro i; simp)]
    simp [f, Finsupp.equivFunOnFinite]
  calc
    MvPolynomial.eval₂Hom MvPolynomial.C g (MvPolynomial.monomial ν c) =
        MvPolynomial.C c * (∏ i : Fin d, MvPolynomial.X i ^ ν (Fin.castSucc i)) *
          P ^ ν (Fin.last d) := by
      rw [MvPolynomial.eval₂Hom_monomial]
      rw [Finsupp.prod_fintype ν (fun i e => g i ^ e) (by intro i; simp)]
      rw [Fin.prod_univ_castSucc]
      simp only [hcast, hlast]
      ac_rfl
    _ = MvPolynomial.monomial f c * P ^ ν (Fin.last d) := by rw [← hmon]

private theorem mixedStateComposition_eq_sum_of_zero (Sp : MixedSpec)
    (G : MixedFastIndex Sp → ℂ → ℂ) {φ : MixedFastIndex Sp → ℂ} (hφ0 : φ 0 = 0)
    (μ : MixedFastIndex Sp) :
    mixedStateComposition Sp G φ μ =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.equivFunOnFinite.symm μ),
        ∑ r ∈ Finset.range (additiveFastDegree μ + 1),
          (iteratedDeriv r (G (fun i => p.1 i)) 0 / (r.factorial : ℂ)) *
            (finiteFastPolynomial (additiveFastDegree μ) φ ^ r).coeff p.2 := by
  classical
  let d := Sp.left.count + Sp.right.count
  let N₀ := additiveFastDegree μ
  let α₀ : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  let P : MvPolynomial (Fin d) ℂ := finiteFastPolynomial N₀ φ
  have hP0 : P.coeff 0 = 0 := by
    change (finiteFastPolynomial N₀ φ).coeff 0 = 0
    rw [Hilbert16.OneRateLayers.finiteFastPolynomial_coeff]
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finset.sum_const_zero, zero_le, ↓reduceIte]
    exact hφ0
  have hα₀_sum : (∑ i : Fin d, α₀ i) = N₀ :=
    Finset.sum_congr rfl fun i _ => by simp [α₀, Finsupp.equivFunOnFinite]
  let I : Finset (Fin (d + 1) → Fin (N₀ + 1)) :=
    (Finset.univ : Finset (Fin (d + 1) → Fin (N₀ + 1))).filter
      (fun v => (∑ i, (v i).val) ≤ N₀)
  let fastOf (v : Fin (d + 1) → Fin (N₀ + 1)) : Fin d →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (v (Fin.castSucc i)).val)
  let termPR (pr : ((Fin d →₀ ℕ) × (Fin d →₀ ℕ)) × ℕ) : ℂ :=
    (iteratedDeriv pr.2 (G (fun i => pr.1.1 i)) 0 / (pr.2.factorial : ℂ)) *
      (P ^ pr.2).coeff pr.1.2
  have hLHS : mixedStateComposition Sp G φ μ =
      ∑ v ∈ I.filter (fun v => fastOf v ≤ α₀),
        termPR ((fastOf v, α₀ - fastOf v), (v (Fin.last d)).val) := by
    change (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => if h : i.val < d then MvPolynomial.X ⟨i.val, h⟩ else P)
        (∑ v ∈ I, MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm (fun i => (v i).val))
          (iteratedDeriv (v (Fin.last d)).val
            (G (fun i => (v (Fin.castAdd 1 i)).val)) 0 /
              ((v (Fin.last d)).val.factorial : ℂ)))).coeff α₀ = _
    rw [map_sum, MvPolynomial.coeff_sum]
    conv_rhs => rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    rw [eval₂_last_monomial_local, MvPolynomial.coeff_monomial_mul']
    have heq_f : Finsupp.equivFunOnFinite.symm
        (fun i : Fin d => (Finsupp.equivFunOnFinite.symm (fun j => (v j).val)) (Fin.castSucc i)) =
        fastOf v := by
      ext i
      simp [fastOf, Finsupp.equivFunOnFinite]
    have heq_last : (Finsupp.equivFunOnFinite.symm (fun j => (v j).val)) (Fin.last d) =
        (v (Fin.last d)).val := by
      simp [Finsupp.equivFunOnFinite]
    have heq_G : (fun i : Fin d => (v (Fin.castAdd 1 i)).val) =
        (fun i : Fin d => (fastOf v) i) := by
      funext i
      simp [fastOf, Finsupp.equivFunOnFinite, Fin.castSucc]
    rw [heq_f, heq_last, heq_G]
  let J : Finset (((Fin d →₀ ℕ) × (Fin d →₀ ℕ)) × ℕ) :=
    (Finset.HasAntidiagonal.antidiagonal α₀ ×ˢ Finset.range (N₀ + 1)).filter
      (fun pr => (∑ i, pr.1.1 i) + pr.2 ≤ N₀)
  have hRHS : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal α₀,
      ∑ r ∈ Finset.range (N₀ + 1), termPR (p, r)) = ∑ pr ∈ J, termPR pr := by
    rw [← Finset.sum_product', Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro pr hpr
    by_cases hle : (∑ i, pr.1.1 i) + pr.2 ≤ N₀
    · simp [hle]
    · simp only [hle, ↓reduceIte]
      have hanti : pr.1.1 + pr.1.2 = α₀ :=
        Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_product.mp hpr).1
      have hsum : (∑ i, pr.1.1 i) + (∑ i, pr.1.2 i) = N₀ := by
        rw [← hα₀_sum, ← hanti]
        simp [Finset.sum_add_distrib]
      have hlt : (∑ i, pr.1.2 i) < pr.2 := by omega
      simp [termPR, coeff_pow_eq_zero_of_sum_lt P hP0 pr.2 pr.1.2 hlt]
  rw [hLHS]
  change _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal α₀,
    ∑ r ∈ Finset.range (N₀ + 1), termPR (p, r)
  rw [hRHS]
  refine Finset.sum_bij'
    (fun v _ => ((fastOf v, α₀ - fastOf v), (v (Fin.last d)).val))
    (fun pr hpr =>
      have hpr_le : (∑ i, pr.1.1 i) + pr.2 ≤ N₀ := (Finset.mem_filter.mp hpr).2
      Fin.snoc
        (fun i : Fin d => ⟨pr.1.1 i, Nat.lt_succ_of_le
          ((Finset.single_le_sum (fun j _ => Nat.zero_le (pr.1.1 j)) (Finset.mem_univ i)).trans
            (by omega))⟩)
        ⟨pr.2, Nat.lt_succ_of_le (by omega)⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨hvI, hv_le⟩ := Finset.mem_filter.mp hv
    have hv_sum : (∑ i, (v i).val) ≤ N₀ := (Finset.mem_filter.mp hvI).2
    have hv_split : (∑ i : Fin d, (fastOf v) i) + (v (Fin.last d)).val ≤ N₀ := by
      have h1 : (∑ i : Fin d, (fastOf v) i) = ∑ i : Fin d, (v (Fin.castSucc i)).val := by
        apply Finset.sum_congr rfl
        intro i _; simp [fastOf, Finsupp.equivFunOnFinite]
      rw [h1, ← Fin.sum_univ_castSucc (f := fun j => (v j).val)]
      exact hv_sum
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hv_split⟩
    · exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_tsub_cancel_of_le hv_le)
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by omega))
  · intro pr hpr
    obtain ⟨hpr_prod, hpr_le⟩ := Finset.mem_filter.mp hpr
    have hanti : pr.1.1 + pr.1.2 = α₀ :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_product.mp hpr_prod).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [Fin.sum_univ_castSucc]
      simpa [Fin.snoc_castSucc, Fin.snoc_last] using hpr_le
    · intro i
      have hi : pr.1.1 i + pr.1.2 i = α₀ i := by
        simpa [Finsupp.add_apply] using congrArg (fun u : Fin d →₀ ℕ => u i) hanti
      simp only [fastOf, Finsupp.coe_equivFunOnFinite_symm, Fin.snoc_castSucc]
      omega
  · intro v _
    funext j
    refine Fin.lastCases ?_ ?_ j
    · apply Fin.ext; simp [Fin.snoc_last]
    · intro i; apply Fin.ext; simp [fastOf, Finsupp.equivFunOnFinite, Fin.snoc_castSucc]
  · intro pr hpr
    have hanti : pr.1.1 + pr.1.2 = α₀ :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp
        (Finset.mem_product.mp (Finset.mem_filter.mp hpr).1).1
    have hfast_eq : fastOf (Fin.snoc
        (fun i : Fin d => ⟨pr.1.1 i, Nat.lt_succ_of_le
          ((Finset.single_le_sum (fun j _ => Nat.zero_le (pr.1.1 j)) (Finset.mem_univ i)).trans
            (by have := (Finset.mem_filter.mp hpr).2; omega))⟩)
        ⟨pr.2, Nat.lt_succ_of_le (by have := (Finset.mem_filter.mp hpr).2; omega)⟩) = pr.1.1 := by
      ext i
      simp [fastOf, Finsupp.equivFunOnFinite, Fin.snoc_castSucc]
    ext1
    · ext1
      · exact hfast_eq
      · change _ - fastOf _ = pr.1.2
        rw [hfast_eq, ← hanti, add_tsub_cancel_left]
    · simp [Fin.snoc_last]
  · intro v _; rfl

private theorem iteratedDeriv_eq_of_eqOn_open {f₁ f₂ : ℂ → ℂ} {V : Set ℂ}
    (hV : IsOpen V) (hEq : V.EqOn f₁ f₂) :
    ∀ r, ∀ z ∈ V, iteratedDeriv r f₁ z = iteratedDeriv r f₂ z := by
  intro r
  induction r with
  | zero =>
      intro z hz
      simpa using hEq hz
  | succ r ih =>
      intro z hz
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      exact Filter.EventuallyEq.deriv_eq
        (Filter.eventuallyEq_of_mem (hV.mem_nhds hz) (fun w hw => ih w hw))

private theorem iteratedDeriv_add_const_at_zero (f₀ : ℂ → ℂ) (c₀ : ℂ) (r : ℕ) :
    iteratedDeriv r (fun z => f₀ z + c₀) 0 =
      iteratedDeriv r f₀ 0 + if r = 0 then c₀ else 0 := by
  cases r with
  | zero => simp
  | succ r => simp [iteratedDeriv_succ']

private theorem mixedStateComposition_add_const_of_open (Sp : MixedSpec)
    {G₁ G₀ : MixedFastIndex Sp → ℂ → ℂ} {I_const : MixedFastIndex Sp → ℂ}
    {φ : MixedFastIndex Sp → ℂ} (hφ0 : φ 0 = 0) {V : Set ℂ} (hV : IsOpen V) (h0V : (0 : ℂ) ∈ V)
    (hG : ∀ κ, ∀ z ∈ V, G₁ κ z = G₀ κ z + I_const κ) (μ : MixedFastIndex Sp) :
    mixedStateComposition Sp G₁ φ μ = mixedStateComposition Sp G₀ φ μ + I_const μ := by
  classical
  let d := Sp.left.count + Sp.right.count
  let N₀ := additiveFastDegree μ
  let α₀ : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  let P : MvPolynomial (Fin d) ℂ := finiteFastPolynomial N₀ φ
  rw [mixedStateComposition_eq_sum_of_zero Sp G₁ hφ0 μ,
    mixedStateComposition_eq_sum_of_zero Sp G₀ hφ0 μ]
  have hterm (p : (Fin d →₀ ℕ) × (Fin d →₀ ℕ)) (r : ℕ) :
      (iteratedDeriv r (G₁ (fun i => p.1 i)) 0 / (r.factorial : ℂ)) * (P ^ r).coeff p.2 =
        (iteratedDeriv r (G₀ (fun i => p.1 i)) 0 / (r.factorial : ℂ)) * (P ^ r).coeff p.2 +
          if r = 0 then I_const (fun i => p.1 i) * (1 : MvPolynomial (Fin d) ℂ).coeff p.2 else 0 := by
    have hderiv_eq : iteratedDeriv r (G₁ (fun i => p.1 i)) 0 =
        iteratedDeriv r (fun z => G₀ (fun i => p.1 i) z + I_const (fun i => p.1 i)) 0 :=
      iteratedDeriv_eq_of_eqOn_open hV (fun z hz => hG (fun i => p.1 i) z hz) r 0 h0V
    rw [hderiv_eq, iteratedDeriv_add_const_at_zero]
    cases r with
    | zero =>
        simp only [↓reduceIte, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero]
        ring
    | succ r =>
        simp
  have hsum_split :
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal α₀,
        ∑ r ∈ Finset.range (N₀ + 1),
          (iteratedDeriv r (G₁ (fun i => p.1 i)) 0 / (r.factorial : ℂ)) * (P ^ r).coeff p.2) =
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal α₀,
        ∑ r ∈ Finset.range (N₀ + 1),
          (iteratedDeriv r (G₀ (fun i => p.1 i)) 0 / (r.factorial : ℂ)) * (P ^ r).coeff p.2) +
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal α₀,
        ∑ r ∈ Finset.range (N₀ + 1),
          if r = 0 then I_const (fun i => p.1 i) * (1 : MvPolynomial (Fin d) ℂ).coeff p.2 else 0 := by
    simp_rw [hterm, Finset.sum_add_distrib]
  change (∑ p ∈ Finset.HasAntidiagonal.antidiagonal α₀,
      ∑ r ∈ Finset.range (N₀ + 1),
        (iteratedDeriv r (G₁ (fun i => p.1 i)) 0 / (r.factorial : ℂ)) * (P ^ r).coeff p.2) =
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal α₀,
      ∑ r ∈ Finset.range (N₀ + 1),
        (iteratedDeriv r (G₀ (fun i => p.1 i)) 0 / (r.factorial : ℂ)) * (P ^ r).coeff p.2) +
      I_const μ
  rw [hsum_split]
  congr 1
  have hinner (p : (Fin d →₀ ℕ) × (Fin d →₀ ℕ)) :
      (∑ r ∈ Finset.range (N₀ + 1),
        if r = 0 then I_const (fun i => p.1 i) * (1 : MvPolynomial (Fin d) ℂ).coeff p.2 else 0) =
      I_const (fun i => p.1 i) * (1 : MvPolynomial (Fin d) ℂ).coeff p.2 := by
    rw [Finset.sum_ite_eq' (Finset.range (N₀ + 1)) 0]
    simp
  simp_rw [hinner]
  rw [Finset.sum_eq_single (α₀, 0)]
  · have hfun : (fun i : Fin d => α₀ i) = μ := by
      funext i; simp [α₀, Finsupp.equivFunOnFinite]
    simp [hfun]
  · intro p hp hne
    have hp_add : p.1 + p.2 = α₀ := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hp2_ne : p.2 ≠ 0 := by
      intro hp2
      apply hne
      ext1
      · simpa [hp2] using hp_add
      · exact hp2
    have h0_ne : (0 : Fin d →₀ ℕ) ≠ p.2 := Ne.symm hp2_ne
    simp [MvPolynomial.coeff_one, h0_ne]
  · intro hnot
    exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero α₀))).elim


end CutoffCopied

section CutoffWeighted

variable {d : ℕ}


/-- Convolution powers of a nonnegative array on multi-indices. -/
private def cutoffPow (w : (Fin d →₀ ℕ) → ℝ≥0∞) : ℕ → (Fin d →₀ ℕ) → ℝ≥0∞
  | 0, α => if α = 0 then 1 else 0
  | j + 1, α => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal α, cutoffPow w j p.1 * w p.2

private theorem cutoff_tsum_antidiagonal_mul (f g : (Fin d →₀ ℕ) → ℝ≥0∞) :
    (∑' α : Fin d →₀ ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal α, f p.1 * g p.2) =
      (∑' α, f α) * ∑' β, g β := by
  calc
    (∑' α, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal α, f p.1 * g p.2) =
        ∑' x : Σ α, Finset.HasAntidiagonal.antidiagonal α, f x.2.1.1 * g x.2.1.2 := by
      conv_lhs => congr; ext; rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
      exact (ENNReal.tsum_sigma' (fun x : Σ α, Finset.HasAntidiagonal.antidiagonal α =>
        f x.2.1.1 * g x.2.1.2)).symm
    _ = ∑' p : (Fin d →₀ ℕ) × (Fin d →₀ ℕ), f p.1 * g p.2 :=
      Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq
        (fun p : (Fin d →₀ ℕ) × (Fin d →₀ ℕ) => f p.1 * g p.2)
    _ = (∑' α, f α) * ∑' β, g β := by
      calc
        (∑' p : (Fin d →₀ ℕ) × (Fin d →₀ ℕ), f p.1 * g p.2) = ∑' α, ∑' β, f α * g β :=
          ENNReal.tsum_prod (f := fun α β => f α * g β)
        _ = ∑' α, f α * ∑' β, g β := by
          congr 1; funext α; exact ENNReal.tsum_mul_left
        _ = (∑' α, f α) * ∑' β, g β := ENNReal.tsum_mul_right

/-- Weighted convolution sums are at most products for a submultiplicative weight. -/
private theorem cutoff_tsum_conv_le (Wt : (Fin d →₀ ℕ) → ℝ≥0∞)
    (hWt : ∀ α β, Wt (α + β) ≤ Wt α * Wt β) (f g : (Fin d →₀ ℕ) → ℝ≥0∞) :
    (∑' α, (∑ p ∈ Finset.HasAntidiagonal.antidiagonal α, f p.1 * g p.2) * Wt α) ≤
      (∑' α, f α * Wt α) * ∑' β, g β * Wt β := by
  rw [← cutoff_tsum_antidiagonal_mul]
  refine ENNReal.tsum_le_tsum fun α => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun p hp => ?_
  have hpα : p.1 + p.2 = α := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  calc
    f p.1 * g p.2 * Wt α = f p.1 * g p.2 * Wt (p.1 + p.2) := by rw [hpα]
    _ ≤ f p.1 * g p.2 * (Wt p.1 * Wt p.2) := by gcongr; exact hWt _ _
    _ = f p.1 * Wt p.1 * (g p.2 * Wt p.2) := by ring

private theorem cutoff_tsum_pow_le (Wt : (Fin d →₀ ℕ) → ℝ≥0∞)
    (hWt : ∀ α β, Wt (α + β) ≤ Wt α * Wt β) (hWt0 : Wt 0 ≤ 1) (w : (Fin d →₀ ℕ) → ℝ≥0∞) :
    ∀ j, (∑' α, cutoffPow w j α * Wt α) ≤ (∑' α, w α * Wt α) ^ j := by
  intro j
  induction j with
  | zero =>
      have h : (fun α => cutoffPow w 0 α * Wt α) = fun α => if α = 0 then Wt 0 else 0 := by
        funext α
        by_cases hα : α = 0
        · subst hα; simp [cutoffPow]
        · simp [cutoffPow, hα]
      rw [h, tsum_ite_eq, pow_zero]
      exact hWt0
  | succ j ih =>
      calc
        (∑' α, cutoffPow w (j + 1) α * Wt α) =
            ∑' α, (∑ p ∈ Finset.HasAntidiagonal.antidiagonal α, cutoffPow w j p.1 * w p.2) * Wt α := rfl
        _ ≤ (∑' α, cutoffPow w j α * Wt α) * ∑' β, w β * Wt β :=
          cutoff_tsum_conv_le Wt hWt _ _
        _ ≤ (∑' α, w α * Wt α) ^ j * ∑' β, w β * Wt β := by gcongr
        _ = (∑' α, w α * Wt α) ^ (j + 1) := by rw [pow_succ]

private theorem cutoff_enorm_coeff_mul_le (P Q : MvPolynomial (Fin d) ℂ)
    (f g : (Fin d →₀ ℕ) → ℝ≥0∞) (hP : ∀ α, ‖P.coeff α‖ₑ ≤ f α) (hQ : ∀ α, ‖Q.coeff α‖ₑ ≤ g α)
    (α : Fin d →₀ ℕ) :
    ‖(P * Q).coeff α‖ₑ ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal α, f p.1 * g p.2 := by
  rw [MvPolynomial.coeff_mul]
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [enorm_mul]
  exact mul_le_mul' (hP p.1) (hQ p.2)

private theorem cutoff_enorm_coeff_pow_le (Q : MvPolynomial (Fin d) ℂ)
    (w : (Fin d →₀ ℕ) → ℝ≥0∞) (hQ : ∀ α, ‖Q.coeff α‖ₑ ≤ w α) :
    ∀ k α, ‖(Q ^ k).coeff α‖ₑ ≤ cutoffPow w k α := by
  intro k
  induction k with
  | zero =>
      intro α
      rw [pow_zero, MvPolynomial.coeff_one]
      by_cases hα : α = 0
      · subst hα; simp [cutoffPow]
      · simp [cutoffPow, Ne.symm hα]
  | succ k ih =>
      intro α
      rw [pow_succ]
      exact cutoff_enorm_coeff_mul_le _ _ _ _ ih hQ α

private theorem cutoff_enorm_coeff_pow_mul_le (P Q : MvPolynomial (Fin d) ℂ)
    (w : (Fin d →₀ ℕ) → ℝ≥0∞) (hP : ∀ α, ‖P.coeff α‖ₑ ≤ w α) (hQ : ∀ α, ‖Q.coeff α‖ₑ ≤ w α) :
    ∀ i k α, ‖(P ^ i * Q ^ k).coeff α‖ₑ ≤ cutoffPow w (i + k) α := by
  have hQpow := cutoff_enorm_coeff_pow_le Q w hQ
  intro i
  induction i with
  | zero =>
      intro k α
      simpa using hQpow k α
  | succ i ih =>
      intro k α
      have hrw : P ^ (i + 1) * Q ^ k = (P ^ i * Q ^ k) * P := by ring
      rw [hrw, show i + 1 + k = (i + k) + 1 by omega]
      exact cutoff_enorm_coeff_mul_le _ _ _ _ (ih k) hP α

/-- Coefficients of a difference of powers. -/
private theorem cutoff_enorm_coeff_pow_sub_le (P Q : MvPolynomial (Fin d) ℂ)
    (w wd : (Fin d →₀ ℕ) → ℝ≥0∞) (hP : ∀ α, ‖P.coeff α‖ₑ ≤ w α) (hQ : ∀ α, ‖Q.coeff α‖ₑ ≤ w α)
    (hPQ : ∀ α, ‖(P - Q).coeff α‖ₑ ≤ wd α) (j : ℕ) (α : Fin d →₀ ℕ) :
    ‖(P ^ j - Q ^ j).coeff α‖ₑ ≤
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal α, ((j : ℝ≥0∞) * cutoffPow w (j - 1) p.1) * wd p.2 := by
  rw [← geom_sum₂_mul]
  refine cutoff_enorm_coeff_mul_le _ _ (fun β => (j : ℝ≥0∞) * cutoffPow w (j - 1) β) _
    (fun β => ?_) hPQ α
  rw [MvPolynomial.coeff_sum]
  refine (enorm_sum_le _ _).trans ?_
  calc
    (∑ i ∈ Finset.range j, ‖(P ^ i * Q ^ (j - 1 - i)).coeff β‖ₑ) ≤
        ∑ i ∈ Finset.range j, cutoffPow w (j - 1) β := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hij : i + (j - 1 - i) = j - 1 := by
        have := Finset.mem_range.mp hi
        omega
      simpa [hij] using cutoff_enorm_coeff_pow_mul_le P Q w hP hQ i (j - 1 - i) β
    _ = (j : ℝ≥0∞) * cutoffPow w (j - 1) β := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end CutoffWeighted

end

section

private theorem cutoff_coeff_sub {n : ℕ} (P Q : MvPolynomial (Fin n) ℂ) (m : Fin n →₀ ℕ) :
    (P - Q).coeff m = P.coeff m - Q.coeff m :=
  Finsupp.sub_apply _ _ _

private theorem cutoff_finiteFast_coeff_enorm_le {n : ℕ} (N : ℕ) {φ : (Fin n → ℕ) → ℂ}
    {w : (Fin n →₀ ℕ) → ℝ≥0∞} (hw : ∀ α, ‖φ (fun i => α i)‖ₑ ≤ w α) (α : Fin n →₀ ℕ) :
    ‖(finiteFastPolynomial N φ).coeff α‖ₑ ≤ w α := by
  rw [finiteFastPolynomial_coeff]
  split_ifs
  · exact hw α
  · simp

private theorem cutoff_finiteFast_coeff_sub_enorm_le {n : ℕ} (N : ℕ) {φ φ' : (Fin n → ℕ) → ℂ}
    {wd : (Fin n →₀ ℕ) → ℝ≥0∞} (hwd : ∀ α, ‖φ (fun i => α i) - φ' (fun i => α i)‖ₑ ≤ wd α)
    (α : Fin n →₀ ℕ) :
    ‖(finiteFastPolynomial N φ - finiteFastPolynomial N φ').coeff α‖ₑ ≤ wd α := by
  rw [cutoff_coeff_sub, finiteFastPolynomial_coeff, finiteFastPolynomial_coeff]
  split_ifs
  · exact hwd α
  · simp

private theorem cutoff_comp_enorm_le (Sp : MixedSpec) (G : MixedFastIndex Sp → ℂ → ℂ)
    {φ : MixedFastIndex Sp → ℂ} (hφ0 : φ 0 = 0)
    (τ : (Fin (Sp.left.count + Sp.right.count) →₀ ℕ) → ℕ → ℝ≥0∞)
    (w : (Fin (Sp.left.count + Sp.right.count) →₀ ℕ) → ℝ≥0∞)
    (hτ : ∀ κ j, ‖iteratedDeriv j (G (fun i => κ i)) 0 / (j.factorial : ℂ)‖ₑ ≤ τ κ j)
    (hw : ∀ α, ‖φ (fun i => α i)‖ₑ ≤ w α) (μ : MixedFastIndex Sp) :
    ‖mixedStateComposition Sp G φ μ‖ₑ ≤
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.equivFunOnFinite.symm μ),
        ∑' j, τ p.1 j * cutoffPow w j p.2 := by
  rw [mixedStateComposition_eq_sum_of_zero Sp G hφ0 μ]
  have hP := cutoff_finiteFast_coeff_enorm_le (additiveFastDegree μ) hw
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  refine (enorm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans (ENNReal.sum_le_tsum _))
  rw [enorm_mul]
  exact mul_le_mul' (hτ p.1 j) (cutoff_enorm_coeff_pow_le _ w hP j p.2)

private theorem cutoff_comp_sub_enorm_le (Sp : MixedSpec) (G G' : MixedFastIndex Sp → ℂ → ℂ)
    {φ φ' : MixedFastIndex Sp → ℂ} (hφ0 : φ 0 = 0) (hφ0' : φ' 0 = 0)
    (τ τd : (Fin (Sp.left.count + Sp.right.count) →₀ ℕ) → ℕ → ℝ≥0∞)
    (w wd : (Fin (Sp.left.count + Sp.right.count) →₀ ℕ) → ℝ≥0∞)
    (hτ : ∀ κ j, ‖iteratedDeriv j (G' (fun i => κ i)) 0 / (j.factorial : ℂ)‖ₑ ≤ τ κ j)
    (hτd : ∀ κ j, ‖iteratedDeriv j (G (fun i => κ i)) 0 / (j.factorial : ℂ) -
      iteratedDeriv j (G' (fun i => κ i)) 0 / (j.factorial : ℂ)‖ₑ ≤ τd κ j)
    (hw : ∀ α, ‖φ (fun i => α i)‖ₑ ≤ w α) (hw' : ∀ α, ‖φ' (fun i => α i)‖ₑ ≤ w α)
    (hwd : ∀ α, ‖φ (fun i => α i) - φ' (fun i => α i)‖ₑ ≤ wd α) (μ : MixedFastIndex Sp) :
    ‖mixedStateComposition Sp G φ μ - mixedStateComposition Sp G' φ' μ‖ₑ ≤
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.equivFunOnFinite.symm μ),
        ∑' j, (τd p.1 j * cutoffPow w j p.2 +
          τ p.1 j * ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2,
            ((j : ℝ≥0∞) * cutoffPow w (j - 1) q.1) * wd q.2) := by
  rw [mixedStateComposition_eq_sum_of_zero Sp G hφ0 μ,
    mixedStateComposition_eq_sum_of_zero Sp G' hφ0' μ, ← Finset.sum_sub_distrib]
  have hP := cutoff_finiteFast_coeff_enorm_le (additiveFastDegree μ) hw
  have hP' := cutoff_finiteFast_coeff_enorm_le (additiveFastDegree μ) hw'
  have hPd := cutoff_finiteFast_coeff_sub_enorm_le (additiveFastDegree μ) hwd
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine (enorm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans (ENNReal.sum_le_tsum _))
  set a := iteratedDeriv j (G (fun i => p.1 i)) 0 / (j.factorial : ℂ)
  set a' := iteratedDeriv j (G' (fun i => p.1 i)) 0 / (j.factorial : ℂ)
  set P := finiteFastPolynomial (additiveFastDegree μ) φ
  set P' := finiteFastPolynomial (additiveFastDegree μ) φ'
  have halg : a * (P ^ j).coeff p.2 - a' * (P' ^ j).coeff p.2 =
      (a - a') * (P ^ j).coeff p.2 + a' * (P ^ j - P' ^ j).coeff p.2 := by
    rw [cutoff_coeff_sub]; ring
  rw [halg]
  refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [enorm_mul]
    exact mul_le_mul' (hτd p.1 j) (cutoff_enorm_coeff_pow_le _ w hP j p.2)
  · rw [enorm_mul]
    exact mul_le_mul' (hτ p.1 j) (cutoff_enorm_coeff_pow_sub_le P P' w wd hP hP' hPd j p.2)

variable {d : ℕ}

private theorem cutoff_tsum_weighted_le (Wt : (Fin d →₀ ℕ) → ℝ≥0∞)
    (hWt : ∀ α β, Wt (α + β) ≤ Wt α * Wt β)
    (X : (Fin d →₀ ℕ) → ℕ → ℝ≥0∞) (Y : ℕ → (Fin d →₀ ℕ) → ℝ≥0∞) :
    (∑' α, (∑ p ∈ Finset.HasAntidiagonal.antidiagonal α, ∑' j, X p.1 j * Y j p.2) * Wt α) ≤
      ∑' j, (∑' κ, X κ j * Wt κ) * ∑' ν, Y j ν * Wt ν := by
  calc
    (∑' α, (∑ p ∈ Finset.HasAntidiagonal.antidiagonal α, ∑' j, X p.1 j * Y j p.2) * Wt α) =
        ∑' α, ∑' j, (∑ p ∈ Finset.HasAntidiagonal.antidiagonal α, X p.1 j * Y j p.2) * Wt α := by
      congr 1; funext α
      rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable), ENNReal.tsum_mul_right]
    _ = ∑' j, ∑' α, (∑ p ∈ Finset.HasAntidiagonal.antidiagonal α, X p.1 j * Y j p.2) * Wt α :=
      ENNReal.tsum_comm
    _ ≤ _ := ENNReal.tsum_le_tsum fun j => cutoff_tsum_conv_le Wt hWt (fun κ => X κ j) (Y j)

private theorem cutoff_tsum_powDiff_le (Wt : (Fin d →₀ ℕ) → ℝ≥0∞)
    (hWt : ∀ α β, Wt (α + β) ≤ Wt α * Wt β) (hWt0 : Wt 0 ≤ 1)
    (w wd : (Fin d →₀ ℕ) → ℝ≥0∞) (j : ℕ) :
    (∑' ν, (∑ q ∈ Finset.HasAntidiagonal.antidiagonal ν,
        ((j : ℝ≥0∞) * cutoffPow w (j - 1) q.1) * wd q.2) * Wt ν) ≤
      (j : ℝ≥0∞) * (∑' α, w α * Wt α) ^ (j - 1) * ∑' α, wd α * Wt α := by
  refine (cutoff_tsum_conv_le Wt hWt (fun κ => (j : ℝ≥0∞) * cutoffPow w (j - 1) κ) wd).trans ?_
  gcongr
  simp_rw [mul_assoc]
  rw [ENNReal.tsum_mul_left]
  gcongr
  exact cutoff_tsum_pow_le Wt hWt hWt0 w (j - 1)

/-- The damping weight of a multi-index. -/
private def cutoffWeight (Sp : MixedSpec) (input : Bool) (a : ℝ≥0) (T : ℝ≥0∞)
    (α : Fin (Sp.left.count + Sp.right.count) →₀ ℕ) : ℝ≥0∞ :=
  (a : ℝ≥0∞) ^ (∑ i, α i) * T ^ fastDampingSteps Sp input ⇑α

private theorem cutoffWeight_mul_le (Sp : MixedSpec) (hSp : Sp.damped = true) (input : Bool) (a : ℝ≥0)
    {T : ℝ≥0∞} (hT : T ≤ 1) (α β : Fin (Sp.left.count + Sp.right.count) →₀ ℕ) :
    cutoffWeight Sp input a T (α + β) ≤ cutoffWeight Sp input a T α * cutoffWeight Sp input a T β := by
  unfold cutoffWeight
  have hsum : (∑ i, (α + β) i) = (∑ i, α i) + ∑ i, β i := by
    simp [Finsupp.add_apply, Finset.sum_add_distrib]
  have hsteps : fastDampingSteps Sp input ⇑α + fastDampingSteps Sp input ⇑β ≤
      fastDampingSteps Sp input ⇑(α + β) := by
    rw [Finsupp.coe_add]
    exact fastDampingSteps_superadd Sp hSp input _ _
  rw [hsum, pow_add]
  calc
    (a : ℝ≥0∞) ^ (∑ i, α i) * (a : ℝ≥0∞) ^ (∑ i, β i) * T ^ fastDampingSteps Sp input ⇑(α + β) ≤
        (a : ℝ≥0∞) ^ (∑ i, α i) * (a : ℝ≥0∞) ^ (∑ i, β i) *
          T ^ (fastDampingSteps Sp input ⇑α + fastDampingSteps Sp input ⇑β) := by
      exact mul_le_mul' le_rfl (pow_le_pow_right_of_le_one' hT hsteps)
    _ = _ := by rw [pow_add]; ring

private theorem cutoffWeight_zero (Sp : MixedSpec) (input : Bool) (a : ℝ≥0) (T : ℝ≥0∞) :
    cutoffWeight Sp input a T 0 ≤ 1 := by
  unfold cutoffWeight
  have h0 : fastDampingSteps Sp input (0 : MixedFastIndex Sp) = 0 := by
    unfold fastDampingSteps
    simp [mixedChartLeftCharge, mixedChartRightCharge, mixedLeftCost, mixedRightCost]
  simp only [Finsupp.coe_zero, h0, Finset.sum_const_zero, pow_zero, Finsupp.zero_apply, mul_one]
  rfl

end

section

private theorem cutoff_norm_fastMonomial_le {d : ℕ} (z : ComplexSpace d)
    (μ : Fin d → ℕ) {R : ℝ} (hR : 0 ≤ R) (hz : ‖z‖ ≤ R) :
    ‖fastMonomial z μ‖ ≤ R ^ additiveFastDegree μ := by
  unfold fastMonomial additiveFastDegree
  have hcoord : ∀ i : Fin d, ‖z i‖ ≤ R := (pi_norm_le_iff_of_nonneg hR).mp hz
  calc
    ‖∏ i, z i ^ μ i‖ ≤ ∏ i, ‖z i ^ μ i‖ := Finset.norm_prod_le _ _
    _ = ∏ i, ‖z i‖ ^ μ i := by simp
    _ ≤ ∏ i, R ^ μ i := by
      refine Finset.prod_le_prod₀ (fun i _ => pow_nonneg (norm_nonneg _) _) ?_
      intro i _
      exact pow_le_pow_left₀ (norm_nonneg _) (hcoord i) _
    _ = R ^ ∑ i, μ i := by rw [Finset.prod_pow_eq_pow_sum]

variable {d : ℕ}

private theorem cutoff_tsum_reindex (g : (Fin d → ℕ) → ℝ≥0∞) :
    (∑' μ, g μ) = ∑' α : Fin d →₀ ℕ, g ⇑α :=
  (Finsupp.equivFunOnFinite.tsum_eq g).symm

private theorem cutoff_series_tsum_enorm_le (f : (Fin d → ℕ) → ℂ) (amp : ComplexSpace d) (Dv : ℂ)
    (e : (Fin d → ℕ) → ℕ) {a0 : ℝ} (ha0 : 0 ≤ a0) (hamp : ‖amp‖ ≤ a0) :
    (∑' μ, ‖f μ * fastMonomial amp μ * Dv ^ e μ‖ₑ) ≤
      ∑' α : Fin d →₀ ℕ, ‖f ⇑α‖ₑ * (ENNReal.ofReal a0 ^ (∑ i, α i) * ‖Dv‖ₑ ^ e ⇑α) := by
  rw [cutoff_tsum_reindex]
  refine ENNReal.tsum_le_tsum fun α => ?_
  rw [enorm_mul, enorm_mul, enorm_pow, mul_assoc]
  gcongr
  rw [← ofReal_norm, ← ENNReal.ofReal_pow ha0]
  exact ENNReal.ofReal_le_ofReal (cutoff_norm_fastMonomial_le amp _ ha0 hamp)

private theorem cutoff_series_enorm_le (f : (Fin d → ℕ) → ℂ) (amp : ComplexSpace d) (Dv : ℂ)
    (e : (Fin d → ℕ) → ℕ) {a0 : ℝ} (ha0 : 0 ≤ a0) (hamp : ‖amp‖ ≤ a0) :
    ‖∑' μ, f μ * fastMonomial amp μ * Dv ^ e μ‖ₑ ≤
      ∑' α : Fin d →₀ ℕ, ‖f ⇑α‖ₑ * (ENNReal.ofReal a0 ^ (∑ i, α i) * ‖Dv‖ₑ ^ e ⇑α) :=
  enorm_tsum_le_tsum_enorm.trans (cutoff_series_tsum_enorm_le f amp Dv e ha0 hamp)

private theorem cutoff_series_summable (f : (Fin d → ℕ) → ℂ) (amp : ComplexSpace d) (Dv : ℂ)
    (e : (Fin d → ℕ) → ℕ) {a0 : ℝ} (ha0 : 0 ≤ a0) (hamp : ‖amp‖ ≤ a0)
    (hf : (∑' α : Fin d →₀ ℕ, ‖f ⇑α‖ₑ * (ENNReal.ofReal a0 ^ (∑ i, α i) * ‖Dv‖ₑ ^ e ⇑α)) ≠ ∞) :
    Summable (fun μ => f μ * fastMonomial amp μ * Dv ^ e μ) :=
  Summable.of_enorm (ne_top_of_le_ne_top hf (cutoff_series_tsum_enorm_le f amp Dv e ha0 hamp))

private theorem cutoff_series_sub_enorm_le (f f' : (Fin d → ℕ) → ℂ) (amp : ComplexSpace d) (Dv : ℂ)
    (e : (Fin d → ℕ) → ℕ) {a0 : ℝ} (ha0 : 0 ≤ a0) (hamp : ‖amp‖ ≤ a0)
    (hf : (∑' α : Fin d →₀ ℕ, ‖f ⇑α‖ₑ * (ENNReal.ofReal a0 ^ (∑ i, α i) * ‖Dv‖ₑ ^ e ⇑α)) ≠ ∞)
    (hf' : (∑' α : Fin d →₀ ℕ, ‖f' ⇑α‖ₑ * (ENNReal.ofReal a0 ^ (∑ i, α i) * ‖Dv‖ₑ ^ e ⇑α)) ≠ ∞) :
    ‖(∑' μ, f μ * fastMonomial amp μ * Dv ^ e μ) - ∑' μ, f' μ * fastMonomial amp μ * Dv ^ e μ‖ₑ ≤
      ∑' α : Fin d →₀ ℕ, ‖f ⇑α - f' ⇑α‖ₑ *
        (ENNReal.ofReal a0 ^ (∑ i, α i) * ‖Dv‖ₑ ^ e ⇑α) := by
  rw [← (cutoff_series_summable f amp Dv e ha0 hamp hf).tsum_sub
    (cutoff_series_summable f' amp Dv e ha0 hamp hf')]
  have h : (fun μ => f μ * fastMonomial amp μ * Dv ^ e μ - f' μ * fastMonomial amp μ * Dv ^ e μ) =
      fun μ => (fun ν => f ν - f' ν) μ * fastMonomial amp μ * Dv ^ e μ := by
    funext μ; ring
  rw [h]
  exact cutoff_series_enorm_le (fun ν => f ν - f' ν) amp Dv e ha0 hamp

/-- Real majorant sums give weighted `ℝ≥0∞` sums. -/
private theorem cutoff_majorant_tsum (f : (Fin d → ℕ) → ℂ) (g : (Fin d → ℕ) → ℝ) {a0 b0 lam C : ℝ}
    (ha0 : 0 ≤ a0) (hlam : 0 ≤ lam)
    (hg : Summable (fun μ => g μ * b0 ^ additiveFastDegree μ))
    (hC : (∑' μ, g μ * b0 ^ additiveFastDegree μ) ≤ C)
    (hpt : ∀ μ, ‖f μ‖ * a0 ^ additiveFastDegree μ ≤ lam * (g μ * b0 ^ additiveFastDegree μ)) :
    (∑' α : Fin d →₀ ℕ, ‖f ⇑α‖ₑ * ENNReal.ofReal a0 ^ (∑ i, α i)) ≤ ENNReal.ofReal (lam * C) := by
  have hnn : ∀ μ, 0 ≤ lam * (g μ * b0 ^ additiveFastDegree μ) := fun μ =>
    (mul_nonneg (norm_nonneg _) (pow_nonneg ha0 _)).trans (hpt μ)
  calc
    (∑' α : Fin d →₀ ℕ, ‖f ⇑α‖ₑ * ENNReal.ofReal a0 ^ (∑ i, α i)) =
        ∑' μ, ENNReal.ofReal (‖f μ‖ * a0 ^ additiveFastDegree μ) := by
      rw [cutoff_tsum_reindex]
      refine tsum_congr fun α => ?_
      rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ENNReal.ofReal_pow ha0]
      rfl
    _ ≤ ∑' μ, ENNReal.ofReal (lam * (g μ * b0 ^ additiveFastDegree μ)) :=
      ENNReal.tsum_le_tsum fun μ => ENNReal.ofReal_le_ofReal (hpt μ)
    _ = ENNReal.ofReal (∑' μ, lam * (g μ * b0 ^ additiveFastDegree μ)) :=
      (ENNReal.ofReal_tsum_of_nonneg hnn (hg.mul_left lam)).symm
    _ ≤ ENNReal.ofReal (lam * C) := by
      rw [tsum_mul_left]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hC hlam)

/-- A weighted sum supported where the damping exponent is at least `k`. -/
private theorem cutoff_tsum_support_pow {ι : Type*} (w b : ι → ℝ≥0∞) (e : ι → ℕ) {T : ℝ≥0∞} (hT : T ≤ 1)
    (k : ℕ) (hsupp : ∀ i, w i ≠ 0 → k ≤ e i) :
    (∑' i, w i * (b i * T ^ e i)) ≤ T ^ k * ∑' i, w i * b i := by
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  by_cases hw : w i = 0
  · simp [hw]
  · calc
      w i * (b i * T ^ e i) ≤ w i * (b i * T ^ k) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_right_of_le_one' hT (hsupp i hw)))
      _ = T ^ k * (w i * b i) := by ring

private theorem cutoff_summable_half_pow (d : ℕ) :
    Summable (fun ν : Fin d → ℕ => (1 / 2 : ℝ) ^ additiveFastDegree ν) := by
  unfold additiveFastDegree
  induction d with
  | zero =>
      apply summable_of_hasFiniteSupport
      have hsub : Function.support (fun ν : Fin 0 → ℕ => (1 / 2 : ℝ) ^ (∑ i, ν i)) ⊆
          {fun _ => (0 : ℕ)} := by
        intro ν _
        exact funext fun i => Fin.elim0 i
      exact (Set.finite_singleton _).subset hsub
  | succ d ih =>
      have hnorm1 : Summable (fun j : ℕ => ‖(1 / 2 : ℝ) ^ j‖) := by
        simpa [Real.norm_eq_abs, abs_of_nonneg] using
          summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hnorm2 : Summable (fun u : Fin d → ℕ => ‖(1 / 2 : ℝ) ^ (∑ i, u i)‖) := by
        simpa [Real.norm_eq_abs, abs_of_nonneg] using ih
      have hProd : Summable (fun p : ℕ × (Fin d → ℕ) =>
          (1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ (∑ i, p.2 i)) :=
        summable_mul_of_summable_norm (f := fun j : ℕ => (1 / 2 : ℝ) ^ j)
          (g := fun u : Fin d → ℕ => (1 / 2 : ℝ) ^ (∑ i, u i)) hnorm1 hnorm2
      let e := Fin.snocEquiv (fun _ : Fin (d + 1) => ℕ)
      have heq : (fun ν : Fin (d + 1) → ℕ => (1 / 2 : ℝ) ^ (∑ i, ν i)) =
          (fun p : ℕ × (Fin d → ℕ) => (1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ (∑ i, p.2 i)) ∘ e.symm := by
        funext ν
        simp only [Function.comp_apply]
        have h1 : e.symm ν = (ν (Fin.last d), fun i => ν (Fin.castSucc i)) := rfl
        rw [h1]
        show (1 / 2 : ℝ) ^ (∑ i, ν i) =
          (1 / 2 : ℝ) ^ (ν (Fin.last d)) * (1 / 2 : ℝ) ^ (∑ i, (fun i => ν (Fin.castSucc i)) i)
        rw [← pow_add, Fin.sum_univ_castSucc]
        ring
      rw [heq]
      obtain ⟨s, hs⟩ := hProd
      exact ((Equiv.hasSum_iff e.symm).mpr hs).summable

private theorem cutoff_half_tsum (d : ℕ) :
    (∑' α : Fin d →₀ ℕ, ENNReal.ofReal (1 / 2) ^ (∑ i, α i)) =
      ENNReal.ofReal (∑' ν : Fin d → ℕ, (1 / 2 : ℝ) ^ additiveFastDegree ν) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (cutoff_summable_half_pow d),
    cutoff_tsum_reindex]
  refine tsum_congr fun α => ?_
  rw [ENNReal.ofReal_pow (by norm_num)]
  rfl

end

section

private theorem cutoff_geom_zero {t ρ : ℝ} (ht : 0 ≤ t) (hρ : 0 < ρ) (htρ : t ≤ 2 * ρ) (j : ℕ) :
    ρ⁻¹ ^ j * (t / 32) ^ j ≤ (1 / 2) ^ j := by
  have hu : ρ⁻¹ * t ≤ 2 := by
    rw [inv_mul_le_iff₀ hρ]; linarith
  have hu0 : 0 ≤ ρ⁻¹ * t := mul_nonneg (inv_nonneg.mpr hρ.le) ht
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  nlinarith

private theorem cutoff_geom_one {t ρ X : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hρ : 0 < ρ) (htρ : t ≤ 2 * ρ)
    (hX : 0 ≤ X) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) (j : ℕ) :
    X * t ^ s₀ * (ρ⁻¹ ^ j * (t / 32) ^ j) ≤ X * t ^ (s₀ - 1) * (1 / 2) ^ j := by
  have hu : ρ⁻¹ * t ≤ 2 := by
    rw [inv_mul_le_iff₀ hρ]; linarith
  have hu0 : 0 ≤ ρ⁻¹ * t := mul_nonneg (inv_nonneg.mpr hρ.le) ht
  have hpow : ρ⁻¹ ^ j * (t / 32) ^ j ≤ (1 / 2) ^ j := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith
  have hts : t ^ s₀ ≤ t ^ (s₀ - 1) := pow_le_pow_of_le_one ht ht1 (Nat.sub_le _ _)
  calc
    X * t ^ s₀ * (ρ⁻¹ ^ j * (t / 32) ^ j) ≤ X * t ^ (s₀ - 1) * (1 / 2) ^ j := by
      gcongr

private theorem cutoff_geom_two {t ρ X : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hρ : 0 < ρ) (htρ : t ≤ 2 * ρ)
    (hX : 0 ≤ X) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) (j : ℕ) :
    X * ρ⁻¹ ^ j * ((j : ℝ) * (t / 32) ^ (j - 1) * (t ^ s₀ * (2 / 32))) ≤
      X * t ^ (s₀ - 1) * (1 / 2) ^ j := by
  have hu : ρ⁻¹ * t ≤ 2 := by
    rw [inv_mul_le_iff₀ hρ]; linarith
  have hu0 : 0 ≤ ρ⁻¹ * t := mul_nonneg (inv_nonneg.mpr hρ.le) ht
  have hρi : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρ.le
  rcases j with _ | i
  · simp only [Nat.cast_zero, zero_mul, mul_zero]
    positivity
  · have hts : t ^ s₀ = t * t ^ (s₀ - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hcast : ((i + 1 : ℕ) : ℝ) ≤ 2 ^ (i + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self).le
    have hgeo : (ρ⁻¹ * t / 32) ^ i ≤ (1 / 16) ^ i :=
      pow_le_pow_left₀ (by positivity) (by linarith) i
    have hkey : ((i + 1 : ℕ) : ℝ) * (1 / 16) ^ i * (1 / 8) ≤ (1 / 2) ^ (i + 1) := by
      calc
        ((i + 1 : ℕ) : ℝ) * (1 / 16) ^ i * (1 / 8) ≤ 2 ^ (i + 1) * (1 / 16) ^ i * (1 / 8) := by
          gcongr
        _ = (1 / 2) ^ (i + 1) * ((1 / 4) ^ i * (1 / 2)) := by
          rw [pow_succ, pow_succ]
          have : (2 : ℝ) ^ i * (1 / 16) ^ i = (1 / 2) ^ i * (1 / 4) ^ i := by
            rw [← mul_pow, ← mul_pow]; norm_num
          nlinarith [this]
        _ ≤ (1 / 2) ^ (i + 1) * 1 := by
          gcongr
          calc (1 / 4 : ℝ) ^ i * (1 / 2) ≤ 1 ^ i * (1 / 2) := by gcongr; norm_num
            _ ≤ 1 := by norm_num
        _ = (1 / 2) ^ (i + 1) := mul_one _
    calc
      X * ρ⁻¹ ^ (i + 1) * (((i + 1 : ℕ) : ℝ) * (t / 32) ^ (i + 1 - 1) * (t ^ s₀ * (2 / 32))) =
          X * t ^ (s₀ - 1) * (((i + 1 : ℕ) : ℝ) * (ρ⁻¹ * t / 32) ^ i * ((ρ⁻¹ * t) / 16)) := by
        rw [Nat.add_sub_cancel, hts, div_pow, div_pow, mul_pow]
        ring
      _ ≤ X * t ^ (s₀ - 1) * (((i + 1 : ℕ) : ℝ) * (1 / 16) ^ i * (2 / 16)) := by
        gcongr
      _ = X * t ^ (s₀ - 1) * (((i + 1 : ℕ) : ℝ) * (1 / 16) ^ i * (1 / 8)) := by ring
      _ ≤ X * t ^ (s₀ - 1) * (1 / 2) ^ (i + 1) := by
        gcongr

end

section

private theorem cutoff_enorm_le_ofReal {x : ℂ} {c : ℝ} (hc : 0 ≤ c) (h : ‖x‖ₑ ≤ ENNReal.ofReal c) :
    ‖x‖ ≤ c := by
  rw [← ofReal_norm] at h
  exact (ENNReal.ofReal_le_ofReal_iff hc).mp h

private theorem cutoff_tsum_geom_ofReal (X : ℝ) (hX : 0 ≤ X) (f : ℕ → ℝ≥0∞)
    (hf : ∀ j, f j ≤ ENNReal.ofReal (X * (1 / 2) ^ j)) :
    (∑' j, f j) ≤ ENNReal.ofReal (2 * X) := by
  calc
    (∑' j, f j) ≤ ∑' j, ENNReal.ofReal (X * (1 / 2) ^ j) := ENNReal.tsum_le_tsum hf
    _ = ENNReal.ofReal (∑' j : ℕ, X * (1 / 2 : ℝ) ^ j) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
        ((summable_geometric_two).mul_left X)).symm
    _ = ENNReal.ofReal (2 * X) := by rw [tsum_mul_left, tsum_geometric_two, mul_comm]

/-- Composition layers of two coefficient families that agree off the damping steps `≥ s₀`. -/
private theorem cutoff_comp_layer_sum (Sp : MixedSpec) (hSp : Sp.damped = true) (input : Bool)
    (G G' : MixedFastIndex Sp → ℂ → ℂ) (φ φ' : MixedFastIndex Sp → ℂ)
    (hφ0 : φ 0 = 0) (hφ0' : φ' 0 = 0)
    (amp : ComplexSpace (Sp.left.count + Sp.right.count)) (Dv : ℂ) {A B ρ : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hρ : 0 < ρ) (hamp : ‖amp‖ ≤ A / 2) (hDv1 : ‖Dv‖ ≤ 1)
    (hρD : ‖Dv‖ ≤ 2 * ρ) {s₀ : ℕ} (hs₀ : 1 ≤ s₀)
    (hT' : ∀ κ j, ‖iteratedDeriv j (G' κ) 0 / (j.factorial : ℂ)‖ ≤
      B * A⁻¹ ^ additiveFastDegree κ * ρ⁻¹ ^ j)
    (hTle : ∀ κ j, ‖iteratedDeriv j (G κ) 0 / (j.factorial : ℂ)‖ ≤
      ‖iteratedDeriv j (G' κ) 0 / (j.factorial : ℂ)‖)
    (hTd : ∀ κ j, iteratedDeriv j (G κ) 0 / (j.factorial : ℂ) ≠
      iteratedDeriv j (G' κ) 0 / (j.factorial : ℂ) → s₀ ≤ fastDampingSteps Sp input κ)
    (hφle : ∀ α, ‖φ α‖ ≤ ‖φ' α‖) (hφd : ∀ α, φ α ≠ φ' α → s₀ ≤ fastDampingSteps Sp input α)
    (hφs : ∀ α, φ' α ≠ 0 → 1 ≤ fastDampingSteps Sp input α)
    (hφsum : (∑' α : Fin (Sp.left.count + Sp.right.count) →₀ ℕ,
      ‖φ' ⇑α‖ₑ * ENNReal.ofReal (A / 2) ^ (∑ i, α i)) ≤ ENNReal.ofReal (1 / 32)) :
    (∑' α : Fin (Sp.left.count + Sp.right.count) →₀ ℕ,
        ‖mixedStateComposition Sp G φ ⇑α - mixedStateComposition Sp G' φ' ⇑α‖ₑ *
          (ENNReal.ofReal (A / 2) ^ (∑ i, α i) * ‖Dv‖ₑ ^ fastDampingSteps Sp input ⇑α)) ≤
      ENNReal.ofReal (8 * B * (∑' ν : MixedFastIndex Sp, (1 / 2 : ℝ) ^ additiveFastDegree ν) *
        ‖Dv‖ ^ (s₀ - 1)) ∧
    (∑' α : Fin (Sp.left.count + Sp.right.count) →₀ ℕ,
        ‖mixedStateComposition Sp G φ ⇑α‖ₑ *
          (ENNReal.ofReal (A / 2) ^ (∑ i, α i) * ‖Dv‖ₑ ^ fastDampingSteps Sp input ⇑α)) ≤
      ENNReal.ofReal (2 * (B * (∑' ν : MixedFastIndex Sp, (1 / 2 : ℝ) ^ additiveFastDegree ν))) ∧
    (∑' α : Fin (Sp.left.count + Sp.right.count) →₀ ℕ,
        ‖mixedStateComposition Sp G' φ' ⇑α‖ₑ *
          (ENNReal.ofReal (A / 2) ^ (∑ i, α i) * ‖Dv‖ₑ ^ fastDampingSteps Sp input ⇑α)) ≤
      ENNReal.ofReal (2 * (B * (∑' ν : MixedFastIndex Sp, (1 / 2 : ℝ) ^ additiveFastDegree ν))) := by
  set Gs := ∑' ν : MixedFastIndex Sp, (1 / 2 : ℝ) ^ additiveFastDegree ν with hGs_def
  have hGs : 0 ≤ Gs := tsum_nonneg fun _ => by positivity
  set t := ‖Dv‖ with ht_def
  have ht : 0 ≤ t := norm_nonneg _
  have hA2 : 0 ≤ A / 2 := by positivity
  set T : ℝ≥0∞ := ‖Dv‖ₑ with hT_def
  have hT_eq : T = ENNReal.ofReal t := (ofReal_norm Dv).symm
  have hT1 : T ≤ 1 := by rw [hT_eq]; exact ENNReal.ofReal_le_one.mpr hDv1
  set Wt : (Fin (Sp.left.count + Sp.right.count) →₀ ℕ) → ℝ≥0∞ := fun α =>
    ENNReal.ofReal (A / 2) ^ (∑ i, α i) * T ^ fastDampingSteps Sp input ⇑α with hWt_def
  have hWt : ∀ α β, Wt (α + β) ≤ Wt α * Wt β :=
    cutoffWeight_mul_le Sp hSp input (Real.toNNReal (A / 2)) hT1
  have hWt0 : Wt 0 ≤ 1 := cutoffWeight_zero Sp input (Real.toNNReal (A / 2)) T
  have hWt_le : ∀ α, Wt α ≤ ENNReal.ofReal (A / 2) ^ (∑ i, α i) := fun α => by
    calc Wt α ≤ ENNReal.ofReal (A / 2) ^ (∑ i, α i) * 1 :=
          mul_le_mul' le_rfl (pow_le_one₀ zero_le hT1)
      _ = _ := mul_one _
  -- coefficient majorants
  let τ : (Fin (Sp.left.count + Sp.right.count) →₀ ℕ) → ℕ → ℝ≥0∞ := fun κ j =>
    ENNReal.ofReal (B * A⁻¹ ^ (∑ i, κ i) * ρ⁻¹ ^ j)
  let τd : (Fin (Sp.left.count + Sp.right.count) →₀ ℕ) → ℕ → ℝ≥0∞ := fun κ j =>
    if s₀ ≤ fastDampingSteps Sp input ⇑κ then 2 * τ κ j else 0
  let w : (Fin (Sp.left.count + Sp.right.count) →₀ ℕ) → ℝ≥0∞ := fun α => ‖φ' ⇑α‖ₑ
  let wd : (Fin (Sp.left.count + Sp.right.count) →₀ ℕ) → ℝ≥0∞ := fun α =>
    if s₀ ≤ fastDampingSteps Sp input ⇑α then 2 * ‖φ' ⇑α‖ₑ else 0
  have hτ' : ∀ κ j, ‖iteratedDeriv j (G' (fun i => κ i)) 0 / (j.factorial : ℂ)‖ₑ ≤ τ κ j :=
    fun κ j => by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hT' ⇑κ j)
  have hτ : ∀ κ j, ‖iteratedDeriv j (G (fun i => κ i)) 0 / (j.factorial : ℂ)‖ₑ ≤ τ κ j :=
    fun κ j => by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((hTle ⇑κ j).trans (hT' ⇑κ j))
  have hτd : ∀ κ j, ‖iteratedDeriv j (G (fun i => κ i)) 0 / (j.factorial : ℂ) -
      iteratedDeriv j (G' (fun i => κ i)) 0 / (j.factorial : ℂ)‖ₑ ≤ τd κ j := by
    intro κ j
    by_cases heq : iteratedDeriv j (G (fun i => κ i)) 0 / (j.factorial : ℂ) =
        iteratedDeriv j (G' (fun i => κ i)) 0 / (j.factorial : ℂ)
    · rw [heq, sub_self, enorm_zero]; exact zero_le
    · have hs := hTd ⇑κ j heq
      simp only [τd, if_pos hs]
      calc _ ≤ _ := enorm_sub_le
        _ ≤ τ κ j + τ κ j := add_le_add (hτ κ j) (hτ' κ j)
        _ = 2 * τ κ j := (two_mul _).symm
  have hw : ∀ α, ‖φ (fun i => α i)‖ₑ ≤ w α := fun α => by
    simp only [w, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hφle _)
  have hw' : ∀ α, ‖φ' (fun i => α i)‖ₑ ≤ w α := fun α => le_rfl
  have hwd : ∀ α, ‖φ (fun i => α i) - φ' (fun i => α i)‖ₑ ≤ wd α := by
    intro α
    by_cases heq : φ (fun i => α i) = φ' (fun i => α i)
    · rw [heq, sub_self, enorm_zero]; exact zero_le
    · have hs := hφd _ heq
      simp only [wd, if_pos hs]
      calc _ ≤ _ := enorm_sub_le
        _ ≤ ‖φ' ⇑α‖ₑ + ‖φ' ⇑α‖ₑ := add_le_add (hw α) le_rfl
        _ = 2 * ‖φ' ⇑α‖ₑ := (two_mul _).symm
  -- weighted sums of the majorants
  have hK1a : ∀ j, (∑' κ, τ κ j * ENNReal.ofReal (A / 2) ^ (∑ i, κ i)) =
      ENNReal.ofReal (B * ρ⁻¹ ^ j * Gs) := by
    intro j
    calc
      (∑' κ, τ κ j * ENNReal.ofReal (A / 2) ^ (∑ i, κ i)) =
          ∑' κ : Fin (Sp.left.count + Sp.right.count) →₀ ℕ,
            ENNReal.ofReal (B * ρ⁻¹ ^ j * (1 / 2) ^ additiveFastDegree ⇑κ) := by
        refine tsum_congr fun κ => ?_
        simp only [τ]
        rw [← ENNReal.ofReal_pow hA2, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hk : additiveFastDegree ⇑κ = ∑ i, κ i := rfl
        rw [hk]
        have : A⁻¹ ^ (∑ i, κ i) * (A / 2) ^ (∑ i, κ i) = (1 / 2) ^ (∑ i, κ i) := by
          rw [← mul_pow]; congr 1; field_simp
        calc B * A⁻¹ ^ (∑ i, κ i) * ρ⁻¹ ^ j * (A / 2) ^ (∑ i, κ i) =
            B * ρ⁻¹ ^ j * (A⁻¹ ^ (∑ i, κ i) * (A / 2) ^ (∑ i, κ i)) := by ring
          _ = _ := by rw [this]
      _ = ENNReal.ofReal (B * ρ⁻¹ ^ j * Gs) := by
        rw [← cutoff_tsum_reindex (fun μ => ENNReal.ofReal (B * ρ⁻¹ ^ j *
          (1 / 2) ^ additiveFastDegree μ)), ← ENNReal.ofReal_tsum_of_nonneg
          (fun _ => by positivity) ((cutoff_summable_half_pow _).mul_left _), tsum_mul_left]
  have hK1 : ∀ j, (∑' κ, τ κ j * Wt κ) ≤ ENNReal.ofReal (B * ρ⁻¹ ^ j * Gs) := fun j =>
    (ENNReal.tsum_le_tsum fun κ => mul_le_mul' le_rfl (hWt_le κ)).trans (hK1a j).le
  have hTpow : ∀ k, T ^ k = ENNReal.ofReal (t ^ k) := fun k => by
    rw [hT_eq, ENNReal.ofReal_pow ht]
  have hK1d : ∀ j, (∑' κ, τd κ j * Wt κ) ≤
      ENNReal.ofReal (t ^ s₀ * (2 * (B * ρ⁻¹ ^ j * Gs))) := by
    intro j
    calc
      (∑' κ, τd κ j * Wt κ) ≤ T ^ s₀ * ∑' κ, τd κ j * ENNReal.ofReal (A / 2) ^ (∑ i, κ i) := by
        refine cutoff_tsum_support_pow _ _ _ hT1 s₀ fun κ hκ => ?_
        by_contra hlt
        exact hκ (by simp only [τd, if_neg hlt])
      _ ≤ T ^ s₀ * ∑' κ, 2 * (τ κ j * ENNReal.ofReal (A / 2) ^ (∑ i, κ i)) := by
        refine mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun κ => ?_)
        simp only [τd]
        split_ifs
        · rw [mul_assoc]
        · simp
      _ = ENNReal.ofReal (t ^ s₀ * (2 * (B * ρ⁻¹ ^ j * Gs))) := by
        rw [ENNReal.tsum_mul_left, hK1a, hTpow, ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  have hK2 : (∑' α, w α * Wt α) ≤ ENNReal.ofReal (t * (1 / 32)) := by
    calc
      (∑' α, w α * Wt α) ≤ T ^ 1 * ∑' α, w α * ENNReal.ofReal (A / 2) ^ (∑ i, α i) := by
        refine cutoff_tsum_support_pow _ _ _ hT1 1 fun α hα => hφs _ ?_
        intro h0; exact hα (by simp only [w, h0, enorm_zero])
      _ ≤ T ^ 1 * ENNReal.ofReal (1 / 32) := by gcongr
      _ = _ := by rw [hTpow, pow_one, ← ENNReal.ofReal_mul ht]
  have hK2d : (∑' α, wd α * Wt α) ≤ ENNReal.ofReal (t ^ s₀ * (2 / 32)) := by
    calc
      (∑' α, wd α * Wt α) ≤ T ^ s₀ * ∑' α, wd α * ENNReal.ofReal (A / 2) ^ (∑ i, α i) := by
        refine cutoff_tsum_support_pow _ _ _ hT1 s₀ fun α hα => ?_
        by_contra hlt
        exact hα (by simp only [wd, if_neg hlt])
      _ ≤ T ^ s₀ * ∑' α, 2 * (w α * ENNReal.ofReal (A / 2) ^ (∑ i, α i)) := by
        refine mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun α => ?_)
        simp only [wd, w]
        split_ifs
        · rw [mul_assoc]
        · simp
      _ ≤ T ^ s₀ * (2 * ENNReal.ofReal (1 / 32)) := by
        rw [ENNReal.tsum_mul_left]; gcongr
      _ = _ := by
        rw [hTpow, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by positivity)]
        norm_num
  have hK3 : ∀ j, (∑' ν, cutoffPow w j ν * Wt ν) ≤ ENNReal.ofReal ((t / 32) ^ j) := fun j => by
    calc (∑' ν, cutoffPow w j ν * Wt ν) ≤ (∑' α, w α * Wt α) ^ j :=
          cutoff_tsum_pow_le Wt hWt hWt0 w j
      _ ≤ ENNReal.ofReal (t * (1 / 32)) ^ j := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_pow (by positivity)]; congr 2; ring
  -- the composition coefficients
  let Y2 : ℕ → (Fin (Sp.left.count + Sp.right.count) →₀ ℕ) → ℝ≥0∞ := fun j ν =>
    ∑ q ∈ Finset.HasAntidiagonal.antidiagonal ν, ((j : ℝ≥0∞) * cutoffPow w (j - 1) q.1) * wd q.2
  have hsub : ∀ α : Fin (Sp.left.count + Sp.right.count) →₀ ℕ,
      ‖mixedStateComposition Sp G φ ⇑α - mixedStateComposition Sp G' φ' ⇑α‖ₑ ≤
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal α,
          ∑' j, (τd p.1 j * cutoffPow w j p.2 + τ p.1 j * Y2 j p.2) := by
    intro α
    have h := cutoff_comp_sub_enorm_le Sp G G' hφ0 hφ0' τ τd w wd hτ' hτd hw hw' hwd ⇑α
    rwa [Finsupp.equivFunOnFinite_symm_coe] at h
  have hone : ∀ (H : MixedFastIndex Sp → ℂ → ℂ) (ψ : MixedFastIndex Sp → ℂ), ψ 0 = 0 →
      (∀ κ j, ‖iteratedDeriv j (H (fun i => κ i)) 0 / (j.factorial : ℂ)‖ₑ ≤ τ κ j) →
      (∀ α, ‖ψ (fun i => α i)‖ₑ ≤ w α) →
      (∑' α : Fin (Sp.left.count + Sp.right.count) →₀ ℕ,
        ‖mixedStateComposition Sp H ψ ⇑α‖ₑ * Wt α) ≤ ENNReal.ofReal (2 * (B * Gs)) := by
    intro H ψ hψ0 hHτ hψw
    calc
      (∑' α : Fin (Sp.left.count + Sp.right.count) →₀ ℕ,
          ‖mixedStateComposition Sp H ψ ⇑α‖ₑ * Wt α) ≤
          ∑' α, (∑ p ∈ Finset.HasAntidiagonal.antidiagonal α,
            ∑' j, τ p.1 j * cutoffPow w j p.2) * Wt α := by
        refine ENNReal.tsum_le_tsum fun α => mul_le_mul' ?_ le_rfl
        have h := cutoff_comp_enorm_le Sp H hψ0 τ w hHτ hψw ⇑α
        rwa [Finsupp.equivFunOnFinite_symm_coe] at h
      _ ≤ ∑' j, (∑' κ, τ κ j * Wt κ) * ∑' ν, cutoffPow w j ν * Wt ν :=
        cutoff_tsum_weighted_le Wt hWt τ (fun j => cutoffPow w j)
      _ ≤ ENNReal.ofReal (2 * (B * Gs)) := by
        refine cutoff_tsum_geom_ofReal (B * Gs) (by positivity) _ fun j => ?_
        calc
          (∑' κ, τ κ j * Wt κ) * (∑' ν, cutoffPow w j ν * Wt ν) ≤
              ENNReal.ofReal (B * ρ⁻¹ ^ j * Gs) * ENNReal.ofReal ((t / 32) ^ j) :=
            mul_le_mul' (hK1 j) (hK3 j)
          _ = ENNReal.ofReal (B * Gs * (ρ⁻¹ ^ j * (t / 32) ^ j)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
          _ ≤ ENNReal.ofReal (B * Gs * (1 / 2) ^ j) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
              (cutoff_geom_zero ht hρ hρD j) (by positivity))
  have hS : (∑' α : Fin (Sp.left.count + Sp.right.count) →₀ ℕ,
      ‖mixedStateComposition Sp G φ ⇑α‖ₑ * Wt α) ≤ ENNReal.ofReal (2 * (B * Gs)) :=
    hone G φ hφ0 hτ hw
  have hS' : (∑' α : Fin (Sp.left.count + Sp.right.count) →₀ ℕ,
      ‖mixedStateComposition Sp G' φ' ⇑α‖ₑ * Wt α) ≤ ENNReal.ofReal (2 * (B * Gs)) :=
    hone G' φ' hφ0' hτ' hw'
  have hdiff : (∑' α : Fin (Sp.left.count + Sp.right.count) →₀ ℕ,
      ‖mixedStateComposition Sp G φ ⇑α - mixedStateComposition Sp G' φ' ⇑α‖ₑ * Wt α) ≤
      ENNReal.ofReal (8 * B * Gs * t ^ (s₀ - 1)) := by
    calc
      (∑' α : Fin (Sp.left.count + Sp.right.count) →₀ ℕ,
          ‖mixedStateComposition Sp G φ ⇑α - mixedStateComposition Sp G' φ' ⇑α‖ₑ * Wt α) ≤
          ∑' α, (∑ p ∈ Finset.HasAntidiagonal.antidiagonal α,
            ∑' j, (τd p.1 j * cutoffPow w j p.2 + τ p.1 j * Y2 j p.2)) * Wt α :=
        ENNReal.tsum_le_tsum fun α => mul_le_mul' (hsub α) le_rfl
      _ = (∑' α, (∑ p ∈ Finset.HasAntidiagonal.antidiagonal α,
            ∑' j, τd p.1 j * cutoffPow w j p.2) * Wt α) +
          ∑' α, (∑ p ∈ Finset.HasAntidiagonal.antidiagonal α,
            ∑' j, τ p.1 j * Y2 j p.2) * Wt α := by
        rw [← ENNReal.tsum_add]
        refine tsum_congr fun α => ?_
        rw [← add_mul, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [ENNReal.tsum_add]
      _ ≤ (∑' j, (∑' κ, τd κ j * Wt κ) * ∑' ν, cutoffPow w j ν * Wt ν) +
          ∑' j, (∑' κ, τ κ j * Wt κ) * ∑' ν, Y2 j ν * Wt ν :=
        add_le_add (cutoff_tsum_weighted_le Wt hWt τd (fun j => cutoffPow w j))
          (cutoff_tsum_weighted_le Wt hWt τ Y2)
      _ ≤ ENNReal.ofReal (2 * (2 * B * Gs * t ^ (s₀ - 1))) +
          ENNReal.ofReal (2 * (B * Gs * t ^ (s₀ - 1))) := by
        refine add_le_add (cutoff_tsum_geom_ofReal _ (by positivity) _ fun j => ?_)
          (cutoff_tsum_geom_ofReal _ (by positivity) _ fun j => ?_)
        · calc
            (∑' κ, τd κ j * Wt κ) * (∑' ν, cutoffPow w j ν * Wt ν) ≤
                ENNReal.ofReal (t ^ s₀ * (2 * (B * ρ⁻¹ ^ j * Gs))) *
                  ENNReal.ofReal ((t / 32) ^ j) :=
              mul_le_mul' (hK1d j) (hK3 j)
            _ = ENNReal.ofReal (2 * B * Gs * t ^ s₀ * (ρ⁻¹ ^ j * (t / 32) ^ j)) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
            _ ≤ ENNReal.ofReal (2 * B * Gs * t ^ (s₀ - 1) * (1 / 2) ^ j) :=
              ENNReal.ofReal_le_ofReal
                (cutoff_geom_one ht hDv1 hρ hρD (by positivity) hs₀ j)
        · calc
            (∑' κ, τ κ j * Wt κ) * (∑' ν, Y2 j ν * Wt ν) ≤
                ENNReal.ofReal (B * ρ⁻¹ ^ j * Gs) *
                  ((j : ℝ≥0∞) * ENNReal.ofReal ((t / 32) ^ (j - 1)) *
                    ENNReal.ofReal (t ^ s₀ * (2 / 32))) := by
              refine mul_le_mul' (hK1 j) ?_
              refine (cutoff_tsum_powDiff_le Wt hWt hWt0 w wd j).trans ?_
              refine mul_le_mul' (mul_le_mul' le_rfl ?_) hK2d
              calc (∑' α, w α * Wt α) ^ (j - 1) ≤ ENNReal.ofReal (t * (1 / 32)) ^ (j - 1) := by
                    gcongr
                _ = ENNReal.ofReal ((t / 32) ^ (j - 1)) := by
                  rw [← ENNReal.ofReal_pow (by positivity)]; congr 2; ring
            _ = ENNReal.ofReal (B * Gs * ρ⁻¹ ^ j *
                  ((j : ℝ) * (t / 32) ^ (j - 1) * (t ^ s₀ * (2 / 32)))) := by
              rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
            _ ≤ ENNReal.ofReal (B * Gs * t ^ (s₀ - 1) * (1 / 2) ^ j) :=
              ENNReal.ofReal_le_ofReal
                (cutoff_geom_two ht hDv1 hρ hρD (by positivity) hs₀ j)
      _ ≤ ENNReal.ofReal (8 * B * Gs * t ^ (s₀ - 1)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [show 0 ≤ B * Gs * t ^ (s₀ - 1) by positivity])
  exact ⟨hdiff, hS, hS'⟩

private theorem cutoff_comp_layer (Sp : MixedSpec) (hSp : Sp.damped = true) (input : Bool)
    (G G' : MixedFastIndex Sp → ℂ → ℂ) (φ φ' : MixedFastIndex Sp → ℂ)
    (hφ0 : φ 0 = 0) (hφ0' : φ' 0 = 0)
    (amp : ComplexSpace (Sp.left.count + Sp.right.count)) (Dv : ℂ) {A B ρ : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hρ : 0 < ρ) (hamp : ‖amp‖ ≤ A / 2) (hDv1 : ‖Dv‖ ≤ 1)
    (hρD : ‖Dv‖ ≤ 2 * ρ) {s₀ : ℕ} (hs₀ : 1 ≤ s₀)
    (hT' : ∀ κ j, ‖iteratedDeriv j (G' κ) 0 / (j.factorial : ℂ)‖ ≤
      B * A⁻¹ ^ additiveFastDegree κ * ρ⁻¹ ^ j)
    (hTle : ∀ κ j, ‖iteratedDeriv j (G κ) 0 / (j.factorial : ℂ)‖ ≤
      ‖iteratedDeriv j (G' κ) 0 / (j.factorial : ℂ)‖)
    (hTd : ∀ κ j, iteratedDeriv j (G κ) 0 / (j.factorial : ℂ) ≠
      iteratedDeriv j (G' κ) 0 / (j.factorial : ℂ) → s₀ ≤ fastDampingSteps Sp input κ)
    (hφle : ∀ α, ‖φ α‖ ≤ ‖φ' α‖) (hφd : ∀ α, φ α ≠ φ' α → s₀ ≤ fastDampingSteps Sp input α)
    (hφs : ∀ α, φ' α ≠ 0 → 1 ≤ fastDampingSteps Sp input α)
    (hφsum : (∑' α : Fin (Sp.left.count + Sp.right.count) →₀ ℕ,
      ‖φ' ⇑α‖ₑ * ENNReal.ofReal (A / 2) ^ (∑ i, α i)) ≤ ENNReal.ofReal (1 / 32)) :
    ‖fastLayerEval Sp input (mixedStateComposition Sp G φ) amp Dv -
        fastLayerEval Sp input (mixedStateComposition Sp G' φ') amp Dv‖ ≤
      8 * B * (∑' ν : MixedFastIndex Sp, (1 / 2 : ℝ) ^ additiveFastDegree ν) *
        ‖Dv‖ ^ (s₀ - 1) ∧
    ‖fastLayerEval Sp input (mixedStateComposition Sp G φ) amp Dv‖ ≤
      2 * B * (∑' ν : MixedFastIndex Sp, (1 / 2 : ℝ) ^ additiveFastDegree ν) ∧
    ‖fastLayerEval Sp input (mixedStateComposition Sp G' φ') amp Dv‖ ≤
      2 * B * (∑' ν : MixedFastIndex Sp, (1 / 2 : ℝ) ^ additiveFastDegree ν) := by
  obtain ⟨hdiff, hS, hS'⟩ := cutoff_comp_layer_sum Sp hSp input G G' φ φ' hφ0 hφ0' amp Dv hA hB hρ
    hamp hDv1 hρD hs₀ hT' hTle hTd hφle hφd hφs hφsum
  have hA2 : 0 ≤ A / 2 := by positivity
  have hfin : ∀ {X : ℝ≥0∞} {c : ℝ}, X ≤ ENNReal.ofReal c → X ≠ ∞ := fun h =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hGs : 0 ≤ ∑' ν : MixedFastIndex Sp, (1 / 2 : ℝ) ^ additiveFastDegree ν :=
    tsum_nonneg fun _ => by positivity
  refine ⟨?_, ?_, ?_⟩
  · refine cutoff_enorm_le_ofReal (by positivity) ?_
    unfold fastLayerEval
    exact (cutoff_series_sub_enorm_le _ _ amp Dv (fastDampingSteps Sp input) hA2 hamp
      (hfin hS) (hfin hS')).trans hdiff
  · refine cutoff_enorm_le_ofReal (by positivity) ?_
    unfold fastLayerEval
    refine (cutoff_series_enorm_le _ amp Dv (fastDampingSteps Sp input) hA2 hamp).trans ?_
    exact hS.trans_eq (by ring_nf)
  · refine cutoff_enorm_le_ofReal (by positivity) ?_
    unfold fastLayerEval
    refine (cutoff_series_enorm_le _ amp Dv (fastDampingSteps Sp input) hA2 hamp).trans ?_
    exact hS'.trans_eq (by ring_nf)

end

section

private theorem cutoff_domain_mono {S : MixedSpec} {N N' M : ℕ} (hNN' : N ≤ N') {R : ℝ}
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N' M R) :
    x ∈ mixedFastChartDomain S N M R := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx
  have hN : (N : ℝ) ≤ N' := by exact_mod_cast hNN'
  exact ⟨lt_of_le_of_lt (by linarith) h1, h2, h3, h4, h5, h6⟩

section Trunc

variable {S : MixedSpec} (Φ : MixedFastChartLibrary S) {N N' M : ℕ} (hN : 1 ≤ N) (hN' : 1 ≤ N')
  (hM : 1 ≤ M) (hNN' : N ≤ N')

include hNN' in
private theorem cutoff_trunc_graph {x : MixedChartParameter S}
    (hx : x ∈ mixedFastChartDomain S N' M (4 * Φ.parameterRadius)) (μ : MixedFastIndex S) :
    (Φ.chart N M hN hM).graph μ x =
      if mixedChartLeftCharge S μ < N then (Φ.chart N' M hN' hM).graph μ x else 0 := by
  split_ifs with hlt
  · exact ((Φ.compatible N' M hN' hM N M hN hM hNN' le_rfl μ x 0 hx (cutoff_domain_mono hNN' hx)
      (by rw [norm_zero]; linarith [Φ.state_positive])).1 hlt)
  · exact (Φ.chart N M hN hM).graph_support μ x hlt

include hNN' in
private theorem cutoff_trunc_beta {x : MixedChartParameter S}
    (hx : x ∈ mixedFastChartDomain S N' M (4 * Φ.parameterRadius)) (μ : MixedFastIndex S) :
    (Φ.chart N M hN hM).beta μ x =
      if mixedChartLeftCharge S μ < N then (Φ.chart N' M hN' hM).beta μ x else 0 := by
  split_ifs with hlt
  · by_cases hbal : mixedChartImbalance S μ = 0
    · have hrc : mixedChartRightCharge S μ < N := by
        have : mixedChartRightCharge S μ = mixedChartLeftCharge S μ := sub_eq_zero.mp hbal
        rw [this]; exact hlt
      exact (Φ.compatible N' M hN' hM N M hN hM hNN' le_rfl μ x 0 hx (cutoff_domain_mono hNN' hx)
        (by rw [norm_zero]; linarith [Φ.state_positive])).2.2.1 hlt hrc
    · rw [(Φ.chart N M hN hM).beta_support μ x (Or.inl hbal),
        (Φ.chart N' M hN' hM).beta_support μ x (Or.inl hbal)]
  · exact (Φ.chart N M hN hM).beta_support μ x (Or.inr (Or.inl hlt))

include hNN' in
private theorem cutoff_trunc_fiber {x : MixedChartParameter S}
    (hx : x ∈ mixedFastChartDomain S N' M (4 * Φ.parameterRadius)) {m : ℕ} (hm1 : 1 ≤ m)
    (hmM : m ≤ M) (μ : MixedFastIndex S) :
    (Φ.chart N M hN hM).fiber m μ x =
      if mixedChartLeftCharge S μ < N then (Φ.chart N' M hN' hM).fiber m μ x else 0 := by
  split_ifs with hlt
  · exact (Φ.compatible N' M hN' hM N M hN hM hNN' le_rfl μ x 0 hx (cutoff_domain_mono hNN' hx)
      (by rw [norm_zero]; linarith [Φ.state_positive])).2.2.2 m hm1 hmM hlt
  · exact (Φ.chart N M hN hM).fiber_support m μ x hlt

include hNN' in
private theorem cutoff_trunc_input {x : MixedChartParameter S}
    (hx : x ∈ mixedFastChartDomain S N' M (4 * Φ.parameterRadius)) {v : ℂ}
    (hv : ‖v‖ < 4 * Φ.stateRadius) (μ : MixedFastIndex S) :
    (Φ.chart N M hN hM).inputLog μ (x, v) =
      if mixedChartRightCharge S μ < N then (Φ.chart N' M hN' hM).inputLog μ (x, v) else 0 := by
  split_ifs with hlt
  · exact ((Φ.compatible N' M hN' hM N M hN hM hNN' le_rfl μ x v hx (cutoff_domain_mono hNN' hx)
      hv).2.1 hlt).1
  · exact (Φ.chart N M hN hM).input_support μ x v hlt

include hNN' in
private theorem cutoff_trunc_constant {x : MixedChartParameter S}
    (hx : x ∈ mixedFastChartDomain S N' M (4 * Φ.parameterRadius)) (μ : MixedFastIndex S) :
    (Φ.chart N M hN hM).inputConstant μ x =
      if mixedChartRightCharge S μ < N then (Φ.chart N' M hN' hM).inputConstant μ x else 0 := by
  split_ifs with hlt
  · exact ((Φ.compatible N' M hN' hM N M hN hM hNN' le_rfl μ x 0 hx (cutoff_domain_mono hNN' hx)
      (by rw [norm_zero]; linarith [Φ.state_positive])).2.1 hlt).2
  · exact (Φ.chart N M hN hM).constant_support μ x hlt

end Trunc

/-- In the damped model both layer charges are monotone in the fast index. -/
private theorem cutoff_charge_mono (S : MixedSpec) (h : S.damped = true)
    {ν μ : MixedFastIndex S} (hνμ : ν ≤ μ) :
    mixedChartLeftCharge S ν ≤ mixedChartLeftCharge S μ ∧
      mixedChartRightCharge S ν ≤ mixedChartRightCharge S μ := by
  obtain ⟨h_left, h_right⟩ := S.damped_rates h
  constructor
  · change (∑ j, S.left.intercept j * (ν (Fin.castAdd S.right.count j) : ℚ)) ≤
      ∑ j, S.left.intercept j * (μ (Fin.castAdd S.right.count j) : ℚ)
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (hνμ (Fin.castAdd S.right.count j))) (le_of_lt (h_left j).2.1)
  · change (∑ j, S.right.intercept j * (ν (Fin.natAdd S.left.count j) : ℚ)) ≤
      ∑ j, S.right.intercept j * (μ (Fin.natAdd S.left.count j) : ℚ)
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (hνμ (Fin.natAdd S.left.count j))) (le_of_lt (h_right j).2.1)

private theorem cutoff_steps_ge (S : MixedSpec) (input : Bool) {μ : MixedFastIndex S} {N : ℕ}
    (hμ : (N : ℚ) ≤ (if input then mixedChartRightCharge S μ else mixedChartLeftCharge S μ)) :
    ⌊(N : ℝ) / (fastOmega S : ℝ)⌋₊ ≤ fastDampingSteps S input μ := by
  unfold fastDampingSteps
  have hcast : ⌊(((if input then mixedChartRightCharge S μ else mixedChartLeftCharge S μ) /
      fastOmega S : ℚ) : ℝ)⌋₊ =
      ⌊(if input then mixedChartRightCharge S μ else mixedChartLeftCharge S μ) / fastOmega S⌋₊ := by
    rw [← Int.floor_toNat, Rat.floor_cast, Int.floor_toNat]
  rw [← hcast, Rat.cast_div]
  apply Nat.floor_le_floor
  exact div_le_div_of_nonneg_right (by exact_mod_cast hμ) (fastOmega_pos S).le

private theorem cutoff_s0_pos (S : MixedSpec) {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ ⌊(N : ℝ) / (fastOmega S : ℝ)⌋₊ := by
  have hω1 : (fastOmega S : ℝ) ≤ 1 := by
    have hq : fastOmega S ≤ 1 := by
      rw [fastOmega_eq_inv_den]
      have : (1 : ℚ) ≤ (fastOmegaDen S : ℚ) := by exact_mod_cast fastOmegaDen_pos S
      rw [div_le_one (by linarith)]; exact this
    exact_mod_cast hq
  have hω := fastOmega_pos S
  apply Nat.le_floor
  rw [Nat.cast_one, le_div_iff₀ hω, one_mul]
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  linarith

private theorem cutoff_iteratedDeriv_trunc {f g : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (P : Prop) [Decidable P]
    (hfg : ∀ z ∈ Metric.ball (0 : ℂ) ρ, f z = if P then g z else 0) (j : ℕ) :
    iteratedDeriv j f 0 = if P then iteratedDeriv j g 0 else 0 := by
  by_cases hP : P
  · rw [if_pos hP]
    exact iteratedDeriv_eq_of_eqOn_open Metric.isOpen_ball
      (fun z hz => by rw [hfg z hz, if_pos hP]) j 0 (Metric.mem_ball_self hρ)
  · rw [if_neg hP]
    rw [iteratedDeriv_eq_of_eqOn_open (f₂ := fun _ => (0 : ℂ)) Metric.isOpen_ball
      (fun z hz => by rw [hfg z hz, if_neg hP]) j 0 (Metric.mem_ball_self hρ)]
    simp

private theorem cutoff_norm_le_of_tsum {S : MixedSpec} (g : MixedFastIndex S → ℂ) {A B : ℝ} (hA : 0 < A)
    (hs : Summable (fun μ => ‖g μ‖ * A ^ additiveFastDegree μ))
    (hB : (∑' μ, ‖g μ‖ * A ^ additiveFastDegree μ) ≤ B) (κ : MixedFastIndex S) :
    ‖g κ‖ ≤ B * A⁻¹ ^ additiveFastDegree κ := by
  have h1 : ‖g κ‖ * A ^ additiveFastDegree κ ≤ B :=
    (hs.le_tsum κ (fun _ _ => by positivity)).trans hB
  have hpos : 0 < A ^ additiveFastDegree κ := pow_pos hA _
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpos]
  exact h1

private theorem cutoff_cauchy_chart {S : MixedSpec} (Arr : MixedFastIndex S → MixedChartParameter S → ℂ)
    {D : Set (MixedChartParameter S)} (κ : MixedFastIndex S) (hA : AnalyticOnNhd ℂ (Arr κ) D)
    {c : ℂ} {η : ComplexSpace S.ordinaryDimension} {ρ Bκ : ℝ} (hρ : 0 < ρ)
    (hdisk : ∀ z : ℂ, ‖z‖ ≤ ρ → ((c, z, η) : MixedChartParameter S) ∈ D)
    (hb : ∀ z : ℂ, ‖z‖ ≤ ρ → ‖Arr κ (c, z, η)‖ ≤ Bκ) (j : ℕ) :
    ‖iteratedDeriv j (fun z => Arr κ (c, z, η)) 0 / (j.factorial : ℂ)‖ ≤ Bκ * ρ⁻¹ ^ j := by
  refine fastCutoffTail_cauchy_coeff hρ (fun z hz => ?_) (fun z hz => hb z ?_) j
  · have hz' : ‖z‖ ≤ ρ := by simpa using hz
    have hg : AnalyticAt ℂ (fun w : ℂ => ((c, w, η) : MixedChartParameter S)) z :=
      analyticAt_const.prod (analyticAt_id.prod analyticAt_const)
    exact (AnalyticAt.comp (g := Arr κ) (f := fun w : ℂ => ((c, w, η) : MixedChartParameter S))
      (hA (c, z, η) (hdisk z hz')) hg).differentiableAt
  · simpa using hz

end

section

/-- The integrated input unit of an input coordinate. -/
private def cutoffUnitPart {S : MixedSpec} (H : MixedChartStateArray S) (x : MixedChartParameter S) (v : ℂ)
    (μ : MixedFastIndex S) : ℂ :=
  v * ∫ s in (0 : ℝ)..1, mixedInputUnit H x (v * (s : ℂ)) μ

private theorem cutoff_unit_enorm_le {S : MixedSpec} (H : MixedChartStateArray S) (x : MixedChartParameter S)
    (w : ℂ) (win : (Fin (S.left.count + S.right.count) →₀ ℕ) → ℝ≥0∞)
    (h0 : H 0 (x, w) = 0) (hH : ∀ α, ‖H (fun i => α i) (x, w)‖ₑ ≤ win α) (μ : MixedFastIndex S) :
    ‖mixedInputUnit H x w μ‖ₑ ≤ ∑' j, cutoffPow win j (Finsupp.equivFunOnFinite.symm μ) := by
  unfold mixedInputUnit mixedCoefficientAnalytic
  simp only [h0, map_zero, sub_zero]
  rw [MvPolynomial.coeff_sum]
  refine (enorm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans (ENNReal.sum_le_tsum _))
  rw [MvPolynomial.coeff_C_mul, enorm_mul, iteratedDeriv_eq_iterate, Complex.iter_deriv_exp,
    Complex.exp_zero]
  have hc : ‖(1 : ℂ) / (j.factorial : ℂ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ENNReal.ofReal_le_one, norm_div, norm_one, Complex.norm_natCast]
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero j))
      (by positivity)
  calc ‖(1 : ℂ) / (j.factorial : ℂ)‖ₑ *
        ‖((finiteFastPolynomial (additiveFastDegree μ) fun ν => H ν (x, w)) ^ j).coeff
          (Finsupp.equivFunOnFinite.symm μ)‖ₑ ≤
      1 * cutoffPow win j (Finsupp.equivFunOnFinite.symm μ) :=
        mul_le_mul' hc (cutoff_enorm_coeff_pow_le _ win
          (cutoff_finiteFast_coeff_enorm_le _ hH) j _)
    _ = _ := one_mul _

private theorem cutoff_interval_integral_enorm_le (f : ℝ → ℂ) {C : ℝ≥0∞}
    (hf : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖f s‖ₑ ≤ C) :
    ‖∫ s in (0 : ℝ)..1, f s‖ₑ ≤ C := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  calc ‖∫ s in Set.Ioc (0 : ℝ) 1, f s‖ₑ ≤ ∫⁻ s in Set.Ioc (0 : ℝ) 1, ‖f s‖ₑ :=
        MeasureTheory.enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) 1, C := MeasureTheory.setLIntegral_mono measurable_const hf
    _ = C := by rw [MeasureTheory.setLIntegral_const, Real.volume_Ioc]; simp

private theorem cutoff_unitPart_enorm_le {S : MixedSpec} (H : MixedChartStateArray S)
    (x : MixedChartParameter S) (v : ℂ) {R : ℝ} (hv : ‖v‖ < R)
    (win : (Fin (S.left.count + S.right.count) →₀ ℕ) → ℝ≥0∞)
    (h0 : ∀ w : ℂ, ‖w‖ < R → H 0 (x, w) = 0)
    (hH : ∀ w : ℂ, ‖w‖ < R → ∀ α, ‖H (fun i => α i) (x, w)‖ₑ ≤ win α) (μ : MixedFastIndex S) :
    ‖cutoffUnitPart H x v μ‖ₑ ≤ ‖v‖ₑ * ∑' j, cutoffPow win j (Finsupp.equivFunOnFinite.symm μ) := by
  unfold cutoffUnitPart
  rw [enorm_mul]
  refine mul_le_mul' le_rfl (cutoff_interval_integral_enorm_le _ fun s hs => ?_)
  have hvs : ‖v * (s : ℂ)‖ < R := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]
    calc ‖v‖ * s ≤ ‖v‖ * 1 := mul_le_mul_of_nonneg_left hs.2 (norm_nonneg _)
      _ < R := by rw [mul_one]; exact hv
  exact cutoff_unit_enorm_le H x _ win (h0 _ hvs) (hH _ hvs) μ

private theorem cutoff_unitPart_tsum_le {S : MixedSpec} (H : MixedChartStateArray S)
    (x : MixedChartParameter S) (v : ℂ) {R a0 : ℝ} (hv : ‖v‖ < R) (ha0 : 0 ≤ a0)
    (win : (Fin (S.left.count + S.right.count) →₀ ℕ) → ℝ≥0∞)
    (h0 : ∀ w : ℂ, ‖w‖ < R → H 0 (x, w) = 0)
    (hH : ∀ w : ℂ, ‖w‖ < R → ∀ α, ‖H (fun i => α i) (x, w)‖ₑ ≤ win α)
    (hwin : (∑' α, win α * ENNReal.ofReal a0 ^ (∑ i, α i)) ≤ ENNReal.ofReal (1 / 16)) :
    (∑' α : Fin (S.left.count + S.right.count) →₀ ℕ,
        ‖cutoffUnitPart H x v ⇑α‖ₑ * ENNReal.ofReal a0 ^ (∑ i, α i)) ≤ ENNReal.ofReal (2 * R) := by
  set Wt : (Fin (S.left.count + S.right.count) →₀ ℕ) → ℝ≥0∞ := fun α =>
    ENNReal.ofReal a0 ^ (∑ i, α i) with hWt_def
  have hWt : ∀ α β, Wt (α + β) ≤ Wt α * Wt β := fun α β => by
    simp only [Wt, Finsupp.add_apply, Finset.sum_add_distrib, pow_add, le_rfl]
  have hWt0 : Wt 0 ≤ 1 := by
    show ENNReal.ofReal a0 ^ (∑ i, (0 : Fin (S.left.count + S.right.count) →₀ ℕ) i) ≤ 1
    simp
  calc
    (∑' α : Fin (S.left.count + S.right.count) →₀ ℕ,
        ‖cutoffUnitPart H x v ⇑α‖ₑ * Wt α) ≤
        ∑' α, (‖v‖ₑ * ∑' j, cutoffPow win j α) * Wt α := by
      refine ENNReal.tsum_le_tsum fun α => mul_le_mul' ?_ le_rfl
      have h := cutoff_unitPart_enorm_le H x v hv win h0 hH ⇑α
      rwa [Finsupp.equivFunOnFinite_symm_coe] at h
    _ = ‖v‖ₑ * ∑' j, ∑' α, cutoffPow win j α * Wt α := by
      simp_rw [mul_assoc, ← ENNReal.tsum_mul_right]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
    _ ≤ ENNReal.ofReal R * ENNReal.ofReal (2 * 1) := by
      refine mul_le_mul' ?_ ?_
      · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hv.le
      · refine cutoff_tsum_geom_ofReal 1 zero_le_one _ fun j => ?_
        calc (∑' α, cutoffPow win j α * Wt α) ≤ (∑' α, win α * Wt α) ^ j :=
              cutoff_tsum_pow_le Wt hWt hWt0 win j
          _ ≤ ENNReal.ofReal (1 / 16) ^ j := by gcongr
          _ = ENNReal.ofReal ((1 / 16) ^ j) := by rw [ENNReal.ofReal_pow (by norm_num)]
          _ ≤ ENNReal.ofReal (1 * (1 / 2) ^ j) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [one_mul]
            exact pow_le_pow_left₀ (by norm_num) (by norm_num) j
    _ = ENNReal.ofReal (2 * R) := by
      rw [← ENNReal.ofReal_mul (by linarith [norm_nonneg v])]; congr 1; ring

/-- The input substitution splits into the substituted constant and the integrated unit. -/
private theorem cutoff_input_split {S : MixedSpec} (H : MixedChartStateArray S) (f β : MixedChartArray S)
    (c : ℂ) (η : ComplexSpace S.ordinaryDimension) (v : ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hβ0 : β 0 (c, 0, η) = 0)
    (hind : ∀ z ∈ Metric.ball (0 : ℂ) ρ, ∀ s ∈ Set.uIcc (0 : ℝ) 1, ∀ ν,
      H ν ((c, z, η), v * (s : ℂ)) = H ν ((c, 0, η), v * (s : ℂ)))
    (μ : MixedFastIndex S) :
    mixedInputDetuningSubstitution S H f β (c, 0, η) v μ =
      mixedDetuningSubstitution S f β (c, 0, η) μ + cutoffUnitPart H (c, 0, η) v μ := by
  unfold mixedInputDetuningSubstitution mixedDetuningSubstitution
  refine mixedStateComposition_add_const_of_open S
    (G₁ := fun ν z => mixedInputCoordinate H f (c, z, η) v ν) (G₀ := fun ν z => f ν (c, z, η))
    (I_const := cutoffUnitPart H (c, 0, η) v) hβ0 Metric.isOpen_ball
    (Metric.mem_ball_self hρ) ?_ μ
  intro κ z hz
  show mixedInputCoordinate H f (c, z, η) v κ = f κ (c, z, η) + cutoffUnitPart H (c, 0, η) v κ
  have hint : (∫ s in (0 : ℝ)..1, mixedInputUnit H (c, z, η) (v * (s : ℂ)) κ) =
      ∫ s in (0 : ℝ)..1, mixedInputUnit H (c, 0, η) (v * (s : ℂ)) κ := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    show mixedCoefficientAnalytic Complex.exp (fun ν => H ν ((c, z, η), v * (s : ℂ))) κ =
      mixedCoefficientAnalytic Complex.exp (fun ν => H ν ((c, 0, η), v * (s : ℂ))) κ
    rw [show (fun ν => H ν ((c, z, η), v * (s : ℂ))) = (fun ν => H ν ((c, 0, η), v * (s : ℂ))) from
      funext (hind z hz s hs)]
  unfold mixedInputCoordinate cutoffUnitPart
  rw [hint]

end

section

/-- The radius of the detuning disk. -/
private def cutoffRho (M : ℕ) (Dv : ℂ) (δ : ℝ) : ℝ := max (‖Dv‖ / 2) (δ / (4 * M))

private theorem cutoffRho_pos {M : ℕ} (hM : 1 ≤ M) (Dv : ℂ) {δ : ℝ} (hδ : 0 < δ) : 0 < cutoffRho M Dv δ :=
  lt_max_of_lt_right (div_pos hδ (by
    have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith))

private theorem cutoffRho_ge (M : ℕ) (Dv : ℂ) (δ : ℝ) : ‖Dv‖ ≤ 2 * cutoffRho M Dv δ := by
  have := le_max_left (‖Dv‖ / 2) (δ / (4 * M)); unfold cutoffRho; linarith

/-- The constant and power of the meromorphic bounds at fiber order bound `M`. -/
private def cutoffMeroK {S : MixedSpec} (Φ : MixedFastChartLibrary S) (M : ℕ) (hM : 1 ≤ M) : ℝ :=
  (Φ.meromorphic_bounds M hM).choose

private def cutoffMeroP {S : MixedSpec} (Φ : MixedFastChartLibrary S) (M : ℕ) (hM : 1 ≤ M) : ℕ :=
  (Φ.meromorphic_bounds M hM).choose_spec.choose

private theorem cutoffMeroK_pos {S : MixedSpec} (Φ : MixedFastChartLibrary S) (M : ℕ) (hM : 1 ≤ M) :
    0 < cutoffMeroK Φ M hM :=
  (Φ.meromorphic_bounds M hM).choose_spec.choose_spec.1

/-- The meromorphic bound at margin `δ / 2`. -/
private def cutoffB {S : MixedSpec} (Φ : MixedFastChartLibrary S) (M : ℕ) (hM : 1 ≤ M) (c : ℂ) (δ : ℝ) : ℝ :=
  cutoffMeroK Φ M hM * (1 + ‖c‖ + (δ / 2)⁻¹) ^ cutoffMeroP Φ M hM

private theorem cutoffB_nonneg {S : MixedSpec} (Φ : MixedFastChartLibrary S) (M : ℕ) (hM : 1 ≤ M) (c : ℂ)
    {δ : ℝ} (hδ : 0 < δ) : 0 ≤ cutoffB Φ M hM c δ := by
  unfold cutoffB
  have := cutoffMeroK_pos Φ M hM
  positivity

section Setup

variable {S : MixedSpec} (h : S.damped = true) (Φ : MixedFastChartLibrary S) {M : ℕ} (hM : 1 ≤ M)
  {N N' : ℕ} (hN : 1 ≤ N) (hN' : 1 ≤ N') (hNN' : N ≤ N') {c Dv : ℂ}
  {η : ComplexSpace S.ordinaryDimension} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
  (hx : ((c, (0 : ℂ), η) : MixedChartParameter S) ∈
    mixedFastChartDomain S N' M (4 * Φ.parameterRadius))
  (hmar : mixedChartPoleMargin S M (c, 0, η) δ)
  (hpf : ∀ z : ℂ, ‖z‖ ≤ ‖Dv‖ → mixedChartPoleFree S M c z) (hDv : ‖Dv‖ ≤ 1 / 2)

include hM hδ hδ1 hx hmar hpf hDv in
private theorem cutoff_disk {z : ℂ} (hz : ‖z‖ ≤ cutoffRho M Dv δ) :
    ((c, z, η) : MixedChartParameter S) ∈ mixedFastChartDomain S N' M (4 * Φ.parameterRadius) ∧
      mixedChartPoleMargin S M (c, z, η) (δ / 2) :=
  fastCutoffTail_disk_domain hM hδ hδ1 hDv hx hmar hpf hz

include hM hδ hδ1 hx hmar hpf hDv in
private theorem cutoff_mero_fiber {m : ℕ} (hm1 : 1 ≤ m) (hmM : m ≤ M) {z : ℂ}
    (hz : ‖z‖ ≤ cutoffRho M Dv δ) (κ : MixedFastIndex S) :
    ‖(Φ.chart N' M hN' hM).fiber m κ (c, z, η)‖ ≤
      cutoffB Φ M hM c δ * Φ.amplitude⁻¹ ^ additiveFastDegree κ := by
  obtain ⟨hdom, hmz⟩ := cutoff_disk Φ hM hδ hδ1 hx hmar hpf hDv hz
  have hspec := (Φ.meromorphic_bounds M hM).choose_spec.choose_spec.2 N' hN' (c, z, η) (δ / 2) hdom
    (by positivity) (by linarith) hmz
  obtain ⟨hs, hb⟩ := hspec.2.2 m hm1 hmM
  exact cutoff_norm_le_of_tsum _ Φ.amplitude_positive hs hb κ

include hM hδ hδ1 hx hmar hpf hDv in
private theorem cutoff_mero_constant {z : ℂ} (hz : ‖z‖ ≤ cutoffRho M Dv δ) (κ : MixedFastIndex S) :
    ‖(Φ.chart N' M hN' hM).inputConstant κ (c, z, η)‖ ≤
      cutoffB Φ M hM c δ * Φ.amplitude⁻¹ ^ additiveFastDegree κ := by
  obtain ⟨hdom, hmz⟩ := cutoff_disk Φ hM hδ hδ1 hx hmar hpf hDv hz
  have hspec := (Φ.meromorphic_bounds M hM).choose_spec.choose_spec.2 N' hN' (c, z, η) (δ / 2) hdom
    (by positivity) (by linarith) hmz
  exact cutoff_norm_le_of_tsum _ Φ.amplitude_positive hspec.1 hspec.2.1 κ

include hM hδ hδ1 hx hmar hpf hDv in
/-- Truncation of the slice coefficients of a chart array. -/
private theorem cutoff_slice_trunc (Arr Arr' : MixedFastIndex S → MixedChartParameter S → ℂ)
    (P : MixedFastIndex S → Prop) [DecidablePred P]
    (htr : ∀ x ∈ mixedFastChartDomain S N' M (4 * Φ.parameterRadius), ∀ κ,
      Arr κ x = if P κ then Arr' κ x else 0) (κ : MixedFastIndex S) (j : ℕ) :
    iteratedDeriv j (fun z => Arr κ (c, z, η)) 0 / (j.factorial : ℂ) =
      if P κ then iteratedDeriv j (fun z => Arr' κ (c, z, η)) 0 / (j.factorial : ℂ) else 0 := by
  have hρ := cutoffRho_pos hM Dv hδ
  rw [cutoff_iteratedDeriv_trunc hρ (P κ) (fun z hz => htr _ (cutoff_disk Φ hM hδ hδ1 hx hmar hpf hDv
    (le_of_lt (mem_ball_zero_iff.mp hz))).1 κ) j]
  split_ifs <;> simp

include h hNN' in
private theorem cutoff_beta_facts (hx' : ((c, (0 : ℂ), η) : MixedChartParameter S) ∈
      mixedFastChartDomain S N' M (4 * Φ.parameterRadius)) (input : Bool) :
    let β := fun μ => (Φ.chart N M hN hM).beta μ (c, 0, η)
    let β' := fun μ => (Φ.chart N' M hN' hM).beta μ (c, 0, η)
    β 0 = 0 ∧ β' 0 = 0 ∧ (∀ α, ‖β α‖ ≤ ‖β' α‖) ∧
      (∀ α, β α ≠ β' α → ⌊(N : ℝ) / (fastOmega S : ℝ)⌋₊ ≤ fastDampingSteps S input α) ∧
      (∀ α, β' α ≠ 0 → 1 ≤ fastDampingSteps S input α) ∧
      (∑' α : Fin (S.left.count + S.right.count) →₀ ℕ,
        ‖β' ⇑α‖ₑ * ENNReal.ofReal (Φ.amplitude / 2) ^ (∑ i, α i)) ≤ ENNReal.ofReal (1 / 32) := by
  intro β β'
  have htr := cutoff_trunc_beta Φ hN hN' hM hNN' hx'
  have hbal' : ∀ α, β' α ≠ 0 → α ≠ 0 ∧ mixedChartImbalance S α = 0 := by
    intro α hα
    refine ⟨fun h0 => hα ?_, by_contra fun hb => hα ?_⟩
    · exact (Φ.chart N' M hN' hM).beta_support α _ (Or.inr (Or.inr h0))
    · exact (Φ.chart N' M hN' hM).beta_support α _ (Or.inl hb)
  refine ⟨(Φ.chart N M hN hM).beta_support 0 _ (Or.inr (Or.inr rfl)),
    (Φ.chart N' M hN' hM).beta_support 0 _ (Or.inr (Or.inr rfl)), fun α => ?_, fun α hne => ?_,
    fun α hne => ?_, ?_⟩
  · simp only [β, β', htr α]
    split_ifs <;> simp
  · have hlc : ¬ mixedChartLeftCharge S α < N := by
      intro hlt; apply hne; simp only [β, β', htr α, if_pos hlt]
    have hβ'ne : β' α ≠ 0 := by
      intro h0; apply hne; simp only [β, β', htr α, if_neg hlc]; exact h0.symm
    obtain ⟨_, hbal⟩ := hbal' α hβ'ne
    apply cutoff_steps_ge S input
    have hrl : mixedChartRightCharge S α = mixedChartLeftCharge S α := sub_eq_zero.mp hbal
    cases input
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact_mod_cast not_lt.mp hlc
    · simp only [↓reduceIte, hrl]; exact_mod_cast not_lt.mp hlc
  · obtain ⟨h0, hbal⟩ := hbal' α hne
    exact one_le_fastDampingSteps_of_balanced_ne_zero S h input h0 hbal
  · have hA := Φ.amplitude_positive
    have hsmall := (Φ.chart N' M hN' hM).beta_small
    have hle : ENNReal.ofReal ((1 / 8) * (1 / 4)) ≤ ENNReal.ofReal (1 / 32) := by norm_num
    refine le_trans ?_ hle
    refine cutoff_majorant_tsum β' (Φ.chart N' M hN' hM).betaMajorant (by positivity)
      (by norm_num) (Φ.chart N' M hN' hM).beta_summable hsmall.le fun μ => ?_
    have hbm : ‖β' μ‖ ≤ (Φ.chart N' M hN' hM).betaMajorant μ :=
      (Φ.chart N' M hN' hM).beta_bound μ _ hx'
    by_cases hμ : μ = 0
    · have : β' μ = 0 := by rw [hμ]; exact (Φ.chart N' M hN' hM).beta_support 0 _ (Or.inr (Or.inr rfl))
      rw [this, norm_zero, zero_mul]
      have : 0 ≤ (Φ.chart N' M hN' hM).betaMajorant μ := (norm_nonneg _).trans hbm
      positivity
    · have hdeg : 1 ≤ additiveFastDegree μ := by
        by_contra hd
        apply hμ
        funext i
        have h0 : additiveFastDegree μ = 0 := by omega
        exact (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ i)
      have hpow : (Φ.amplitude / 2) ^ additiveFastDegree μ ≤
          (1 / 8) * (4 * Φ.amplitude) ^ additiveFastDegree μ := by
        have h8 : (1 / 8 : ℝ) ^ additiveFastDegree μ ≤ 1 / 8 := by
          calc (1 / 8 : ℝ) ^ additiveFastDegree μ ≤ (1 / 8) ^ 1 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) hdeg
            _ = 1 / 8 := pow_one _
        calc (Φ.amplitude / 2) ^ additiveFastDegree μ =
            (1 / 8 : ℝ) ^ additiveFastDegree μ * (4 * Φ.amplitude) ^ additiveFastDegree μ := by
              rw [← mul_pow]; congr 1; ring
          _ ≤ (1 / 8) * (4 * Φ.amplitude) ^ additiveFastDegree μ := by gcongr
      calc ‖β' μ‖ * (Φ.amplitude / 2) ^ additiveFastDegree μ ≤
          (Φ.chart N' M hN' hM).betaMajorant μ *
            ((1 / 8) * (4 * Φ.amplitude) ^ additiveFastDegree μ) :=
          mul_le_mul hbm hpow (by positivity) ((norm_nonneg _).trans hbm)
        _ = _ := by ring

end Setup

end

section

section Parts

variable {S : MixedSpec} (h : S.damped = true) (Φ : MixedFastChartLibrary S) {M : ℕ} (hM : 1 ≤ M)
  {N N' : ℕ} (hN : 1 ≤ N) (hN' : 1 ≤ N') (hNN' : N ≤ N') {c Dv : ℂ}
  {η : ComplexSpace S.ordinaryDimension} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
  (hx : ((c, (0 : ℂ), η) : MixedChartParameter S) ∈
    mixedFastChartDomain S N' M (4 * Φ.parameterRadius))
  (hmar : mixedChartPoleMargin S M (c, 0, η) δ)
  (hpf : ∀ z : ℂ, ‖z‖ ≤ ‖Dv‖ → mixedChartPoleFree S M c z) (hDv : ‖Dv‖ ≤ 1 / 2)
  {amp : ComplexSpace (S.left.count + S.right.count)} (hamp : ‖amp‖ ≤ Φ.amplitude / 2)

include h hM hN hNN' hδ hδ1 hx hmar hpf hDv hamp in
private theorem cutoff_output {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ M) :
    ‖fastLayerEval S false (fun μ => mixedDetuningSubstitution S ((Φ.chart N M hN hM).fiber r)
          (Φ.chart N M hN hM).beta (c, 0, η) μ) amp Dv -
        fastLayerEval S false (fun μ => mixedDetuningSubstitution S ((Φ.chart N' M hN' hM).fiber r)
          (Φ.chart N' M hN' hM).beta (c, 0, η) μ) amp Dv‖ ≤
      8 * cutoffB Φ M hM c δ * (∑' ν : MixedFastIndex S, (1 / 2 : ℝ) ^ additiveFastDegree ν) *
        ‖Dv‖ ^ (⌊(N : ℝ) / (fastOmega S : ℝ)⌋₊ - 1) ∧
    ‖fastLayerEval S false (fun μ => mixedDetuningSubstitution S ((Φ.chart N M hN hM).fiber r)
          (Φ.chart N M hN hM).beta (c, 0, η) μ) amp Dv‖ ≤
      2 * cutoffB Φ M hM c δ * (∑' ν : MixedFastIndex S, (1 / 2 : ℝ) ^ additiveFastDegree ν) ∧
    ‖fastLayerEval S false (fun μ => mixedDetuningSubstitution S ((Φ.chart N' M hN' hM).fiber r)
          (Φ.chart N' M hN' hM).beta (c, 0, η) μ) amp Dv‖ ≤
      2 * cutoffB Φ M hM c δ * (∑' ν : MixedFastIndex S, (1 / 2 : ℝ) ^ additiveFastDegree ν) := by
  obtain ⟨hφ0, hφ0', hφle, hφd, hφs, hφsum⟩ := cutoff_beta_facts h Φ hM hN hN' hNN' hx false
  have hρ := cutoffRho_pos hM Dv hδ
  have htr := cutoff_slice_trunc Φ hM hδ hδ1 hx hmar hpf hDv ((Φ.chart N M hN hM).fiber r)
    ((Φ.chart N' M hN' hM).fiber r) (fun κ => mixedChartLeftCharge S κ < N)
    (fun x hx' κ => cutoff_trunc_fiber Φ hN hN' hM hNN' hx' hr1 hr κ)
  exact cutoff_comp_layer S h false (fun κ z => (Φ.chart N M hN hM).fiber r κ (c, z, η))
    (fun κ z => (Φ.chart N' M hN' hM).fiber r κ (c, z, η))
    (fun μ => (Φ.chart N M hN hM).beta μ (c, 0, η)) (fun μ => (Φ.chart N' M hN' hM).beta μ (c, 0, η))
    hφ0 hφ0' amp Dv Φ.amplitude_positive (cutoffB_nonneg Φ M hM c hδ) hρ hamp (by linarith)
    (cutoffRho_ge M Dv δ) (cutoff_s0_pos S hN)
    (fun κ j => cutoff_cauchy_chart ((Φ.chart N' M hN' hM).fiber r) κ
      ((Φ.chart N' M hN' hM).fiber_analytic r hr1 hr κ) hρ
      (fun z hz => (cutoff_disk Φ hM hδ hδ1 hx hmar hpf hDv hz).1)
      (fun z hz => cutoff_mero_fiber Φ hM hN' hδ hδ1 hx hmar hpf hDv hr1 hr hz κ) j)
    (fun κ j => by rw [htr κ j]; split_ifs <;> simp only [norm_zero, norm_nonneg, le_refl])
    (fun κ j hne => by
      rw [htr κ j] at hne
      split_ifs at hne with hlc
      · exact absurd rfl hne
      · apply cutoff_steps_ge S false
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact_mod_cast not_lt.mp hlc)
    hφle hφd hφs hφsum

include h hM hN hNN' hx hDv hamp in
private theorem cutoff_betaQuotient :
    ‖fastBetaQuotient S (fun μ => (Φ.chart N M hN hM).beta μ (c, 0, η)) amp Dv -
        fastBetaQuotient S (fun μ => (Φ.chart N' M hN' hM).beta μ (c, 0, η)) amp Dv‖ ≤
      (2 / 32) * ‖Dv‖ ^ (⌊(N : ℝ) / (fastOmega S : ℝ)⌋₊ - 1) ∧
    ‖fastBetaQuotient S (fun μ => (Φ.chart N M hN hM).beta μ (c, 0, η)) amp Dv‖ ≤ 1 / 32 ∧
    ‖fastBetaQuotient S (fun μ => (Φ.chart N' M hN' hM).beta μ (c, 0, η)) amp Dv‖ ≤ 1 / 32 := by
  obtain ⟨_, _, hφle, hφd, _, hφsum⟩ := cutoff_beta_facts h Φ hM hN hN' hNN' hx false
  set β := fun μ => (Φ.chart N M hN hM).beta μ (c, 0, η)
  set β' := fun μ => (Φ.chart N' M hN' hM).beta μ (c, 0, η)
  set s₀ := ⌊(N : ℝ) / (fastOmega S : ℝ)⌋₊
  have hA2 : 0 ≤ Φ.amplitude / 2 := by linarith [Φ.amplitude_positive]
  have hT1 : ‖Dv‖ₑ ≤ 1 := by rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr (by linarith)
  set e : MixedFastIndex S → ℕ := fun μ => fastDampingSteps S false μ - 1
  have hdrop : ∀ (f : MixedFastIndex S → ℂ), (∑' α : Fin (S.left.count + S.right.count) →₀ ℕ,
      ‖f ⇑α‖ₑ * (ENNReal.ofReal (Φ.amplitude / 2) ^ (∑ i, α i) * ‖Dv‖ₑ ^ e ⇑α)) ≤
      ∑' α : Fin (S.left.count + S.right.count) →₀ ℕ,
        ‖f ⇑α‖ₑ * ENNReal.ofReal (Φ.amplitude / 2) ^ (∑ i, α i) := fun f =>
    ENNReal.tsum_le_tsum fun α => mul_le_mul' le_rfl
      (by calc _ ≤ ENNReal.ofReal (Φ.amplitude / 2) ^ (∑ i, α i) * 1 :=
              mul_le_mul' le_rfl (pow_le_one₀ zero_le hT1)
            _ = _ := mul_one _)
  have hβsum : (∑' α : Fin (S.left.count + S.right.count) →₀ ℕ,
      ‖β ⇑α‖ₑ * ENNReal.ofReal (Φ.amplitude / 2) ^ (∑ i, α i)) ≤ ENNReal.ofReal (1 / 32) :=
    (ENNReal.tsum_le_tsum fun α => mul_le_mul' (by
      rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hφle _)) le_rfl).trans hφsum
  have hS := (hdrop β).trans hβsum
  have hS' := (hdrop β').trans hφsum
  have hfin : ∀ {X : ℝ≥0∞} {c : ℝ}, X ≤ ENNReal.ofReal c → X ≠ ∞ := fun h =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  refine ⟨?_, ?_, ?_⟩
  · refine cutoff_enorm_le_ofReal (by positivity) ?_
    unfold fastBetaQuotient
    refine (cutoff_series_sub_enorm_le β β' amp Dv e hA2 hamp (hfin hS) (hfin hS')).trans ?_
    calc (∑' α : Fin (S.left.count + S.right.count) →₀ ℕ, ‖β ⇑α - β' ⇑α‖ₑ *
          (ENNReal.ofReal (Φ.amplitude / 2) ^ (∑ i, α i) * ‖Dv‖ₑ ^ e ⇑α)) ≤
        ‖Dv‖ₑ ^ (s₀ - 1) * ∑' α : Fin (S.left.count + S.right.count) →₀ ℕ,
          ‖β ⇑α - β' ⇑α‖ₑ * ENNReal.ofReal (Φ.amplitude / 2) ^ (∑ i, α i) := by
          refine cutoff_tsum_support_pow _ _ _ hT1 _ fun α hα => ?_
          have hne : β ⇑α ≠ β' ⇑α := by
            intro heq; apply hα; rw [heq, sub_self, enorm_zero]
          exact Nat.sub_le_sub_right (hφd _ hne) 1
      _ ≤ ‖Dv‖ₑ ^ (s₀ - 1) * ∑' α : Fin (S.left.count + S.right.count) →₀ ℕ,
          2 * (‖β' ⇑α‖ₑ * ENNReal.ofReal (Φ.amplitude / 2) ^ (∑ i, α i)) := by
          refine mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun α => ?_)
          rw [← mul_assoc]
          refine mul_le_mul' ?_ le_rfl
          calc ‖β ⇑α - β' ⇑α‖ₑ ≤ ‖β ⇑α‖ₑ + ‖β' ⇑α‖ₑ := enorm_sub_le
            _ ≤ ‖β' ⇑α‖ₑ + ‖β' ⇑α‖ₑ := by
              gcongr; rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hφle _)
            _ = 2 * ‖β' ⇑α‖ₑ := (two_mul _).symm
      _ ≤ ‖Dv‖ₑ ^ (s₀ - 1) * (2 * ENNReal.ofReal (1 / 32)) := by
          rw [ENNReal.tsum_mul_left]; gcongr
      _ = ENNReal.ofReal (2 / 32 * ‖Dv‖ ^ (s₀ - 1)) := by
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_ofNat 2,
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  · refine cutoff_enorm_le_ofReal (by positivity) ?_
    unfold fastBetaQuotient
    exact (cutoff_series_enorm_le β amp Dv e hA2 hamp).trans hS
  · refine cutoff_enorm_le_ofReal (by positivity) ?_
    unfold fastBetaQuotient
    exact (cutoff_series_enorm_le β' amp Dv e hA2 hamp).trans hS'

include hM hN hNN' hx hDv hamp in
private theorem cutoff_graph :
    ‖fastLayerEval S false (fun μ => (Φ.chart N M hN hM).graph μ (c, 0, η)) amp Dv -
        fastLayerEval S false (fun μ => (Φ.chart N' M hN' hM).graph μ (c, 0, η)) amp Dv‖ ≤
      Φ.stateRadius / 16 * ‖Dv‖ ^ (⌊(N : ℝ) / (fastOmega S : ℝ)⌋₊) := by
  set g := fun μ => (Φ.chart N M hN hM).graph μ (c, 0, η)
  set g' := fun μ => (Φ.chart N' M hN' hM).graph μ (c, 0, η)
  set s₀ := ⌊(N : ℝ) / (fastOmega S : ℝ)⌋₊
  have htr := cutoff_trunc_graph Φ hN hN' hM hNN' hx
  have hA := Φ.amplitude_positive
  have hA2 : 0 ≤ Φ.amplitude / 2 := by linarith
  have hT1 : ‖Dv‖ₑ ≤ 1 := by rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr (by linarith)
  have hgle : ∀ μ, ‖g μ‖ ≤ ‖g' μ‖ := fun μ => by
    simp only [g, g', htr μ]; split_ifs <;> simp
  have hgsum : (∑' α : Fin (S.left.count + S.right.count) →₀ ℕ,
      ‖g' ⇑α‖ₑ * ENNReal.ofReal (Φ.amplitude / 2) ^ (∑ i, α i)) ≤
      ENNReal.ofReal (1 * (Φ.stateRadius / 16)) := by
    refine cutoff_majorant_tsum g' (Φ.chart N' M hN' hM).graphMajorant hA2 zero_le_one
      (Φ.chart N' M hN' hM).graph_summable (Φ.chart N' M hN' hM).graph_small.le fun μ => ?_
    have hbm : ‖g' μ‖ ≤ (Φ.chart N' M hN' hM).graphMajorant μ :=
      (Φ.chart N' M hN' hM).graph_bound μ _ hx
    rw [one_mul]
    exact mul_le_mul hbm (pow_le_pow_left₀ hA2 (by linarith) _) (by positivity)
      ((norm_nonneg _).trans hbm)
  have hdrop : ∀ (f : MixedFastIndex S → ℂ), (∑' α : Fin (S.left.count + S.right.count) →₀ ℕ,
      ‖f ⇑α‖ₑ * (ENNReal.ofReal (Φ.amplitude / 2) ^ (∑ i, α i) *
        ‖Dv‖ₑ ^ fastDampingSteps S false ⇑α)) ≤
      ∑' α : Fin (S.left.count + S.right.count) →₀ ℕ,
        ‖f ⇑α‖ₑ * ENNReal.ofReal (Φ.amplitude / 2) ^ (∑ i, α i) := fun f =>
    ENNReal.tsum_le_tsum fun α => mul_le_mul' le_rfl
      (by calc _ ≤ ENNReal.ofReal (Φ.amplitude / 2) ^ (∑ i, α i) * 1 :=
              mul_le_mul' le_rfl (pow_le_one₀ zero_le hT1)
            _ = _ := mul_one _)
  have hS' := (hdrop g').trans hgsum
  have hS := (hdrop g).trans ((ENNReal.tsum_le_tsum fun α => mul_le_mul' (by
      rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hgle _)) le_rfl).trans hgsum)
  have hfin : ∀ {X : ℝ≥0∞} {c : ℝ}, X ≤ ENNReal.ofReal c → X ≠ ∞ := fun h =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  refine cutoff_enorm_le_ofReal (by positivity [Φ.state_positive]) ?_
  unfold fastLayerEval
  refine (cutoff_series_sub_enorm_le g g' amp Dv _ hA2 hamp (hfin hS) (hfin hS')).trans ?_
  calc (∑' α : Fin (S.left.count + S.right.count) →₀ ℕ, ‖g ⇑α - g' ⇑α‖ₑ *
        (ENNReal.ofReal (Φ.amplitude / 2) ^ (∑ i, α i) * ‖Dv‖ₑ ^ fastDampingSteps S false ⇑α)) ≤
      ‖Dv‖ₑ ^ s₀ * ∑' α : Fin (S.left.count + S.right.count) →₀ ℕ,
        ‖g ⇑α - g' ⇑α‖ₑ * ENNReal.ofReal (Φ.amplitude / 2) ^ (∑ i, α i) := by
        refine cutoff_tsum_support_pow _ _ _ hT1 _ fun α hα => ?_
        have hlc : ¬ mixedChartLeftCharge S ⇑α < N := by
          intro hlt; apply hα; simp only [g, g', htr, if_pos hlt, sub_self, enorm_zero]
        apply cutoff_steps_ge S false
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact_mod_cast not_lt.mp hlc
    _ ≤ ‖Dv‖ₑ ^ s₀ * ∑' α : Fin (S.left.count + S.right.count) →₀ ℕ,
        ‖g' ⇑α‖ₑ * ENNReal.ofReal (Φ.amplitude / 2) ^ (∑ i, α i) := by
        refine mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun α => mul_le_mul' ?_ le_rfl)
        simp only [g, g', htr]
        split_ifs <;> simp
    _ ≤ ‖Dv‖ₑ ^ s₀ * ENNReal.ofReal (1 * (Φ.stateRadius / 16)) := by gcongr
    _ = ENNReal.ofReal (Φ.stateRadius / 16 * ‖Dv‖ ^ s₀) := by
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

end Parts

end

section

private theorem cutoff_layer_add {d : ℕ} (C C' U U' : (Fin d → ℕ) → ℂ) (amp : ComplexSpace d) (Dv : ℂ)
    (e : (Fin d → ℕ) → ℕ) {a0 : ℝ} (ha0 : 0 ≤ a0) (hamp : ‖amp‖ ≤ a0)
    {x1 x2 x3 y1 y2 y3 : ℝ} (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) (hy1 : 0 ≤ y1)
    (hy2 : 0 ≤ y2) (hy3 : 0 ≤ y3)
    (hCd : (∑' α : Fin d →₀ ℕ, ‖C ⇑α - C' ⇑α‖ₑ *
      (ENNReal.ofReal a0 ^ (∑ i, α i) * ‖Dv‖ₑ ^ e ⇑α)) ≤ ENNReal.ofReal x1)
    (hC : (∑' α : Fin d →₀ ℕ, ‖C ⇑α‖ₑ *
      (ENNReal.ofReal a0 ^ (∑ i, α i) * ‖Dv‖ₑ ^ e ⇑α)) ≤ ENNReal.ofReal x2)
    (hC' : (∑' α : Fin d →₀ ℕ, ‖C' ⇑α‖ₑ *
      (ENNReal.ofReal a0 ^ (∑ i, α i) * ‖Dv‖ₑ ^ e ⇑α)) ≤ ENNReal.ofReal x3)
    (hUd : (∑' α : Fin d →₀ ℕ, ‖U ⇑α - U' ⇑α‖ₑ *
      (ENNReal.ofReal a0 ^ (∑ i, α i) * ‖Dv‖ₑ ^ e ⇑α)) ≤ ENNReal.ofReal y1)
    (hU : (∑' α : Fin d →₀ ℕ, ‖U ⇑α‖ₑ *
      (ENNReal.ofReal a0 ^ (∑ i, α i) * ‖Dv‖ₑ ^ e ⇑α)) ≤ ENNReal.ofReal y2)
    (hU' : (∑' α : Fin d →₀ ℕ, ‖U' ⇑α‖ₑ *
      (ENNReal.ofReal a0 ^ (∑ i, α i) * ‖Dv‖ₑ ^ e ⇑α)) ≤ ENNReal.ofReal y3) :
    ‖(∑' μ, (C μ + U μ) * fastMonomial amp μ * Dv ^ e μ) -
        ∑' μ, (C' μ + U' μ) * fastMonomial amp μ * Dv ^ e μ‖ ≤ x1 + y1 ∧
    ‖∑' μ, (C μ + U μ) * fastMonomial amp μ * Dv ^ e μ‖ ≤ x2 + y2 ∧
    ‖∑' μ, (C' μ + U' μ) * fastMonomial amp μ * Dv ^ e μ‖ ≤ x3 + y3 := by
  have hsplit : ∀ f g : (Fin d → ℕ) → ℂ,
      (∑' α : Fin d →₀ ℕ, ‖f ⇑α + g ⇑α‖ₑ * (ENNReal.ofReal a0 ^ (∑ i, α i) * ‖Dv‖ₑ ^ e ⇑α)) ≤
        (∑' α : Fin d →₀ ℕ, ‖f ⇑α‖ₑ * (ENNReal.ofReal a0 ^ (∑ i, α i) * ‖Dv‖ₑ ^ e ⇑α)) +
          ∑' α : Fin d →₀ ℕ, ‖g ⇑α‖ₑ * (ENNReal.ofReal a0 ^ (∑ i, α i) * ‖Dv‖ₑ ^ e ⇑α) :=
    fun f g => by
      rw [← ENNReal.tsum_add]
      exact ENNReal.tsum_le_tsum fun α => by
        rw [← add_mul]; exact mul_le_mul' (enorm_add_le _ _) le_rfl
  have hCU := (hsplit C U).trans (add_le_add hC hU)
  have hCU' := (hsplit C' U').trans (add_le_add hC' hU')
  rw [← ENNReal.ofReal_add hx2 hy2] at hCU
  rw [← ENNReal.ofReal_add hx3 hy3] at hCU'
  have hfin : ∀ {X : ℝ≥0∞} {c : ℝ}, X ≤ ENNReal.ofReal c → X ≠ ∞ := fun h =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  refine ⟨cutoff_enorm_le_ofReal (by positivity) ?_,
    cutoff_enorm_le_ofReal (by positivity)
      ((cutoff_series_enorm_le (fun μ => C μ + U μ) amp Dv e ha0 hamp).trans hCU),
    cutoff_enorm_le_ofReal (by positivity)
      ((cutoff_series_enorm_le (fun μ => C' μ + U' μ) amp Dv e ha0 hamp).trans hCU')⟩
  refine (cutoff_series_sub_enorm_le (fun μ => C μ + U μ) (fun μ => C' μ + U' μ) amp Dv e ha0 hamp
    (hfin hCU) (hfin hCU')).trans ?_
  rw [ENNReal.ofReal_add hx1 hy1]
  refine le_trans ?_ ((hsplit (fun μ => C μ - C' μ) (fun μ => U μ - U' μ)).trans
    (add_le_add hCd hUd))
  refine ENNReal.tsum_le_tsum fun α =>
    mul_le_mul' (le_of_eq (congrArg (fun x : ℂ => ‖x‖ₑ) ?_)) le_rfl
  show C ⇑α + U ⇑α - (C' ⇑α + U' ⇑α) = (C ⇑α - C' ⇑α) + (U ⇑α - U' ⇑α)
  ring

section Input

variable {S : MixedSpec} (h : S.damped = true) (Φ : MixedFastChartLibrary S) {M : ℕ} (hM : 1 ≤ M)
  {N N' : ℕ} (hN : 1 ≤ N) (hN' : 1 ≤ N') (hNN' : N ≤ N') {c Dv : ℂ}
  {η : ComplexSpace S.ordinaryDimension} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
  (hx : ((c, (0 : ℂ), η) : MixedChartParameter S) ∈
    mixedFastChartDomain S N' M (4 * Φ.parameterRadius))
  (hmar : mixedChartPoleMargin S M (c, 0, η) δ)
  (hpf : ∀ z : ℂ, ‖z‖ ≤ ‖Dv‖ → mixedChartPoleFree S M c z) (hDv : ‖Dv‖ ≤ 1 / 2)
  {amp : ComplexSpace (S.left.count + S.right.count)} (hamp : ‖amp‖ ≤ Φ.amplitude / 2)

include h hM hN hNN' hδ hδ1 hx hmar hpf hDv hamp in
/-- The substituted input constants of the two charts. -/
private theorem cutoff_input_const_sum :
    (∑' α : Fin (S.left.count + S.right.count) →₀ ℕ,
        ‖mixedDetuningSubstitution S (Φ.chart N M hN hM).inputConstant (Φ.chart N M hN hM).beta
            (c, 0, η) ⇑α -
          mixedDetuningSubstitution S (Φ.chart N' M hN' hM).inputConstant
            (Φ.chart N' M hN' hM).beta (c, 0, η) ⇑α‖ₑ *
          (ENNReal.ofReal (Φ.amplitude / 2) ^ (∑ i, α i) * ‖Dv‖ₑ ^ fastDampingSteps S true ⇑α)) ≤
      ENNReal.ofReal (8 * cutoffB Φ M hM c δ *
        (∑' ν : MixedFastIndex S, (1 / 2 : ℝ) ^ additiveFastDegree ν) *
        ‖Dv‖ ^ (⌊(N : ℝ) / (fastOmega S : ℝ)⌋₊ - 1)) ∧
    (∑' α : Fin (S.left.count + S.right.count) →₀ ℕ,
        ‖mixedDetuningSubstitution S (Φ.chart N M hN hM).inputConstant (Φ.chart N M hN hM).beta
            (c, 0, η) ⇑α‖ₑ *
          (ENNReal.ofReal (Φ.amplitude / 2) ^ (∑ i, α i) * ‖Dv‖ₑ ^ fastDampingSteps S true ⇑α)) ≤
      ENNReal.ofReal (2 * (cutoffB Φ M hM c δ *
        (∑' ν : MixedFastIndex S, (1 / 2 : ℝ) ^ additiveFastDegree ν))) ∧
    (∑' α : Fin (S.left.count + S.right.count) →₀ ℕ,
        ‖mixedDetuningSubstitution S (Φ.chart N' M hN' hM).inputConstant (Φ.chart N' M hN' hM).beta
            (c, 0, η) ⇑α‖ₑ *
          (ENNReal.ofReal (Φ.amplitude / 2) ^ (∑ i, α i) * ‖Dv‖ₑ ^ fastDampingSteps S true ⇑α)) ≤
      ENNReal.ofReal (2 * (cutoffB Φ M hM c δ *
        (∑' ν : MixedFastIndex S, (1 / 2 : ℝ) ^ additiveFastDegree ν))) := by
  obtain ⟨hφ0, hφ0', hφle, hφd, hφs, hφsum⟩ := cutoff_beta_facts h Φ hM hN hN' hNN' hx true
  have hρ := cutoffRho_pos hM Dv hδ
  have htr := cutoff_slice_trunc Φ hM hδ hδ1 hx hmar hpf hDv (Φ.chart N M hN hM).inputConstant
    (Φ.chart N' M hN' hM).inputConstant (fun κ => mixedChartRightCharge S κ < N)
    (fun x hx' κ => cutoff_trunc_constant Φ hN hN' hM hNN' hx' κ)
  exact cutoff_comp_layer_sum S h true
    (fun κ z => (Φ.chart N M hN hM).inputConstant κ (c, z, η))
    (fun κ z => (Φ.chart N' M hN' hM).inputConstant κ (c, z, η))
    (fun μ => (Φ.chart N M hN hM).beta μ (c, 0, η)) (fun μ => (Φ.chart N' M hN' hM).beta μ (c, 0, η))
    hφ0 hφ0' amp Dv Φ.amplitude_positive (cutoffB_nonneg Φ M hM c hδ) hρ hamp (by linarith)
    (cutoffRho_ge M Dv δ) (cutoff_s0_pos S hN)
    (fun κ j => cutoff_cauchy_chart (Φ.chart N' M hN' hM).inputConstant κ
      ((Φ.chart N' M hN' hM).constant_analytic κ) hρ
      (fun z hz => (cutoff_disk Φ hM hδ hδ1 hx hmar hpf hDv hz).1)
      (fun z hz => cutoff_mero_constant Φ hM hN' hδ hδ1 hx hmar hpf hDv hz κ) j)
    (fun κ j => by rw [htr κ j]; split_ifs <;> simp only [norm_zero, norm_nonneg, le_refl])
    (fun κ j hne => by
      rw [htr κ j] at hne
      split_ifs at hne with hlc
      · exact absurd rfl hne
      · apply cutoff_steps_ge S true
        simp only [↓reduceIte]
        exact_mod_cast not_lt.mp hlc)
    hφle hφd hφs hφsum

include h hM hN hNN' hx hDv hamp in
/-- The integrated input units of the two charts. -/
private theorem cutoff_unit_sum {v : ℂ} (hv : ‖v‖ < Φ.stateRadius) :
    (∑' α : Fin (S.left.count + S.right.count) →₀ ℕ,
        ‖cutoffUnitPart (Φ.chart N M hN hM).inputLog (c, 0, η) v ⇑α -
          cutoffUnitPart (Φ.chart N' M hN' hM).inputLog (c, 0, η) v ⇑α‖ₑ *
          (ENNReal.ofReal (Φ.amplitude / 2) ^ (∑ i, α i) * ‖Dv‖ₑ ^ fastDampingSteps S true ⇑α)) ≤
      ENNReal.ofReal (4 * Φ.stateRadius * ‖Dv‖ ^ ⌊(N : ℝ) / (fastOmega S : ℝ)⌋₊) ∧
    (∑' α : Fin (S.left.count + S.right.count) →₀ ℕ,
        ‖cutoffUnitPart (Φ.chart N M hN hM).inputLog (c, 0, η) v ⇑α‖ₑ *
          (ENNReal.ofReal (Φ.amplitude / 2) ^ (∑ i, α i) * ‖Dv‖ₑ ^ fastDampingSteps S true ⇑α)) ≤
      ENNReal.ofReal (2 * Φ.stateRadius) ∧
    (∑' α : Fin (S.left.count + S.right.count) →₀ ℕ,
        ‖cutoffUnitPart (Φ.chart N' M hN' hM).inputLog (c, 0, η) v ⇑α‖ₑ *
          (ENNReal.ofReal (Φ.amplitude / 2) ^ (∑ i, α i) * ‖Dv‖ₑ ^ fastDampingSteps S true ⇑α)) ≤
      ENNReal.ofReal (2 * Φ.stateRadius) := by
  set H := (Φ.chart N M hN hM).inputLog with hH_def
  set H' := (Φ.chart N' M hN' hM).inputLog with hH'_def
  set s₀ := ⌊(N : ℝ) / (fastOmega S : ℝ)⌋₊
  have hA := Φ.amplitude_positive
  have hR := Φ.state_positive
  have hA2 : 0 ≤ Φ.amplitude / 2 := by linarith
  have hT1 : ‖Dv‖ₑ ≤ 1 := by rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr (by linarith)
  have hmaj : ∀ μ, 0 ≤ (Φ.chart N' M hN' hM).inputMajorant μ := fun μ =>
    ((Φ.chart N' M hN' hM).majorants_nonnegative μ).2
  have hH' : ∀ w : ℂ, ‖w‖ < Φ.stateRadius → ∀ α : Fin (S.left.count + S.right.count) →₀ ℕ,
      ‖H' (fun i => α i) ((c, 0, η), w)‖ₑ ≤
        ‖(((Φ.chart N' M hN' hM).inputMajorant ⇑α : ℝ) : ℂ)‖ₑ := by
    intro w hw α
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (hmaj _)]
    exact (Φ.chart N' M hN' hM).input_bound _ _ w hx (by linarith)
  have hHH : ∀ w : ℂ, ‖w‖ < Φ.stateRadius → ∀ α : Fin (S.left.count + S.right.count) →₀ ℕ,
      ‖H (fun i => α i) ((c, 0, η), w)‖ₑ ≤
        ‖(((Φ.chart N' M hN' hM).inputMajorant ⇑α : ℝ) : ℂ)‖ₑ := by
    intro w hw α
    refine le_trans ?_ (hH' w hw α)
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    show ‖(Φ.chart N M hN hM).inputLog (fun i => α i) ((c, 0, η), w)‖ ≤
      ‖(Φ.chart N' M hN' hM).inputLog (fun i => α i) ((c, 0, η), w)‖
    rw [cutoff_trunc_input Φ hN hN' hM hNN' hx (by linarith : ‖w‖ < 4 * Φ.stateRadius)]
    split_ifs <;> simp only [norm_zero, norm_nonneg, le_refl]
  have h0 : ∀ w : ℂ, ‖w‖ < Φ.stateRadius → H 0 ((c, 0, η), w) = 0 := fun w _ =>
    (Φ.chart N M hN hM).input_zero _ w
  have h0' : ∀ w : ℂ, ‖w‖ < Φ.stateRadius → H' 0 ((c, 0, η), w) = 0 := fun w _ =>
    (Φ.chart N' M hN' hM).input_zero _ w
  have hwin : (∑' α : Fin (S.left.count + S.right.count) →₀ ℕ,
      ‖(((Φ.chart N' M hN' hM).inputMajorant ⇑α : ℝ) : ℂ)‖ₑ *
        ENNReal.ofReal (Φ.amplitude / 2) ^ (∑ i, α i)) ≤ ENNReal.ofReal (1 / 16) := by
    have key := cutoff_majorant_tsum
      (fun μ => (((Φ.chart N' M hN' hM).inputMajorant μ : ℝ) : ℂ))
      (Φ.chart N' M hN' hM).inputMajorant hA2 zero_le_one (Φ.chart N' M hN' hM).input_summable
      (Φ.chart N' M hN' hM).input_small.le (fun μ => by
        show ‖(((Φ.chart N' M hN' hM).inputMajorant μ : ℝ) : ℂ)‖ * _ ≤ _
        rw [Complex.norm_real, Real.norm_of_nonneg (hmaj _), one_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA2 (by linarith) _) (hmaj _))
    exact key.trans_eq (by rw [one_mul])
  have hvs : ∀ s ∈ Set.uIcc (0 : ℝ) 1, ‖v * (s : ℂ)‖ < 4 * Φ.stateRadius := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    calc ‖v‖ * s ≤ ‖v‖ * 1 := mul_le_mul_of_nonneg_left hs.2 (norm_nonneg _)
      _ < 4 * Φ.stateRadius := by linarith
  have htrU : ∀ μ : MixedFastIndex S, mixedChartRightCharge S μ < N →
      cutoffUnitPart H (c, 0, η) v μ = cutoffUnitPart H' (c, 0, η) v μ := by
    intro μ hμ
    unfold cutoffUnitPart
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    show mixedCoefficientAnalytic Complex.exp (fun ν => H ν ((c, 0, η), v * (s : ℂ))) μ =
      mixedCoefficientAnalytic Complex.exp (fun ν => H' ν ((c, 0, η), v * (s : ℂ))) μ
    refine mixedCoefficientAnalytic_congr_le Complex.exp fun ν hν => ?_
    show (Φ.chart N M hN hM).inputLog ν ((c, 0, η), v * (s : ℂ)) =
      (Φ.chart N' M hN' hM).inputLog ν ((c, 0, η), v * (s : ℂ))
    rw [cutoff_trunc_input Φ hN hN' hM hNN' hx (hvs s hs),
      if_pos (lt_of_le_of_lt (cutoff_charge_mono S h hν).2 hμ)]
  have hU := cutoff_unitPart_tsum_le H (c, 0, η) v hv hA2
    (fun α => ‖(((Φ.chart N' M hN' hM).inputMajorant ⇑α : ℝ) : ℂ)‖ₑ) h0 hHH hwin
  have hU' := cutoff_unitPart_tsum_le H' (c, 0, η) v hv hA2
    (fun α => ‖(((Φ.chart N' M hN' hM).inputMajorant ⇑α : ℝ) : ℂ)‖ₑ) h0' hH' hwin
  have hdrop : ∀ (f : MixedFastIndex S → ℂ), (∑' α : Fin (S.left.count + S.right.count) →₀ ℕ,
      ‖f ⇑α‖ₑ * (ENNReal.ofReal (Φ.amplitude / 2) ^ (∑ i, α i) *
        ‖Dv‖ₑ ^ fastDampingSteps S true ⇑α)) ≤
      ∑' α : Fin (S.left.count + S.right.count) →₀ ℕ,
        ‖f ⇑α‖ₑ * ENNReal.ofReal (Φ.amplitude / 2) ^ (∑ i, α i) := fun f =>
    ENNReal.tsum_le_tsum fun α => mul_le_mul' le_rfl
      (by calc _ ≤ ENNReal.ofReal (Φ.amplitude / 2) ^ (∑ i, α i) * 1 :=
              mul_le_mul' le_rfl (pow_le_one₀ zero_le hT1)
            _ = _ := mul_one _)
  refine ⟨?_, (hdrop _).trans hU, (hdrop _).trans hU'⟩
  calc (∑' α : Fin (S.left.count + S.right.count) →₀ ℕ,
        ‖cutoffUnitPart H (c, 0, η) v ⇑α - cutoffUnitPart H' (c, 0, η) v ⇑α‖ₑ *
          (ENNReal.ofReal (Φ.amplitude / 2) ^ (∑ i, α i) * ‖Dv‖ₑ ^ fastDampingSteps S true ⇑α)) ≤
      ‖Dv‖ₑ ^ s₀ * ∑' α : Fin (S.left.count + S.right.count) →₀ ℕ,
        ‖cutoffUnitPart H (c, 0, η) v ⇑α - cutoffUnitPart H' (c, 0, η) v ⇑α‖ₑ *
          ENNReal.ofReal (Φ.amplitude / 2) ^ (∑ i, α i) := by
        refine cutoff_tsum_support_pow _ _ _ hT1 _ fun α hα => ?_
        have hrc : ¬ mixedChartRightCharge S ⇑α < N := fun hlt =>
          hα (by rw [htrU _ hlt, sub_self, enorm_zero])
        apply cutoff_steps_ge S true
        simp only [↓reduceIte]
        exact_mod_cast not_lt.mp hrc
    _ ≤ ‖Dv‖ₑ ^ s₀ * ((∑' α : Fin (S.left.count + S.right.count) →₀ ℕ,
          ‖cutoffUnitPart H (c, 0, η) v ⇑α‖ₑ * ENNReal.ofReal (Φ.amplitude / 2) ^ (∑ i, α i)) +
        ∑' α : Fin (S.left.count + S.right.count) →₀ ℕ,
          ‖cutoffUnitPart H' (c, 0, η) v ⇑α‖ₑ * ENNReal.ofReal (Φ.amplitude / 2) ^ (∑ i, α i)) := by
        rw [← ENNReal.tsum_add]
        refine mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun α => ?_)
        rw [← add_mul]
        exact mul_le_mul' enorm_sub_le le_rfl
    _ ≤ ‖Dv‖ₑ ^ s₀ * (ENNReal.ofReal (2 * Φ.stateRadius) + ENNReal.ofReal (2 * Φ.stateRadius)) := by
        gcongr
    _ = ENNReal.ofReal (4 * Φ.stateRadius * ‖Dv‖ ^ s₀) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ofReal_norm,
          ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

include h hM hN hNN' hδ hδ1 hx hmar hpf hDv hamp in
/-- The input layers of the two charts. -/
private theorem cutoff_input {v : ℂ} (hv : ‖v‖ < Φ.stateRadius) :
    ‖fastLayerEval S true (fun μ => mixedInputDetuningSubstitution S (Φ.chart N M hN hM).inputLog
          (Φ.chart N M hN hM).inputConstant (Φ.chart N M hN hM).beta (c, 0, η) v μ) amp Dv -
        fastLayerEval S true (fun μ => mixedInputDetuningSubstitution S
          (Φ.chart N' M hN' hM).inputLog (Φ.chart N' M hN' hM).inputConstant
          (Φ.chart N' M hN' hM).beta (c, 0, η) v μ) amp Dv‖ ≤
      (8 * cutoffB Φ M hM c δ * (∑' ν : MixedFastIndex S, (1 / 2 : ℝ) ^ additiveFastDegree ν) +
        4 * Φ.stateRadius) * ‖Dv‖ ^ (⌊(N : ℝ) / (fastOmega S : ℝ)⌋₊ - 1) ∧
    ‖fastLayerEval S true (fun μ => mixedInputDetuningSubstitution S (Φ.chart N M hN hM).inputLog
          (Φ.chart N M hN hM).inputConstant (Φ.chart N M hN hM).beta (c, 0, η) v μ) amp Dv‖ ≤
      2 * (cutoffB Φ M hM c δ * (∑' ν : MixedFastIndex S, (1 / 2 : ℝ) ^ additiveFastDegree ν)) +
        2 * Φ.stateRadius ∧
    ‖fastLayerEval S true (fun μ => mixedInputDetuningSubstitution S
          (Φ.chart N' M hN' hM).inputLog (Φ.chart N' M hN' hM).inputConstant
          (Φ.chart N' M hN' hM).beta (c, 0, η) v μ) amp Dv‖ ≤
      2 * (cutoffB Φ M hM c δ * (∑' ν : MixedFastIndex S, (1 / 2 : ℝ) ^ additiveFastDegree ν)) +
        2 * Φ.stateRadius := by
  have hρ := cutoffRho_pos hM Dv hδ
  have hA := Φ.amplitude_positive
  have hR := Φ.state_positive
  have hA2 : 0 ≤ Φ.amplitude / 2 := by linarith
  have hvs : ∀ s ∈ Set.uIcc (0 : ℝ) 1, ‖v * (s : ℂ)‖ < 4 * Φ.stateRadius := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    calc ‖v‖ * s ≤ ‖v‖ * 1 := mul_le_mul_of_nonneg_left hs.2 (norm_nonneg _)
      _ < 4 * Φ.stateRadius := by linarith
  have hsp := fun μ => cutoff_input_split (Φ.chart N M hN hM).inputLog
    (Φ.chart N M hN hM).inputConstant (Φ.chart N M hN hM).beta c η v hρ
    ((Φ.chart N M hN hM).beta_support 0 _ (Or.inr (Or.inr rfl)))
    (fun z hz s hs ν => ((Φ.chart N M hN hM).scalar_independent ν c z 0 η _
      (cutoff_domain_mono hNN' (cutoff_disk Φ hM hδ hδ1 hx hmar hpf hDv
        (le_of_lt (mem_ball_zero_iff.mp hz))).1) (cutoff_domain_mono hNN' hx) (hvs s hs)).2.1) μ
  have hsp' := fun μ => cutoff_input_split (Φ.chart N' M hN' hM).inputLog
    (Φ.chart N' M hN' hM).inputConstant (Φ.chart N' M hN' hM).beta c η v hρ
    ((Φ.chart N' M hN' hM).beta_support 0 _ (Or.inr (Or.inr rfl)))
    (fun z hz s hs ν => ((Φ.chart N' M hN' hM).scalar_independent ν c z 0 η _
      (cutoff_disk Φ hM hδ hδ1 hx hmar hpf hDv (le_of_lt (mem_ball_zero_iff.mp hz))).1 hx
      (hvs s hs)).2.1) μ
  obtain ⟨hCd, hC, hC'⟩ := cutoff_input_const_sum h Φ hM hN hN' hNN' hδ hδ1 hx hmar hpf hDv hamp
  obtain ⟨hUd, hU, hU'⟩ := cutoff_unit_sum h Φ hM hN hN' hNN' hx hDv hamp hv
  rw [show (fun μ => mixedInputDetuningSubstitution S (Φ.chart N M hN hM).inputLog
      (Φ.chart N M hN hM).inputConstant (Φ.chart N M hN hM).beta (c, 0, η) v μ) = _ from funext hsp,
    show (fun μ => mixedInputDetuningSubstitution S (Φ.chart N' M hN' hM).inputLog
      (Φ.chart N' M hN' hM).inputConstant (Φ.chart N' M hN' hM).beta (c, 0, η) v μ) = _ from
      funext hsp']
  have hG : 0 ≤ ∑' ν : MixedFastIndex S, (1 / 2 : ℝ) ^ additiveFastDegree ν :=
    tsum_nonneg fun _ => by positivity
  have hB : 0 ≤ cutoffB Φ M hM c δ := cutoffB_nonneg Φ M hM c hδ
  unfold fastLayerEval
  obtain ⟨h1, h2, h3⟩ := cutoff_layer_add
    (fun μ => mixedDetuningSubstitution S (Φ.chart N M hN hM).inputConstant
      (Φ.chart N M hN hM).beta (c, 0, η) μ)
    (fun μ => mixedDetuningSubstitution S (Φ.chart N' M hN' hM).inputConstant
      (Φ.chart N' M hN' hM).beta (c, 0, η) μ)
    (cutoffUnitPart (Φ.chart N M hN hM).inputLog (c, 0, η) v)
    (cutoffUnitPart (Φ.chart N' M hN' hM).inputLog (c, 0, η) v)
    amp Dv (fastDampingSteps S true) hA2 hamp (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) hCd hC hC' hUd hU hU'
  refine ⟨h1.trans ?_, h2, h3⟩
  have hp : ‖Dv‖ ^ ⌊(N : ℝ) / (fastOmega S : ℝ)⌋₊ ≤ ‖Dv‖ ^ (⌊(N : ℝ) / (fastOmega S : ℝ)⌋₊ - 1) :=
    pow_le_pow_of_le_one (norm_nonneg _) (by linarith) (Nat.sub_le _ 1)
  nlinarith [mul_le_mul_of_nonneg_left hp (by linarith : (0 : ℝ) ≤ 4 * Φ.stateRadius)]

end Input

end

section

/-- Powers of two close bounded numbers. -/
private theorem cutoff_pow_sub_norm_le {I I' : ℂ} {C t : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t) (hI : ‖I‖ ≤ C)
    (hI' : ‖I'‖ ≤ C) (hId : ‖I - I'‖ ≤ C * t) : ∀ r : ℕ, ‖I ^ r - I' ^ r‖ ≤ r * C ^ r * t
  | 0 => by simp
  | r + 1 => by
    have ih := cutoff_pow_sub_norm_le hC ht hI hI' hId r
    have heq : I ^ (r + 1) - I' ^ (r + 1) = I * (I ^ r - I' ^ r) + (I - I') * I' ^ r := by ring
    rw [heq]
    calc ‖I * (I ^ r - I' ^ r) + (I - I') * I' ^ r‖ ≤
        ‖I * (I ^ r - I' ^ r)‖ + ‖(I - I') * I' ^ r‖ := norm_add_le _ _
      _ = ‖I‖ * ‖I ^ r - I' ^ r‖ + ‖I - I'‖ * ‖I'‖ ^ r := by rw [norm_mul, norm_mul, norm_pow]
      _ ≤ C * (r * C ^ r * t) + (C * t) * C ^ r :=
          add_le_add (mul_le_mul hI ih (norm_nonneg _) hC)
            (mul_le_mul hId (pow_le_pow_left₀ (norm_nonneg _) hI' r) (by positivity)
              (mul_nonneg hC ht))
      _ = ((r + 1 : ℕ) : ℝ) * C ^ (r + 1) * t := by push_cast; ring

/-- Telescoping the product `q · E · O · I^r`. -/
private theorem cutoff_assembly {q E E' O O' I I' : ℂ} (r : ℕ) {t C e d : ℝ} (hq : ‖q‖ ≤ 1)
    (hC : 0 ≤ C) (ht : 0 ≤ t) (he : 0 ≤ e) (hE' : ‖E'‖ ≤ e) (hEd : ‖E - E'‖ ≤ d * t)
    (hO : ‖O‖ ≤ C) (hO' : ‖O'‖ ≤ C) (hOd : ‖O - O'‖ ≤ C * t)
    (hI : ‖I‖ ≤ C) (hI' : ‖I'‖ ≤ C) (hId : ‖I - I'‖ ≤ C * t) :
    ‖q * E * O * I ^ r - q * E' * O' * I' ^ r‖ ≤ (d + e + r * e) * C ^ (r + 1) * t := by
  have hP := cutoff_pow_sub_norm_le hC ht hI hI' hId r
  have heq : q * E * O * I ^ r - q * E' * O' * I' ^ r =
      q * ((E - E') * O * I ^ r + E' * (O - O') * I ^ r + E' * O' * (I ^ r - I' ^ r)) := by ring
  have hIr : ‖I ^ r‖ ≤ C ^ r := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hI r
  have hdt : 0 ≤ d * t := (norm_nonneg _).trans hEd
  have h1 : ‖(E - E') * O * I ^ r‖ ≤ d * t * C * C ^ r := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul hEd hO (norm_nonneg _) hdt) hIr (norm_nonneg _)
      (mul_nonneg hdt hC)
  have h2 : ‖E' * (O - O') * I ^ r‖ ≤ e * (C * t) * C ^ r := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul hE' hOd (norm_nonneg _) he) hIr (norm_nonneg _)
      (mul_nonneg he (mul_nonneg hC ht))
  have h3 : ‖E' * O' * (I ^ r - I' ^ r)‖ ≤ e * C * (r * C ^ r * t) := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul hE' hO' (norm_nonneg _) he) hP (norm_nonneg _) (mul_nonneg he hC)
  have hsum : ‖(E - E') * O * I ^ r + E' * (O - O') * I ^ r + E' * O' * (I ^ r - I' ^ r)‖ ≤
      (d + e + r * e) * C ^ (r + 1) * t := by
    calc _ ≤ ‖(E - E') * O * I ^ r‖ + ‖E' * (O - O') * I ^ r‖ + ‖E' * O' * (I ^ r - I' ^ r)‖ :=
          norm_add₃_le
      _ ≤ d * t * C * C ^ r + e * (C * t) * C ^ r + e * C * (r * C ^ r * t) :=
          add_le_add (add_le_add h1 h2) h3
      _ = _ := by ring
  rw [heq, norm_mul]
  calc ‖q‖ * _ ≤ 1 * ((d + e + r * e) * C ^ (r + 1) * t) :=
        mul_le_mul hq hsum (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

private theorem cutoffB_le {S : MixedSpec} (Φ : MixedFastChartLibrary S) (M : ℕ) (hM : 1 ≤ M) (c : ℂ)
    {δ : ℝ} (hδ : 0 < δ) :
    cutoffB Φ M hM c δ ≤ cutoffMeroK Φ M hM * 2 ^ cutoffMeroP Φ M hM *
      (1 + ‖c‖ + δ⁻¹) ^ cutoffMeroP Φ M hM := by
  unfold cutoffB
  rw [mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _)
    (cutoffMeroK_pos Φ M hM).le
  rw [inv_div, div_eq_mul_inv]
  have := inv_pos.mpr hδ
  linarith [norm_nonneg c]

private theorem cutoff_main {S : MixedSpec} (h : S.damped = true) (Φ : MixedFastChartLibrary S)
    (M r : ℕ) (hM : 1 ≤ M) (hr : r ≤ M) (L₀ : ℝ) :
    ∃ (K : ℝ) (P : ℕ), 0 ≤ K ∧
      ∀ (N N' : ℕ) (hN : 1 ≤ N) (hN' : 1 ≤ N'), N ≤ N' →
        ∀ (c Dv LDv q : ℂ) (pt : MixedCoefficientPoint S) (δ : ℝ), 0 < δ → δ ≤ 1 →
          ((c, (0 : ℂ), pt.2.2.2) : MixedChartParameter S) ∈
              mixedFastChartDomain S N' M (4 * Φ.parameterRadius) →
            mixedChartPoleMargin S M (c, 0, pt.2.2.2) δ →
            (∀ z : ℂ, ‖z‖ ≤ ‖Dv‖ → mixedChartPoleFree S M c z) →
            ‖fastAmplitudes pt‖ ≤ Φ.amplitude / 2 →
            ‖pt.2.2.1‖ < Φ.stateRadius →
            ‖Dv‖ ≤ 1 / 2 → ‖LDv‖ ≤ L₀ → ‖q‖ ≤ 1 →
              ‖fastChargeTerm S (Φ.chart N M hN hM).graph (Φ.chart N M hN hM).beta
                    ((Φ.chart N M hN hM).fiber r) (Φ.chart N M hN hM).inputLog
                    (Φ.chart N M hN hM).inputConstant r c Dv LDv q pt -
                  fastChargeTerm S (Φ.chart N' M hN' hM).graph (Φ.chart N' M hN' hM).beta
                    ((Φ.chart N' M hN' hM).fiber r) (Φ.chart N' M hN' hM).inputLog
                    (Φ.chart N' M hN' hM).inputConstant r c Dv LDv q pt‖ ≤
                K * (1 + ‖c‖ + δ⁻¹) ^ P * ‖Dv‖ ^ (⌊(N : ℝ) / (fastOmega S : ℝ)⌋₊ - 1) := by
  have hR := Φ.state_positive
  have hG : 0 ≤ ∑' ν : MixedFastIndex S, (1 / 2 : ℝ) ^ additiveFastDegree ν :=
    tsum_nonneg fun _ => by positivity
  have hK₁ := cutoffMeroK_pos Φ M hM
  obtain ⟨L, hL0, hLL⟩ : ∃ L : ℝ, 0 ≤ L ∧ L₀ ≤ L := ⟨max L₀ 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨e, he0, he⟩ : ∃ e : ℝ, 0 ≤ e ∧ Real.exp (r * L) ≤ e :=
    ⟨_, (Real.exp_pos _).le, le_rfl⟩
  obtain ⟨C₀, hC₀0, hC₀⟩ : ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      8 * (cutoffMeroK Φ M hM * 2 ^ cutoffMeroP Φ M hM) *
        (∑' ν : MixedFastIndex S, (1 / 2 : ℝ) ^ additiveFastDegree ν) + 4 * Φ.stateRadius ≤ C₀ :=
    ⟨_, by positivity, le_rfl⟩
  refine ⟨(2 * e * r * L + e + r * e) * C₀ ^ (r + 1) + Φ.stateRadius / 16,
    cutoffMeroP Φ M hM * (r + 1), by positivity, ?_⟩
  intro N N' hN hN' hNN' c Dv LDv q pt δ hδ hδ1 hx hmar hpf hamp hv hDv hL hq
  have hT0 : 0 ≤ ‖Dv‖ ^ (⌊(N : ℝ) / (fastOmega S : ℝ)⌋₊ - 1) := by positivity
  have hX1 : 1 ≤ 1 + ‖c‖ + δ⁻¹ := by have := inv_pos.mpr hδ; linarith [norm_nonneg c]
  have hXP : ∀ k : ℕ, 1 ≤ (1 + ‖c‖ + δ⁻¹) ^ k := fun k => one_le_pow₀ hX1
  have hK0 : 0 ≤ (2 * e * r * L + e + r * e) * C₀ ^ (r + 1) := by positivity
  have hp : ‖Dv‖ ^ ⌊(N : ℝ) / (fastOmega S : ℝ)⌋₊ ≤
      ‖Dv‖ ^ (⌊(N : ℝ) / (fastOmega S : ℝ)⌋₊ - 1) :=
    pow_le_pow_of_le_one (norm_nonneg _) (by linarith only [hDv]) (Nat.sub_le _ 1)
  rcases Nat.eq_zero_or_pos r with hr0 | hr1
  · simp only [fastChargeTerm]
    rw [if_pos hr0, if_pos hr0]
    refine (cutoff_graph Φ hM hN hN' hNN' hx hDv hamp).trans ?_
    have h1 := hXP (cutoffMeroP Φ M hM * (r + 1))
    calc Φ.stateRadius / 16 * ‖Dv‖ ^ ⌊(N : ℝ) / (fastOmega S : ℝ)⌋₊ ≤
        Φ.stateRadius / 16 * ‖Dv‖ ^ (⌊(N : ℝ) / (fastOmega S : ℝ)⌋₊ - 1) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hT0
          nlinarith only [mul_nonneg hK0 (zero_le_one.trans h1), mul_nonneg hR.le (sub_nonneg.mpr h1)]
  · have hr0 : r ≠ 0 := by omega
    simp only [fastChargeTerm]
    rw [if_neg hr0, if_neg hr0]
    obtain ⟨hOd, hO, hO'⟩ :=
      cutoff_output h Φ hM hN hN' hNN' hδ hδ1 hx hmar hpf hDv hamp (by omega) hr
    obtain ⟨hId, hI, hI'⟩ := cutoff_input h Φ hM hN hN' hNN' hδ hδ1 hx hmar hpf hDv hamp hv
    obtain ⟨hβd, hβ, hβ'⟩ := cutoff_betaQuotient h Φ hM hN hN' hNN' hx hDv hamp
    have hB0 : 0 ≤ cutoffB Φ M hM c δ := cutoffB_nonneg Φ M hM c hδ
    have hBle := cutoffB_le Φ M hM c hδ
    have hXp := hXP (cutoffMeroP Φ M hM)
    have hXq := hXP (cutoffMeroP Φ M hM * (r + 1))
    set T := ‖Dv‖ ^ (⌊(N : ℝ) / (fastOmega S : ℝ)⌋₊ - 1) with hT_def
    set X := 1 + ‖c‖ + δ⁻¹ with hX_def
    set G := ∑' ν : MixedFastIndex S, (1 / 2 : ℝ) ^ additiveFastDegree ν with hG_def
    set B := cutoffB Φ M hM c δ with hB_def
    set p := cutoffMeroP Φ M hM with hp_def
    set Bh := cutoffMeroK Φ M hM * 2 ^ p with hBh_def
    have hkey : 8 * B * G + 4 * Φ.stateRadius ≤ C₀ * X ^ p := by
      have k1 : 8 * B * G ≤ 8 * Bh * G * X ^ p := by
        have := mul_le_mul_of_nonneg_right hBle hG
        linarith only [this]
      have k2 : 4 * Φ.stateRadius ≤ 4 * Φ.stateRadius * X ^ p :=
        le_mul_of_one_le_right (by linarith only [hR]) hXp
      have k3 : (8 * Bh * G + 4 * Φ.stateRadius) * X ^ p ≤ C₀ * X ^ p :=
        mul_le_mul_of_nonneg_right hC₀ (zero_le_one.trans hXp)
      calc 8 * B * G + 4 * Φ.stateRadius ≤ 8 * Bh * G * X ^ p + 4 * Φ.stateRadius * X ^ p :=
            add_le_add k1 k2
        _ = (8 * Bh * G + 4 * Φ.stateRadius) * X ^ p := by ring
        _ ≤ C₀ * X ^ p := k3
    have hBG : 0 ≤ B * G := mul_nonneg hB0 hG
    have hC0 : 0 ≤ C₀ * X ^ p := mul_nonneg hC₀0 (zero_le_one.trans hXp)
    set C := C₀ * X ^ p with hC_def
    have hOC : ∀ y : ℂ, ‖y‖ ≤ 2 * B * G → ‖y‖ ≤ C := fun y hy => by
      linarith only [hy, hkey, hBG, hR]
    have hIC : ∀ y : ℂ, ‖y‖ ≤ 2 * (B * G) + 2 * Φ.stateRadius → ‖y‖ ≤ C := fun y hy => by
      linarith only [hy, hkey, hBG, hR]
    set bq := fastBetaQuotient S (fun μ => (Φ.chart N M hN hM).beta μ (c, 0, pt.2.2.2))
      (fastAmplitudes pt) Dv with hbq
    set bq' := fastBetaQuotient S (fun μ => (Φ.chart N' M hN' hM).beta μ (c, 0, pt.2.2.2))
      (fastAmplitudes pt) Dv with hbq'
    have hLD : ‖LDv‖ ≤ L := hL.trans hLL
    have hexp : ∀ y : ℂ, ‖y‖ ≤ 1 / 32 → ‖(r : ℂ) * y * LDv‖ ≤ r * L := fun y hy => by
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      have h1 : ‖y‖ * ‖LDv‖ ≤ 1 * L :=
        mul_le_mul (hy.trans (by norm_num)) hLD (norm_nonneg _) zero_le_one
      calc (r : ℝ) * ‖y‖ * ‖LDv‖ = r * (‖y‖ * ‖LDv‖) := by ring
        _ ≤ r * (1 * L) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg r)
        _ = r * L := by ring
    have hab : ‖(r : ℂ) * bq * LDv - (r : ℂ) * bq' * LDv‖ ≤ r * L * T := by
      rw [show (r : ℂ) * bq * LDv - (r : ℂ) * bq' * LDv = (r : ℂ) * (bq - bq') * LDv by ring,
        norm_mul, norm_mul, Complex.norm_natCast]
      have h1 : ‖bq - bq'‖ * ‖LDv‖ ≤ T * L :=
        mul_le_mul (hβd.trans (by linarith only [hT0])) hLD (norm_nonneg _) hT0
      calc (r : ℝ) * ‖bq - bq'‖ * ‖LDv‖ = r * (‖bq - bq'‖ * ‖LDv‖) := by ring
        _ ≤ r * (T * L) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg r)
        _ = r * L * T := by ring
    have hE' : ‖Complex.exp ((r : ℂ) * bq' * LDv)‖ ≤ e :=
      ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (hexp bq' hβ'))).trans he
    have hEd : ‖Complex.exp ((r : ℂ) * bq * LDv) - Complex.exp ((r : ℂ) * bq' * LDv)‖ ≤
        (2 * e * r * L) * T := by
      refine (fastCutoffTail_norm_exp_sub_le (hexp bq hβ) (hexp bq' hβ')).trans ?_
      calc 2 * Real.exp (r * L) * ‖(r : ℂ) * bq * LDv - (r : ℂ) * bq' * LDv‖ ≤
          2 * e * (r * L * T) :=
            mul_le_mul (by linarith only [he]) hab (norm_nonneg _) (by linarith only [he0])
        _ = (2 * e * r * L) * T := by ring
    refine (cutoff_assembly r hq hC0 hT0 he0 hE' hEd (hOC _ hO) (hOC _ hO') (hOd.trans ?_)
      (hIC _ hI) (hIC _ hI') (hId.trans ?_)).trans ?_
    · exact mul_le_mul_of_nonneg_right (by linarith only [hkey, hR]) hT0
    · exact mul_le_mul_of_nonneg_right hkey hT0
    · rw [hC_def, mul_pow, ← pow_mul]
      have h1 : 0 ≤ X ^ (p * (r + 1)) := zero_le_one.trans hXq
      calc (2 * e * r * L + e + r * e) * (C₀ ^ (r + 1) * X ^ (p * (r + 1))) * T =
          ((2 * e * r * L + e + r * e) * C₀ ^ (r + 1)) * X ^ (p * (r + 1)) * T := by ring
        _ ≤ ((2 * e * r * L + e + r * e) * C₀ ^ (r + 1) + Φ.stateRadius / 16) *
            X ^ (p * (r + 1)) * T := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ h1) hT0
          linarith only [hR]

end


/-- Neighbouring cutoff charts at a point of the larger chart domain with pole margin `δ` and a pole-free detuning disk
of the radius of the damping argument: their charge-`r` terms differ by `K (1 + ‖c‖ + δ⁻¹)^P ‖D‖^{⌊N/ω⌋ - 1}`, uniformly
in the two cutoffs. At actual endpoints `D = e^{-ω L}`, so the difference is `e^{-a N Re L}` up to the pole loss.
Source: `08-mixed.tex:707–727,1007–1010,1032–1044`. -/
theorem fastChargeTerm_cutoff_tail (h : S.damped = true) (Φ : MixedFastChartLibrary S) (M r : ℕ) (hM : 1 ≤ M)
    (hr : r ≤ M) (L₀ : ℝ) :
    ∃ (K : ℝ) (P : ℕ), 0 ≤ K ∧
      ∀ (N N' : ℕ) (hN : 1 ≤ N) (hN' : 1 ≤ N'), N ≤ N' →
        ∀ (c Dv LDv q : ℂ) (pt : MixedCoefficientPoint S) (δ : ℝ), 0 < δ → δ ≤ 1 →
          ((c, (0 : ℂ), pt.2.2.2) : MixedChartParameter S) ∈
              mixedFastChartDomain S N' M (4 * Φ.parameterRadius) →
            mixedChartPoleMargin S M (c, 0, pt.2.2.2) δ →
            (∀ z : ℂ, ‖z‖ ≤ ‖Dv‖ → mixedChartPoleFree S M c z) →
            ‖fastAmplitudes pt‖ ≤ Φ.amplitude / 2 →
            ‖pt.2.2.1‖ < Φ.stateRadius →
            ‖Dv‖ ≤ 1 / 2 → ‖LDv‖ ≤ L₀ → ‖q‖ ≤ 1 →
              ‖fastChargeTerm S (Φ.chart N M hN hM).graph (Φ.chart N M hN hM).beta
                    ((Φ.chart N M hN hM).fiber r) (Φ.chart N M hN hM).inputLog
                    (Φ.chart N M hN hM).inputConstant r c Dv LDv q pt -
                  fastChargeTerm S (Φ.chart N' M hN' hM).graph (Φ.chart N' M hN' hM).beta
                    ((Φ.chart N' M hN' hM).fiber r) (Φ.chart N' M hN' hM).inputLog
                    (Φ.chart N' M hN' hM).inputConstant r c Dv LDv q pt‖ ≤
                K * (1 + ‖c‖ + δ⁻¹) ^ P * ‖Dv‖ ^ (⌊(N : ℝ) / (fastOmega S : ℝ)⌋₊ - 1) := by
  exact cutoff_main h Φ M r hM hr L₀

end Hilbert16.MixedLayers
