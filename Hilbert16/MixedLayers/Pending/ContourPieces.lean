import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedConvolution.NormalizedCircleIntegral
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.ExponentialConvolution
import Hilbert16.Blueprint.Elimination.MixedTrees.HomogeneousCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.Pending.ConvolutionContour
/-!
# Pieces of the sorted-cost contour estimate
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Turning the circle parameter by half a period sends `s` to `-s` and multiplies the
product of `r + 1` linear factors by `(-1)^{r+1}`. Together with the prefactor `s`, the
normalized integral of `e^{sL} ∏ (s + a_j)⁻¹` is `(-1)^r` times the integral of
`e^{-zL} / ∏ (z - a_j)`. -/
private theorem normalizedCircleIntegral_cost_flip {r : ℕ} (a : Fin (r + 1) → ℂ) (L : ℂ)
    (R : ℝ) :
    normalizedCircleIntegral R (fun s => Complex.exp (s * L) * ∏ j, (s + a j)⁻¹) =
      (-1) ^ r *
        normalizedCircleIntegral R (fun z => Complex.exp (-z * L) / ∏ j, (z - a j)) := by
  let φ : ℝ → ℂ := fun t =>
    (R : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))
  have hφ_add (t : ℝ) : φ (t + 1) = φ t := by
    unfold φ
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((t + 1 : ℝ) : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) + 2 * (Real.pi : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I]
    ring
  have hφ_half (t : ℝ) : φ (t + 1 / 2) = -φ t := by
    unfold φ
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((t + 1 / 2 : ℝ) : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) + (Real.pi : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  let F : ℝ → ℂ := fun t =>
    φ t * (Complex.exp (φ t * L) * ∏ j, (φ t + a j)⁻¹)
  let H : ℝ → ℂ := fun t =>
    φ t * (Complex.exp (-φ t * L) / ∏ j, (φ t - a j))
  have hFdef : (∫ t in (0 : ℝ)..1, F t) =
      normalizedCircleIntegral R (fun s => Complex.exp (s * L) * ∏ j, (s + a j)⁻¹) := by
    unfold normalizedCircleIntegral
    apply intervalIntegral.integral_congr
    intro t _
    rfl
  have hHdef : (∫ t in (0 : ℝ)..1, H t) =
      normalizedCircleIntegral R (fun z => Complex.exp (-z * L) / ∏ j, (z - a j)) := by
    unfold normalizedCircleIntegral
    apply intervalIntegral.integral_congr
    intro t _
    rfl
  have hper : Function.Periodic F 1 := by
    intro t
    simp only [F, hφ_add t]
  have hshift : (∫ t in (0 : ℝ)..1, F (t + 1 / 2)) = ∫ t in (0 : ℝ)..1, F t := by
    have h1 : (∫ t in (0 : ℝ)..1, F (t + 1 / 2)) =
        ∫ t in (0 + 1 / 2)..(1 + 1 / 2), F t :=
      intervalIntegral.integral_comp_add_right F (1 / 2)
    have h2 : (∫ t in (1 / 2 : ℝ)..(1 / 2 + 1), F t) =
        ∫ t in (0 : ℝ)..(0 + 1), F t :=
      hper.intervalIntegral_add_eq (1 / 2) 0
    have ha : (0 : ℝ) + 1 / 2 = 1 / 2 := by ring
    have hb : (1 : ℝ) + 1 / 2 = 1 / 2 + 1 := by ring
    have hc : (0 : ℝ) + 1 = 1 := by ring
    rw [h1, ha, hb, h2, hc]
  have hpow : (-1 : ℂ) ^ (r + 2) = (-1) ^ r := by
    calc
      (-1 : ℂ) ^ (r + 2) = (-1) ^ r * (-1) ^ 2 := by rw [pow_add]
      _ = (-1) ^ r * ((-1) * -1) := by rw [pow_two]
      _ = (-1) ^ r := by ring
  have hpoint (t : ℝ) : F (t + 1 / 2) = (-1) ^ r * H t := by
    set z : ℂ := φ t
    have hz : φ (t + 1 / 2) = -z := by simpa [z] using hφ_half t
    have hprod : ∏ j, (-z + a j)⁻¹ = (-1) ^ (r + 1) * ∏ j, (z - a j)⁻¹ := by
      have hfac : ∀ j, (-z + a j)⁻¹ = (-1 : ℂ) * (z - a j)⁻¹ := by
        intro j
        rw [show -z + a j = -(z - a j) by ring, inv_neg, neg_eq_neg_one_mul]
      rw [Finset.prod_congr rfl (fun j _ => hfac j), Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hsign : (-z) * (-1 : ℂ) ^ (r + 1) = (-1) ^ r * z := by
      have hc : (-1 : ℂ) * (-1) ^ (r + 1) = (-1) ^ (r + 2) := by
        calc
          (-1 : ℂ) * (-1) ^ (r + 1) = (-1) ^ 1 * (-1) ^ (r + 1) := by rw [pow_one]
          _ = (-1) ^ (1 + (r + 1)) := by rw [← pow_add]
          _ = (-1) ^ (r + 2) := by congr 1; omega
      calc
        (-z) * (-1) ^ (r + 1) = ((-1) * z) * (-1) ^ (r + 1) := by ring
        _ = ((-1) * (-1) ^ (r + 1)) * z := by ring
        _ = (-1) ^ (r + 2) * z := by rw [hc]
        _ = (-1) ^ r * z := by rw [hpow]
    have hH : H t = z * (Complex.exp ((-z) * L) * ∏ j, (z - a j)⁻¹) := by
      simp only [H, z, div_eq_mul_inv]
      rw [← Finset.prod_inv_distrib]
    change φ (t + 1 / 2) * (Complex.exp (φ (t + 1 / 2) * L) * ∏ j, (φ (t + 1 / 2) + a j)⁻¹) =
      (-1) ^ r * H t
    rw [hz, hprod, hH]
    calc
      (-z) * (Complex.exp ((-z) * L) * (((-1) ^ (r + 1)) * ∏ j, (z - a j)⁻¹))
          = ((-z) * (-1) ^ (r + 1)) * (Complex.exp ((-z) * L) * ∏ j, (z - a j)⁻¹) := by ring
      _ = ((-1) ^ r * z) * (Complex.exp ((-z) * L) * ∏ j, (z - a j)⁻¹) := by rw [hsign]
      _ = (-1) ^ r * (z * (Complex.exp ((-z) * L) * ∏ j, (z - a j)⁻¹)) := by ring
  rw [← hFdef, ← hHdef]
  calc
    ∫ t in (0 : ℝ)..1, F t = ∫ t in (0 : ℝ)..1, F (t + 1 / 2) := hshift.symm
    _ = ∫ t in (0 : ℝ)..1, (-1) ^ r * H t := by
      apply intervalIntegral.integral_congr
      intro t _
      exact hpoint t
    _ = (-1) ^ r * ∫ t in (0 : ℝ)..1, H t :=
      intervalIntegral.integral_const_mul ((-1) ^ r) H

/- Proof sketch. Induction on `r`. For `r = 0`: `exponentialConvolution [a] L = e^{-aL}` and the Cauchy integral formula on
the circle (`normalizedCircleIntegral R f = ∫_0^1 z f(z) dt` is `(2πi)⁻¹ ∮ f`, `circleIntegral`,
`Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable`). Step: `exponentialConvolution
(a :: b :: t) L = L ∫_0^1 e^{-a L s} conv (b :: t) (L (1 - s)) ds`; insert the circle formula for the inner convolution (radius
`R` encloses all points), exchange the integrals (continuity on the compact product), and integrate in `s`:
`L ∫_0^1 e^{-aLs} e^{-z L (1-s)} ds = (e^{-aL} - e^{-zL}) / (z - a)`; the term `e^{-aL}/(z - a) · 1/∏(z - b_j)` integrates to
`0` around a circle enclosing all poles as a rational function of degree `≤ -2` in `z` (or by partial fractions), leaving
`(-1)^{r} (2πi)⁻¹ ∮ e^{-zL} / ∏_j (z - a_j)`. Alternatively: both sides are entire in the cost vector (`Q.entire`-type
statement for the left, the circle integral for the right while `‖a j‖ < R`) and agree for distinct costs by partial fractions
(`MixedClusterCalculus.separated`). -/
/-- The ordered convolution is a circle integral of the exponential over the product of the pole factors. -/
theorem exponentialConvolution_eq_circle {r : ℕ} (a : Fin (r + 1) → ℂ) (L : ℂ) {R : ℝ} (hR : ∀ j, ‖a j‖ < R) :
    exponentialConvolution (List.ofFn a) L =
      (-1) ^ r * normalizedCircleIntegral R (fun z => Complex.exp (-z * L) / ∏ j, (z - a j)) := by
  rw [exponentialConvolution_eq_circleIntegral r a L R hR]
  exact normalizedCircleIntegral_cost_flip a L R

/-- Left rate sum of one event, written as intercept plus `c₀` times slope. -/
private theorem gapLeftCost_rate {S : MixedSpec} (c₀ : ℝ) (μ : MixedFastIndex S) :
    ((mixedLeftCost S false μ : ℚ) : ℝ) + c₀ * ((mixedLeftCost S true μ : ℚ) : ℝ) =
      ∑ j : Fin S.left.count, S.left.rate c₀ j * (μ (Fin.castAdd S.right.count j) : ℝ) := by
  unfold mixedLeftCost MixedRateList.rate
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [if_true, if_false, Bool.false_eq_true]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Right rate sum of one event, written as intercept plus `c₀` times slope. -/
private theorem gapRightCost_rate {S : MixedSpec} (c₀ : ℝ) (μ : MixedFastIndex S) :
    ((mixedRightCost S false μ : ℚ) : ℝ) + c₀ * ((mixedRightCost S true μ : ℚ) : ℝ) =
      ∑ j : Fin S.right.count, S.right.rate c₀ j * (μ (Fin.natAdd S.left.count j) : ℝ) := by
  unfold mixedRightCost MixedRateList.rate
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [if_true, if_false, Bool.false_eq_true]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A gap cost is the sum of the left rate at events not before the gap, the right rate
before it, and `c₀` times the homogeneous count when the model is damped. -/
private theorem gapMainCost_decomp {S : MixedSpec} {c₀ : ℝ} (T : OrderedMixedTree S)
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
      ((if g.val ≤ p.val then mixedLeftCost S false (T.index p) else mixedRightCost S false (T.index p) : ℚ) : ℝ) +
        c₀ * ((if g.val ≤ p.val then mixedLeftCost S true (T.index p) else mixedRightCost S true (T.index p) : ℚ) : ℝ) =
      if g.val ≤ p.val then
        ∑ j : Fin S.left.count, S.left.rate c₀ j * (T.index p (Fin.castAdd S.right.count j) : ℝ)
      else
        ∑ j : Fin S.right.count, S.right.rate c₀ j * (T.index p (Fin.natAdd S.left.count j) : ℝ) := by
    intro p
    split_ifs
    · exact gapLeftCost_rate c₀ (T.index p)
    · exact gapRightCost_rate c₀ (T.index p)
  push_cast
  rw [mul_add, Finset.mul_sum, ← add_assoc, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun p _ => hpt p]
  congr 1
  split_ifs <;> simp

/-- The homogeneous count of a gap is a sum of zeros and ones. -/
private theorem gapHom_nonneg {S : MixedSpec} (T : OrderedMixedTree S)
    (h : Fin (T.eventCount + 1)) : 0 ≤ T.homogeneousCost h := by
  unfold OrderedMixedTree.homogeneousCost
  refine add_nonneg (by split_ifs <;> norm_num) (Finset.sum_nonneg fun parent _ => ?_)
  apply List.sum_nonneg
  intro x hx
  obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
  rcases c with _ | i <;> dsimp only <;> split_ifs <;> norm_num

/-- Events strictly between two gaps contribute the fast lower rate, and there are `g' - g` of them. -/
private theorem gapSum_pair {n : ℕ} (g g' : ℕ) (hgg : g ≤ g') (hg' : g' ≤ n)
    (ℓ ρ : Fin n → ℝ) (a : ℝ) (hℓ : ∀ p, 0 ≤ ℓ p) (hρ : ∀ p, 0 ≤ ρ p)
    (hfp : ∀ p, a ≤ ℓ p + ρ p) :
    a * ((g' : ℝ) - (g : ℝ)) ≤
      ∑ p : Fin n, ((if g ≤ p.val then ℓ p else ρ p) + (if g' ≤ p.val then ℓ p else ρ p)) := by
  have hterm : ∀ p : Fin n, (if g ≤ p.val ∧ p.val < g' then a else 0) ≤
      (if g ≤ p.val then ℓ p else ρ p) + (if g' ≤ p.val then ℓ p else ρ p) := by
    intro p
    have := hℓ p
    have := hρ p
    have := hfp p
    split_ifs <;> linarith
  have hr : ∑ p : Fin n, (if g ≤ p.val ∧ p.val < g' then a else 0) =
      ∑ m ∈ Finset.range n, (if g ≤ m ∧ m < g' then a else 0) :=
    Fin.sum_univ_eq_sum_range (fun m => if g ≤ m ∧ m < g' then a else 0) n
  have hcount : a * ((g' : ℝ) - (g : ℝ)) = ∑ p : Fin n, (if g ≤ p.val ∧ p.val < g' then a else 0) := by
    rw [hr, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hfilt : (Finset.range n).filter (fun m => g ≤ m ∧ m < g') = Finset.Ico g g' := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨_, h⟩
        exact h
      · rintro ⟨h1, h2⟩
        exact ⟨by omega, h1, h2⟩
    rw [hfilt, Nat.card_Ico, Nat.cast_sub hgg]
    ring
  rw [hcount]
  exact Finset.sum_le_sum fun p _ => hterm p

/- Proof sketch (`lem:mixed-tree`, first paragraph). `mixedMainCost T.cost c₀ g = ∑_p [g ≤ p] ℓ_p + ∑_p [p < g] ρ_p
(+ homogeneous count · c₀ ≥ 0 when damped)`, `ℓ_p := ∑_{j left} rate_j(c₀) μ_{p,j} ≥ 0`, `ρ_p := ∑_{j right} rate_j(c₀) μ_{p,j}
≥ 0` (`OrderedMixedTree.cost`, `mixedLeftCost`, `mixedRightCost`, `MixedRateList.rate`, all rates positive by `hrates`). For
`g < g'` every event `p` with `g ≤ p < g'` contributes `ℓ_p` to cost `g` and `ρ_p` to cost `g'`, and `ℓ_p + ρ_p ≥ a` (its fast
factor: `T.fast_event p`, `hfast`). -/
/-- Pairwise lower bound of the main costs of a tree by the gap distance. -/
theorem mixedMainCost_pair_lower {S : MixedSpec} {c₀ : ℝ}
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j)
    (hfast : (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧ ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j)
    (hc₀ : 0 ≤ c₀) (T : OrderedMixedTree S) (g g' : Fin (T.eventCount + 1)) :
    S.fastLower * |(g : ℝ) - (g' : ℝ)| ≤ mixedMainCost T.cost c₀ g + mixedMainCost T.cost c₀ g' := by
  classical
  have hD : ∀ h : Fin (T.eventCount + 1),
      0 ≤ (if S.damped then c₀ * (T.homogeneousCost h : ℝ) else 0) := by
    intro h
    split_ifs
    · exact mul_nonneg hc₀ (Rat.cast_nonneg.2 (gapHom_nonneg T h))
    · exact le_rfl
  have hℓ : ∀ p : Fin T.eventCount, 0 ≤ ∑ j : Fin S.left.count,
      S.left.rate c₀ j * (T.index p (Fin.castAdd S.right.count j) : ℝ) := fun p =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hrates.1 j).le (Nat.cast_nonneg _)
  have hρ : ∀ p : Fin T.eventCount, 0 ≤ ∑ j : Fin S.right.count,
      S.right.rate c₀ j * (T.index p (Fin.natAdd S.left.count j) : ℝ) := fun p =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hrates.2 j).le (Nat.cast_nonneg _)
  have hfp : ∀ p : Fin T.eventCount, S.fastLower ≤
      (∑ j : Fin S.left.count, S.left.rate c₀ j * (T.index p (Fin.castAdd S.right.count j) : ℝ)) +
      (∑ j : Fin S.right.count, S.right.rate c₀ j * (T.index p (Fin.natAdd S.left.count j) : ℝ)) := by
    intro p
    rcases T.fast_event p with ⟨j, hj, hpos⟩ | ⟨j, hj, hpos⟩
    · have hsingle : S.left.rate c₀ j * (T.index p (Fin.castAdd S.right.count j) : ℝ) ≤
          ∑ i : Fin S.left.count, S.left.rate c₀ i * (T.index p (Fin.castAdd S.right.count i) : ℝ) :=
        Finset.single_le_sum (f := fun i : Fin S.left.count =>
            S.left.rate c₀ i * (T.index p (Fin.castAdd S.right.count i) : ℝ))
          (fun i _ => mul_nonneg (hrates.1 i).le (Nat.cast_nonneg _)) (Finset.mem_univ j)
      have h1 : (1 : ℝ) ≤ (T.index p (Fin.castAdd S.right.count j) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hpos
      have h2 : S.fastLower ≤ S.left.rate c₀ j * (T.index p (Fin.castAdd S.right.count j) : ℝ) := by
        calc S.fastLower ≤ S.left.rate c₀ j := hfast.1 j hj
          _ = S.left.rate c₀ j * 1 := (mul_one _).symm
          _ ≤ S.left.rate c₀ j * (T.index p (Fin.castAdd S.right.count j) : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (hrates.1 j).le
      have := hρ p
      linarith
    · have hsingle : S.right.rate c₀ j * (T.index p (Fin.natAdd S.left.count j) : ℝ) ≤
          ∑ i : Fin S.right.count, S.right.rate c₀ i * (T.index p (Fin.natAdd S.left.count i) : ℝ) :=
        Finset.single_le_sum (f := fun i : Fin S.right.count =>
            S.right.rate c₀ i * (T.index p (Fin.natAdd S.left.count i) : ℝ))
          (fun i _ => mul_nonneg (hrates.2 i).le (Nat.cast_nonneg _)) (Finset.mem_univ j)
      have h1 : (1 : ℝ) ≤ (T.index p (Fin.natAdd S.left.count j) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hpos
      have h2 : S.fastLower ≤ S.right.rate c₀ j * (T.index p (Fin.natAdd S.left.count j) : ℝ) := by
        calc S.fastLower ≤ S.right.rate c₀ j := hfast.2 j hj
          _ = S.right.rate c₀ j * 1 := (mul_one _).symm
          _ ≤ S.right.rate c₀ j * (T.index p (Fin.natAdd S.left.count j) : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (hrates.2 j).le
      have := hℓ p
      linarith
  have key : ∀ h h' : Fin (T.eventCount + 1), h ≤ h' →
      S.fastLower * ((h' : ℝ) - (h : ℝ)) ≤ mixedMainCost T.cost c₀ h + mixedMainCost T.cost c₀ h' := by
    intro h h' hhh
    rw [gapMainCost_decomp, gapMainCost_decomp]
    have hs := gapSum_pair h.val h'.val (Fin.le_iff_val_le_val.1 hhh)
      (Nat.lt_succ_iff.mp h'.isLt)
      (fun p => ∑ j : Fin S.left.count, S.left.rate c₀ j * (T.index p (Fin.castAdd S.right.count j) : ℝ))
      (fun p => ∑ j : Fin S.right.count, S.right.rate c₀ j * (T.index p (Fin.natAdd S.left.count j) : ℝ))
      S.fastLower hℓ hρ hfp
    rw [Finset.sum_add_distrib] at hs
    linarith [hD h, hD h']
  rcases le_total g g' with hgg | hgg
  · have hR : (g : ℝ) ≤ g' := by exact_mod_cast (Fin.le_iff_val_le_val.1 hgg)
    have habs : |(g : ℝ) - (g' : ℝ)| = (g' : ℝ) - (g : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [habs]
    exact key g g' hgg
  · have hR : (g' : ℝ) ≤ g := by exact_mod_cast (Fin.le_iff_val_le_val.1 hgg)
    have habs : |(g : ℝ) - (g' : ℝ)| = (g : ℝ) - (g' : ℝ) := abs_of_nonneg (by linarith)
    rw [habs]
    have := key g' g hgg
    linarith

/-- Slope part of one left layer sum. -/
private theorem gapLeftSlope_cast {S : MixedSpec} (μ : MixedFastIndex S) :
    ((mixedLeftCost S true μ : ℚ) : ℝ) =
      ∑ j : Fin S.left.count, (S.left.slope j : ℝ) *
        (μ (Fin.castAdd S.right.count j) : ℝ) := by
  unfold mixedLeftCost
  simp only [if_true]
  push_cast
  rfl

/-- Slope part of one right layer sum. -/
private theorem gapRightSlope_cast {S : MixedSpec} (μ : MixedFastIndex S) :
    ((mixedRightCost S true μ : ℚ) : ℝ) =
      ∑ j : Fin S.right.count, (S.right.slope j : ℝ) *
        (μ (Fin.natAdd S.left.count j) : ℝ) := by
  unfold mixedRightCost
  simp only [if_true]
  push_cast
  rfl

/-- The second cost coordinate is the slope-weighted layer count, plus the homogeneous
count when the model is damped. -/
private theorem gapSlope_eq {S : MixedSpec} (T : OrderedMixedTree S)
    (g : Fin (T.eventCount + 1)) :
    ((T.cost g).2 : ℝ) =
      (∑ p : Fin T.eventCount,
        if g.val ≤ p.val then
          ∑ j : Fin S.left.count, (S.left.slope j : ℝ) *
            (T.index p (Fin.castAdd S.right.count j) : ℝ)
        else
          ∑ j : Fin S.right.count, (S.right.slope j : ℝ) *
            (T.index p (Fin.natAdd S.left.count j) : ℝ)) +
      (if S.damped then (T.homogeneousCost g : ℝ) else 0) := by
  classical
  unfold OrderedMixedTree.cost
  have hcite : ∀ (P : Prop) [Decidable P] (x y : ℚ),
      ((if P then x else y : ℚ) : ℝ) = if P then (x : ℝ) else (y : ℝ) := by
    intro P _ x y
    split_ifs <;> rfl
  simp only [Rat.cast_add, Rat.cast_sum, hcite]
  congr 1
  · apply Finset.sum_congr rfl
    intro p _
    split_ifs
    · exact gapLeftSlope_cast (T.index p)
    · exact gapRightSlope_cast (T.index p)
  · cases S.damped <;> simp [Rat.cast_zero]

/-- A nonnegative combination is at most `K₀` times the same combination with positive weights,
when each `|slope| / rate` is at most `K₀`. -/
private theorem gapWeighted_abs_le {ι : Type*} [Fintype ι] {K₀ : ℝ}
    (slope rate count : ι → ℝ)
    (hr : ∀ i, 0 < rate i) (hc : ∀ i, 0 ≤ count i)
    (hK : ∀ i, |slope i| / rate i ≤ K₀) :
    |∑ i : ι, slope i * count i| ≤ K₀ * ∑ i : ι, rate i * count i := by
  calc
    |∑ i : ι, slope i * count i| ≤ ∑ i : ι, |slope i * count i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, |slope i| * count i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [abs_mul, abs_of_nonneg (hc i)]
    _ ≤ ∑ i : ι, K₀ * (rate i * count i) := by
      apply Finset.sum_le_sum
      intro i _
      have hmul : (|slope i| / rate i) * (rate i * count i) = |slope i| * count i := by
        rw [← mul_assoc, div_mul_cancel₀ _ (hr i).ne']
      rw [← hmul]
      exact mul_le_mul_of_nonneg_right (hK i) (mul_nonneg (hr i).le (hc i))
    _ = K₀ * ∑ i : ι, rate i * count i := by rw [← Finset.mul_sum]

/- Proof sketch. Each main cost is a nonnegative combination `∑_h n_h q_h` of the generator weights (rates `q_h > 0` at
`c₀`, and `c₀` for the homogeneous generator), and the `B` part is `∑_h n_h β_h` with `β_h` the slope coefficient (`1` for the
homogeneous generator), so `|B| ≤ K₀ ν` with `K₀ := max_h |β_h| / q_h` (finitely many generators). -/
/-- The detuning coefficient of every gap cost is bounded by a fixed multiple of its main cost. -/
theorem exists_mixedSlopeCost_bound {S : MixedSpec} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (T : OrderedMixedTree S) (g : Fin (T.eventCount + 1)),
      |((T.cost g).2 : ℝ)| ≤ K₀ * mixedMainCost T.cost c₀ g := by
  classical
  let K₀ : ℝ :=
    (∑ j : Fin S.left.count, |(S.left.slope j : ℝ)| / S.left.rate c₀ j) +
    (∑ j : Fin S.right.count, |(S.right.slope j : ℝ)| / S.right.rate c₀ j) +
    (1 / c₀)
  have hsumL : 0 ≤ ∑ j : Fin S.left.count, |(S.left.slope j : ℝ)| / S.left.rate c₀ j :=
    Finset.sum_nonneg fun j _ => div_nonneg (abs_nonneg _) (hrates.1 j).le
  have hsumR : 0 ≤ ∑ j : Fin S.right.count, |(S.right.slope j : ℝ)| / S.right.rate c₀ j :=
    Finset.sum_nonneg fun j _ => div_nonneg (abs_nonneg _) (hrates.2 j).le
  have hinv : 0 ≤ 1 / c₀ := div_nonneg zero_le_one hc₀.le
  have hK₀ : 0 ≤ K₀ := by
    dsimp [K₀]
    linarith
  have hKL : ∀ j : Fin S.left.count, |(S.left.slope j : ℝ)| / S.left.rate c₀ j ≤ K₀ := by
    intro j
    have hsingle := Finset.single_le_sum
      (fun i (_ : i ∈ Finset.univ) => div_nonneg (abs_nonneg ((S.left.slope i : ℝ))) (hrates.1 i).le)
      (Finset.mem_univ j)
    dsimp [K₀]
    linarith
  have hKR : ∀ j : Fin S.right.count, |(S.right.slope j : ℝ)| / S.right.rate c₀ j ≤ K₀ := by
    intro j
    have hsingle := Finset.single_le_sum
      (fun i (_ : i ∈ Finset.univ) => div_nonneg (abs_nonneg ((S.right.slope i : ℝ))) (hrates.2 i).le)
      (Finset.mem_univ j)
    dsimp [K₀]
    linarith
  refine ⟨K₀, hK₀, ?_⟩
  intro T g
  set slopePiece : Fin T.eventCount → ℝ := fun p =>
    if g.val ≤ p.val then
      ∑ j : Fin S.left.count, (S.left.slope j : ℝ) *
        (T.index p (Fin.castAdd S.right.count j) : ℝ)
    else
      ∑ j : Fin S.right.count, (S.right.slope j : ℝ) *
        (T.index p (Fin.natAdd S.left.count j) : ℝ)
  set ratePiece : Fin T.eventCount → ℝ := fun p =>
    if g.val ≤ p.val then
      ∑ j : Fin S.left.count, S.left.rate c₀ j *
        (T.index p (Fin.castAdd S.right.count j) : ℝ)
    else
      ∑ j : Fin S.right.count, S.right.rate c₀ j *
        (T.index p (Fin.natAdd S.left.count j) : ℝ)
  set H : ℝ := if S.damped then (T.homogeneousCost g : ℝ) else 0
  set Hν : ℝ := if S.damped then c₀ * (T.homogeneousCost g : ℝ) else 0
  have hB : ((T.cost g).2 : ℝ) = (∑ p, slopePiece p) + H := by
    simpa [slopePiece, H] using gapSlope_eq T g
  have hνeq : mixedMainCost T.cost c₀ g = (∑ p, ratePiece p) + Hν := by
    simpa [ratePiece, Hν] using gapMainCost_decomp T g
  have hEv : ∀ p, |slopePiece p| ≤ K₀ * ratePiece p := by
    intro p
    dsimp [slopePiece, ratePiece]
    split_ifs
    · exact gapWeighted_abs_le
        (fun j : Fin S.left.count => (S.left.slope j : ℝ))
        (fun j => S.left.rate c₀ j)
        (fun j => (T.index p (Fin.castAdd S.right.count j) : ℝ))
        hrates.1 (fun _ => Nat.cast_nonneg _) hKL
    · exact gapWeighted_abs_le
        (fun j : Fin S.right.count => (S.right.slope j : ℝ))
        (fun j => S.right.rate c₀ j)
        (fun j => (T.index p (Fin.natAdd S.left.count j) : ℝ))
        hrates.2 (fun _ => Nat.cast_nonneg _) hKR
  have hHom : |H| ≤ K₀ * Hν := by
    cases hd : S.damped
    · simp [H, Hν, hd]
    · have hnn : 0 ≤ (T.homogeneousCost g : ℝ) := Rat.cast_nonneg.2 (gapHom_nonneg T g)
      have hdiv : 1 / c₀ ≤ K₀ := by
        dsimp [K₀]
        linarith
      have hKc : (1 : ℝ) ≤ K₀ * c₀ := by
        have hmul := mul_le_mul_of_nonneg_right hdiv hc₀.le
        rwa [div_mul_cancel₀ _ hc₀.ne'] at hmul
      simp only [H, Hν, hd, ite_true, abs_of_nonneg hnn]
      calc
        (T.homogeneousCost g : ℝ) = 1 * (T.homogeneousCost g : ℝ) := by ring
        _ ≤ (K₀ * c₀) * (T.homogeneousCost g : ℝ) := mul_le_mul_of_nonneg_right hKc hnn
        _ = K₀ * (c₀ * (T.homogeneousCost g : ℝ)) := by ring
  have hsum : |∑ p, slopePiece p| ≤ K₀ * ∑ p, ratePiece p :=
    calc
      |∑ p, slopePiece p| ≤ ∑ p, |slopePiece p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p, K₀ * ratePiece p := Finset.sum_le_sum fun p _ => hEv p
      _ = K₀ * ∑ p, ratePiece p := by rw [← Finset.mul_sum]
  calc
    |((T.cost g).2 : ℝ)| = |(∑ p, slopePiece p) + H| := by rw [hB]
    _ ≤ |∑ p, slopePiece p| + |H| := abs_add_le _ _
    _ ≤ K₀ * ∑ p, ratePiece p + K₀ * Hν := by linarith [hsum, hHom]
    _ = K₀ * ((∑ p, ratePiece p) + Hν) := by ring
    _ = K₀ * mixedMainCost T.cost c₀ g := by rw [hνeq]

/-- Contribution of one event to a gap cost, on the left part of its layers, at the given rates. -/
private def contourLeftRate (S : MixedSpec) (c₀ : ℝ) (μ : MixedFastIndex S) : ℝ :=
  ∑ j : Fin S.left.count, S.left.rate c₀ j * ((μ (Fin.castAdd S.right.count j) : ℕ) : ℝ)

/-- Contribution of one event to a gap cost, on the right part of its layers, at the given rates. -/
private def contourRightRate (S : MixedSpec) (c₀ : ℝ) (μ : MixedFastIndex S) : ℝ :=
  ∑ j : Fin S.right.count, S.right.rate c₀ j * ((μ (Fin.natAdd S.left.count j) : ℕ) : ℝ)

private theorem contourLeftRate_nonneg {S : MixedSpec} {c₀ : ℝ} (hr : ∀ j, 0 < S.left.rate c₀ j)
    (μ : MixedFastIndex S) : 0 ≤ contourLeftRate S c₀ μ :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hr j).le (Nat.cast_nonneg _)

private theorem contourRightRate_nonneg {S : MixedSpec} {c₀ : ℝ} (hr : ∀ j, 0 < S.right.rate c₀ j)
    (μ : MixedFastIndex S) : 0 ≤ contourRightRate S c₀ μ :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hr j).le (Nat.cast_nonneg _)

private theorem contourHomogeneous_nonneg {S : MixedSpec} (T : OrderedMixedTree S)
    (g : Fin (T.eventCount + 1)) : 0 ≤ T.homogeneousCost g := by
  unfold OrderedMixedTree.homogeneousCost
  apply add_nonneg
  · split_ifs <;> norm_num
  · apply Finset.sum_nonneg
    intro parent _
    apply List.sum_nonneg
    intro x hx
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
    rcases c with _ | i
    · dsimp only
      split_ifs <;> norm_num
    · dsimp only
      split_ifs <;> norm_num

/-- A main cost of a tree is the sum of the per-event contributions, the left ones at events
not before the gap, the right ones before it, plus the homogeneous part when damped. -/
private theorem contourMainCost_eq {S : MixedSpec} {c₀ : ℝ} (T : OrderedMixedTree S)
    (g : Fin (T.eventCount + 1)) :
    mixedMainCost T.cost c₀ g =
      (∑ p : Fin T.eventCount, if g.val ≤ p.val then contourLeftRate S c₀ (T.index p)
        else contourRightRate S c₀ (T.index p))
        + (if S.damped then c₀ * (T.homogeneousCost g : ℝ) else 0) := by
  unfold mixedMainCost OrderedMixedTree.cost contourLeftRate contourRightRate mixedLeftCost
    mixedRightCost MixedRateList.rate
  have hcite : ∀ (P : Prop) [Decidable P] (x y : ℚ),
      ((if P then x else y : ℚ) : ℝ) = if P then (x : ℝ) else (y : ℝ) := by
    intro P _ x y
    split_ifs <;> rfl
  simp only [Bool.false_eq_true, ite_false, ite_true, hcite, Rat.cast_sum, Rat.cast_add, Rat.cast_mul,
    Rat.cast_zero, Rat.cast_natCast]
  rw [mul_add, Finset.mul_sum, ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro p _
    split_ifs
    · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
  · split_ifs <;> simp

/- Proof sketch. A main charge of a tree is a gap cost `∑_p [g ≤ p] ℓ_p + ∑_p [p < g] ρ_p (+ c₀ · homogeneous count)` with
nonnegative terms (positive rates at `c₀`, `hrates`; `mixedMainCharges` is the image of `mixedMainCost`). -/
/-- The main charges of a tree are nonnegative. -/
theorem mixedMainCharge_nonneg {S : MixedSpec} {c₀ : ℝ}
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j) (hc₀ : 0 ≤ c₀)
    (T : OrderedMixedTree S) {ν : ℝ} (hν : ν ∈ mixedMainCharges T.cost c₀) : 0 ≤ ν := by
  unfold mixedMainCharges at hν
  obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hν
  rw [contourMainCost_eq]
  have hsum : 0 ≤ ∑ p : Fin T.eventCount,
      if g.val ≤ p.val then contourLeftRate S c₀ (T.index p) else contourRightRate S c₀ (T.index p) :=
    Finset.sum_nonneg fun p _ => by
      split_ifs
      · exact contourLeftRate_nonneg hrates.1 _
      · exact contourRightRate_nonneg hrates.2 _
  have hhom : 0 ≤ (if S.damped then c₀ * (T.homogeneousCost g : ℝ) else 0) := by
    split_ifs
    · exact mul_nonneg hc₀ (Rat.cast_nonneg.2 (contourHomogeneous_nonneg T g))
    · exact le_rfl
  linarith

end Hilbert16.MixedLayers
