import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Defs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Factors
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.SeriesUniqueness
import Hilbert16.OneRateLayers.Pending.SmallTaylorCauchy
import Hilbert16.OneRateLayers.Pending.SmallTaylorExpansion
/-! # Optimal inner expansion of the infinite-anchor coefficients built from the factors -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers (smallTaylorCoeff)
open scoped BigOperators

namespace SlowChargeFactors

variable {a : ℕ} {d : ℕ} {r θ₀ s₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
  {F : ℂ → ℂ → ComplexSpace a → ℂ}


private theorem summable_prod_pow_small : ∀ (p : ℕ) (x : Fin p → ℝ), (∀ t, 0 ≤ x t) →
    (∀ t, x t < 1) → Summable (fun α : Fin p → ℕ => ∏ t, x t ^ α t)
  | 0, _, _, _ => Summable.of_finite
  | p + 1, x, hx0, hx1 => by
    have ih := summable_prod_pow_small p (fun t => x t.succ) (fun t => hx0 _) (fun t => hx1 _)
    have hg : Summable (fun a : ℕ => ‖x 0 ^ a‖) := by
      simp only [norm_pow, Real.norm_of_nonneg (hx0 0)]
      exact summable_geometric_of_lt_one (hx0 0) (hx1 0)
    have hn : Summable (fun β : Fin p → ℕ => ‖∏ t, x t.succ ^ β t‖) := by
      refine ih.congr fun β => ?_
      exact (Real.norm_of_nonneg (Finset.prod_nonneg fun t _ => pow_nonneg (hx0 _) _)).symm
    have h2 := summable_mul_of_summable_norm hg hn
    rw [← (Fin.consEquiv (fun _ : Fin (p + 1) => ℕ)).summable_iff]
    refine h2.congr fun ab => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

/-- A small Taylor coefficient is determined by any convergent expansion of the function on a polydisc
about the centre. Uniqueness of multi-index power-series coefficients. -/
private theorem coeff_eq_of_hasSum_small {p n : ℕ} {f : (Fin p → ℂ) × ComplexSpace n → ℂ}
    {c : (Fin p → ℂ) × ComplexSpace n} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ∀ y : (Fin p → ℂ) × ComplexSpace n, y.2 = c.2 → (∀ t, ‖y.1 t - c.1 t‖ ≤ ρ) →
      AnalyticAt ℂ f y)
    {b : (Fin p → ℕ) → ℂ}
    (hb : ∀ h : Fin p → ℂ, (∀ t, ‖h t‖ < ρ) →
      HasSum (fun β => b β * ∏ t, h t ^ β t) (f (c.1 + h, c.2))) (β : Fin p → ℕ) :
    smallTaylorCoeff f c β = b β := by
  have hzero : ∀ X : Fin p → ℂ, ‖X‖ < ρ →
      HasSum (fun α => (smallTaylorCoeff f c α - b α) * fastMonomial X α) 0 := by
    intro X hX
    have hcoord : ∀ t, ‖X t‖ < ρ := fun t => lt_of_le_of_lt (norm_le_pi_norm X t) hX
    have h3 := (Hilbert16.OneRateLayers.hasSum_smallTaylorCoeff_polydisc hρ hf hcoord).sub
      (hb X hcoord)
    rw [sub_self] at h3
    convert h3 using 1
    funext α
    simp only [fastMonomial]
    ring
  have hd := Hilbert16.OneRateLayers.multiIndexSeries_eq_zero hρ hzero
  have hβ := congrFun hd β
  simpa [sub_eq_zero] using hβ

/-- Taylor coefficients of a finite sum of analytic functions are the sums of the coefficients. -/
private theorem smallTaylorCoeff_sum_small {p n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → (Fin p → ℂ) × ComplexSpace n → ℂ} {c : (Fin p → ℂ) × ComplexSpace n} {ρ : ℝ}
    (hρ : 0 < ρ)
    (hf : ∀ i ∈ s, ∀ y : (Fin p → ℂ) × ComplexSpace n, y.2 = c.2 →
      (∀ t, ‖y.1 t - c.1 t‖ ≤ ρ) → AnalyticAt ℂ (f i) y) (β : Fin p → ℕ) :
    smallTaylorCoeff (fun y => ∑ i ∈ s, f i y) c β = ∑ i ∈ s, smallTaylorCoeff (f i) c β := by
  refine coeff_eq_of_hasSum_small (b := fun β => ∑ i ∈ s, smallTaylorCoeff (f i) c β) hρ
    (fun y hy hyb => Finset.analyticAt_fun_sum s (fun i hi => hf i hi y hy hyb)) ?_ β
  intro h hh
  have hsum := hasSum_sum (fun i hi =>
    Hilbert16.OneRateLayers.hasSum_smallTaylorCoeff_polydisc hρ (hf i hi) hh)
  convert hsum using 1
  funext β'
  rw [Finset.sum_mul]

/-- The one-variable Taylor series of a function holomorphic on a disc converges absolutely inside. -/
private theorem summable_norm_taylor_one {g : ℂ → ℂ} {R : ℝ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) {z : ℂ} (hz : ‖z‖ < R) :
    Summable (fun n : ℕ => ‖((n.factorial : ℂ)⁻¹ • (z - 0) ^ n • iteratedDeriv n g 0)‖) := by
  set r' : ℝ := (‖z‖ + R) / 2 with hr'def
  have hr1 : ‖z‖ < r' := by rw [hr'def]; linarith
  have hr2 : r' < R := by rw [hr'def]; linarith
  have hr0 : 0 < r' := lt_of_le_of_lt (norm_nonneg z) hr1
  have hmem : ((r' : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact hr2
  have hs := (Complex.hasSum_taylorSeries_on_ball hg hmem).summable
  have ht : Filter.Tendsto
      (fun n : ℕ => ‖((n.factorial : ℂ)⁻¹ • (((r' : ℝ) : ℂ) - 0) ^ n • iteratedDeriv n g 0)‖)
      Filter.atTop (nhds 0) := by
    have := hs.tendsto_atTop_zero.norm
    simpa using this
  obtain ⟨K, hK⟩ := ht.bddAbove_range
  have hbound : ∀ n : ℕ, ‖((n.factorial : ℂ)⁻¹ • (z - 0) ^ n • iteratedDeriv n g 0)‖ ≤
      K * (‖z‖ / r') ^ n := by
    intro n
    have h1 : ‖((n.factorial : ℂ)⁻¹ • (((r' : ℝ) : ℂ) - 0) ^ n • iteratedDeriv n g 0)‖ ≤ K :=
      hK ⟨n, rfl⟩
    have hN : ‖((n.factorial : ℂ)⁻¹ • (((r' : ℝ) : ℂ) - 0) ^ n • iteratedDeriv n g 0)‖ =
        r' ^ n * ‖((n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0)‖ := by
      simp only [sub_zero, smul_eq_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr0.le]
      ring
    have hN' : ‖((n.factorial : ℂ)⁻¹ • (z - 0) ^ n • iteratedDeriv n g 0)‖ =
        ‖z‖ ^ n * ‖((n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0)‖ := by
      simp only [sub_zero, smul_eq_mul, norm_mul, norm_pow]
      ring
    rw [hN] at h1
    rw [hN']
    have hpos : 0 < r' ^ n := pow_pos hr0 n
    have hq : (‖z‖ / r') ^ n * (r' ^ n) = ‖z‖ ^ n := by
      rw [← mul_pow, div_mul_cancel₀ _ hr0.ne']
    have hM : 0 ≤ ‖((n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0)‖ := norm_nonneg _
    calc ‖z‖ ^ n * ‖((n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0)‖
        = (‖z‖ / r') ^ n * (r' ^ n * ‖((n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0)‖) := by
          rw [← hq]; ring
      _ ≤ (‖z‖ / r') ^ n * K := by
          apply mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = K * (‖z‖ / r') ^ n := by ring
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) hbound ?_
  exact (summable_geometric_of_lt_one (div_nonneg (norm_nonneg z) hr0.le)
    ((div_lt_one hr0).mpr hr1)).mul_left K


/-- The one-variable Taylor coefficient `g^{(n)}(0) / n!`. -/
private def oneVarCoeff (g : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n g 0 / ((n.factorial : ℂ))

/-- The map `(β, n) ↦ (β 0 + n, β 1)` sending a product of a first-index and a clock exponent to the
total multi-index. -/
private def fiberMap (x : (Fin 2 → ℕ) × ℕ) : Fin 2 → ℕ := ![x.1 0 + x.2, x.1 1]

/-- Leibniz rule for a product of a two-variable analytic function `O` and a function `g` of the
first small argument alone: the second coefficient is the convolution in the first index. -/
private theorem smallTaylorCoeff_mul_one {a : ℕ} {w : ComplexSpace a}
    {O f : (Fin 2 → ℂ) × ComplexSpace a → ℂ} {g : ℂ → ℂ} {ρ R M : ℝ}
    (hρ : 0 < ρ) (hρR : ρ < R)
    (hO : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w →
      (∀ t, ‖y.1 t - (0 : Fin 2 → ℂ) t‖ ≤ ρ) → AnalyticAt ℂ O y ∧ ‖O y‖ ≤ M)
    (hf : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w →
      (∀ t, ‖y.1 t - (0 : Fin 2 → ℂ) t‖ ≤ ρ) → AnalyticAt ℂ f y)
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 R))
    (hfv : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w → f y = O y * g (y.1 0))
    (α : Fin 2 → ℕ) :
    smallTaylorCoeff f (0, w) α = ∑ i ∈ Finset.range (α 0 + 1),
      smallTaylorCoeff O (0, w) ![i, α 1] * oneVarCoeff g (α 0 - i) := by
  have hgd : DifferentiableOn ℂ g (Metric.ball 0 R) := hg.differentiableOn
  -- the expansion of `O` at the centre `(0, w)`
  have hE1 : ∀ h : Fin 2 → ℂ, (∀ t, ‖h t‖ < ρ) →
      HasSum (fun β => smallTaylorCoeff O (0, w) β * ∏ t, h t ^ β t) (O (h, w)) := by
    intro h hh
    have key := Hilbert16.OneRateLayers.hasSum_smallTaylorCoeff_polydisc
      (c := ((0 : Fin 2 → ℂ), w)) hρ (fun y hy hyb => (hO y hy hyb).1) hh
    dsimp only at key
    rw [zero_add] at key
    exact key
  -- the expansion of `g` at the centre `0`
  have hE2 : ∀ z : ℂ, ‖z‖ < R → HasSum (fun n : ℕ => oneVarCoeff g n * z ^ n) (g z) := by
    intro z hz
    have hmem : z ∈ Metric.ball (0 : ℂ) R := by rwa [Metric.mem_ball, dist_zero_right]
    have key := Complex.hasSum_taylorSeries_on_ball hgd hmem
    convert key using 1
    funext n
    simp only [oneVarCoeff, sub_zero, smul_eq_mul]
    ring
  -- summability of the absolute values of the two factors
  have hsumA : ∀ h : Fin 2 → ℂ, (∀ t, ‖h t‖ < ρ) →
      Summable (fun β : Fin 2 → ℕ => ‖smallTaylorCoeff O (0, w) β * ∏ t, h t ^ β t‖) := by
    intro h hh
    have hbound : ∀ β : Fin 2 → ℕ,
        ‖smallTaylorCoeff O (0, w) β * ∏ t, h t ^ β t‖ ≤ M * ∏ t, (‖h t‖ / ρ) ^ β t := by
      intro β
      have h1 := Hilbert16.OneRateLayers.smallTaylorCoeff_norm_le_polydisc
        (c := ((0 : Fin 2 → ℂ), w)) hρ (fun y hy hyb => hO y hy hyb) β
      have h2 : ‖∏ t, h t ^ β t‖ ≤ ∏ t, ‖h t‖ ^ β t := by
        rw [norm_prod]
        exact le_of_eq (Finset.prod_congr rfl fun t _ => norm_pow _ _)
      have h3 : ∏ t, (‖h t‖ / ρ) ^ β t = (∏ t, ‖h t‖ ^ β t) / ρ ^ (∑ t, β t) := by
        simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
      have hnn : 0 ≤ M / ρ ^ (∑ t, β t) := (norm_nonneg _).trans h1
      calc ‖smallTaylorCoeff O (0, w) β * ∏ t, h t ^ β t‖
          = ‖smallTaylorCoeff O (0, w) β‖ * ‖∏ t, h t ^ β t‖ := norm_mul _ _
        _ ≤ (M / ρ ^ (∑ t, β t)) * ∏ t, ‖h t‖ ^ β t :=
            mul_le_mul h1 h2 (norm_nonneg _) hnn
        _ = M * ∏ t, (‖h t‖ / ρ) ^ β t := by rw [h3]; ring
    refine Summable.of_nonneg_of_le (fun β => norm_nonneg _) hbound ?_
    exact (summable_prod_pow_small 2 (fun t => ‖h t‖ / ρ)
      (fun t => div_nonneg (norm_nonneg _) hρ.le)
      (fun t => (div_lt_one hρ).mpr (hh t))).mul_left M
  have hsumG : ∀ z : ℂ, ‖z‖ < R → Summable (fun n : ℕ => ‖oneVarCoeff g n * z ^ n‖) := by
    intro z hz
    refine (summable_norm_taylor_one hgd hz).congr fun n => ?_
    simp only [oneVarCoeff, sub_zero, smul_eq_mul]
    congr 1
    ring
  -- the expansion of the product, grouped by the fibres of `fiberMap`
  have hb : ∀ h : Fin 2 → ℂ, (∀ t, ‖h t‖ < ρ) →
      HasSum (fun β : Fin 2 → ℕ => (∑ i ∈ Finset.range (β 0 + 1),
          smallTaylorCoeff O (0, w) ![i, β 1] * oneVarCoeff g (β 0 - i)) * ∏ t, h t ^ β t)
        (f ((0 : Fin 2 → ℂ) + h, w)) := by
    intro h hh
    have hgh : ‖h 0‖ < R := (hh 0).trans hρR
    have hsum : Summable (fun x : (Fin 2 → ℕ) × ℕ =>
        (smallTaylorCoeff O (0, w) x.1 * ∏ t, h t ^ x.1 t) * (oneVarCoeff g x.2 * h 0 ^ x.2)) :=
      summable_mul_of_summable_norm
        (f := fun β : Fin 2 → ℕ => smallTaylorCoeff O (0, w) β * ∏ t, h t ^ β t)
        (g := fun n : ℕ => oneVarCoeff g n * h 0 ^ n) (hsumA h hh) (hsumG (h 0) hgh)
    have hsum_val : ∑' x : (Fin 2 → ℕ) × ℕ,
        (smallTaylorCoeff O (0, w) x.1 * ∏ t, h t ^ x.1 t) * (oneVarCoeff g x.2 * h 0 ^ x.2) =
        O (h, w) * g (h 0) := by
      have key := tsum_mul_tsum_of_summable_norm
        (f := fun β : Fin 2 → ℕ => smallTaylorCoeff O (0, w) β * ∏ t, h t ^ β t)
        (g := fun n : ℕ => oneVarCoeff g n * h 0 ^ n) (hsumA h hh) (hsumG (h 0) hgh)
      rw [(hE1 h hh).tsum_eq, (hE2 (h 0) hgh).tsum_eq] at key
      exact key.symm
    have hfib := hsum.hasSum.tsum_fiberwise fiberMap
    have hfinal : HasSum (fun α : Fin 2 → ℕ => (∑ i ∈ Finset.range (α 0 + 1),
        smallTaylorCoeff O (0, w) ![i, α 1] * oneVarCoeff g (α 0 - i)) * ∏ t, h t ^ α t)
        (O (h, w) * g (h 0)) := by
      rw [← hsum_val]
      convert hfib using 1
      funext α
      have hset : fiberMap ⁻¹' {α} = ↑(Finset.image
          (fun i : ℕ => ((![i, α 1] : Fin 2 → ℕ), α 0 - i)) (Finset.range (α 0 + 1))) := by
        ext ⟨β, n⟩
        rw [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_image]
        constructor
        · intro hx
          have h0 : β 0 + n = α 0 := by simpa [fiberMap] using congrFun hx 0
          have h1 : β 1 = α 1 := by simpa [fiberMap] using congrFun hx 1
          refine ⟨β 0, Finset.mem_range.mpr (by omega), ?_⟩
          have hβ : (![β 0, α 1] : Fin 2 → ℕ) = β := by
            funext t
            fin_cases t <;> simp [h1]
          exact Prod.ext hβ (by simp only; omega)
        · rintro ⟨i, hi, hx⟩
          obtain ⟨hβ, hn⟩ := Prod.mk.inj hx
          have hi' : i ≤ α 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          subst hβ
          subst hn
          have hsum0 : i + (α 0 - i) = α 0 := by omega
          funext t
          fin_cases t
          · simp [fiberMap, hsum0]
          · simp [fiberMap]
      have hinj : ∀ x ∈ Finset.range (α 0 + 1), ∀ y ∈ Finset.range (α 0 + 1),
          ((![x, α 1] : Fin 2 → ℕ), α 0 - x) = ((![y, α 1] : Fin 2 → ℕ), α 0 - y) → x = y := by
        intro x _ y _ hxy
        have := congrArg Prod.fst hxy
        simpa using congrFun this 0
      rw [hset]
      refine Eq.trans ?_ (Finset.tsum_subtype' _ (fun x : (Fin 2 → ℕ) × ℕ =>
        (smallTaylorCoeff O (0, w) x.1 * ∏ t, h t ^ x.1 t) * (oneVarCoeff g x.2 * h 0 ^ x.2))).symm
      rw [Finset.sum_image (fun x hx y hy hxy => hinj x hx y hy hxy), Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ α 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsum0 : h 0 ^ α 0 = h 0 ^ i * h 0 ^ (α 0 - i) := by
        rw [← pow_add, Nat.add_sub_cancel' hi']
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        hsum0]
      ring
    rw [hfv ((0 : Fin 2 → ℂ) + h, w) rfl]
    simp only [zero_add]
    exact hfinal
  exact coeff_eq_of_hasSum_small (c := ((0 : Fin 2 → ℂ), w)) hρ hf hb α


/-- Splitting a multi-index of `Fin (m + n)` into its first `m` and last `n` entries. -/
private def splitEquiv (m n : ℕ) : (Fin m → ℕ) × (Fin n → ℕ) ≃ (Fin (m + n) → ℕ) where
  toFun x := Fin.append x.1 x.2
  invFun β := ((fun i => β (Fin.castAdd n i)), (fun j => β (Fin.natAdd m j)))
  left_inv x := Prod.ext (funext fun i => Fin.append_left _ _ _) (funext fun j => Fin.append_right _ _ _)
  right_inv β := Fin.append_castAdd_natAdd

/-- Absolute summability of the small Taylor coefficients of a function bounded on a polydisc. -/
private theorem summable_coeff_norm_polydisc {p n : ℕ} {f : (Fin p → ℂ) × ComplexSpace n → ℂ}
    {w : ComplexSpace n} {ρ M : ℝ} (hρ : 0 < ρ)
    (hf : ∀ y : (Fin p → ℂ) × ComplexSpace n, y.2 = w →
      (∀ t, ‖y.1 t - (0 : Fin p → ℂ) t‖ ≤ ρ) → AnalyticAt ℂ f y ∧ ‖f y‖ ≤ M)
    (h : Fin p → ℂ) (hh : ∀ t, ‖h t‖ < ρ) :
    Summable (fun β : Fin p → ℕ => ‖smallTaylorCoeff f (0, w) β * ∏ t, h t ^ β t‖) := by
  have hbound : ∀ β : Fin p → ℕ,
      ‖smallTaylorCoeff f (0, w) β * ∏ t, h t ^ β t‖ ≤ M * ∏ t, (‖h t‖ / ρ) ^ β t := by
    intro β
    have h1 := Hilbert16.OneRateLayers.smallTaylorCoeff_norm_le_polydisc
      (c := ((0 : Fin p → ℂ), w)) hρ (fun y hy hyb => hf y hy hyb) β
    have h2 : ‖∏ t, h t ^ β t‖ ≤ ∏ t, ‖h t‖ ^ β t := by
      rw [norm_prod]
      exact le_of_eq (Finset.prod_congr rfl fun t _ => norm_pow _ _)
    have h3 : ∏ t, (‖h t‖ / ρ) ^ β t = (∏ t, ‖h t‖ ^ β t) / ρ ^ (∑ t, β t) := by
      simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    have hnn : 0 ≤ M / ρ ^ (∑ t, β t) := (norm_nonneg _).trans h1
    calc ‖smallTaylorCoeff f (0, w) β * ∏ t, h t ^ β t‖
        = ‖smallTaylorCoeff f (0, w) β‖ * ‖∏ t, h t ^ β t‖ := norm_mul _ _
      _ ≤ (M / ρ ^ (∑ t, β t)) * ∏ t, ‖h t‖ ^ β t :=
          mul_le_mul h1 h2 (norm_nonneg _) hnn
      _ = M * ∏ t, (‖h t‖ / ρ) ^ β t := by rw [h3]; ring
  refine Summable.of_nonneg_of_le (fun β => norm_nonneg _) hbound ?_
  exact (summable_prod_pow_small p (fun t => ‖h t‖ / ρ)
    (fun t => div_nonneg (norm_nonneg _) hρ.le)
    (fun t => (div_lt_one hρ).mpr (hh t))).mul_left M

/-- The re-expansion: the Taylor coefficient of the slice `u ↦ F(u, ζ)` of a five-variable function is
the charge series in `ζ` of its coefficients whose first two indices are the slice indices. -/
private theorem smallTaylorCoeff_slice_eq_chargeSeries {a : ℕ} {w : ComplexSpace a}
    {F5 : (Fin 5 → ℂ) × ComplexSpace a → ℂ} {ρ M : ℝ} (hρ : 0 < ρ)
    (hF : ∀ y : (Fin 5 → ℂ) × ComplexSpace a, y.2 = w →
      (∀ t, ‖y.1 t - (0 : Fin 5 → ℂ) t‖ ≤ ρ) → AnalyticAt ℂ F5 y ∧ ‖F5 y‖ ≤ M)
    (ζ : Fin 3 → ℂ) (hζ : ∀ t, ‖ζ t‖ < ρ) (α : Fin 2 → ℕ) :
    smallTaylorCoeff (fun y : (Fin 2 → ℂ) × ComplexSpace a =>
        F5 (![y.1 0, y.1 1, ζ 0, ζ 1, ζ 2], y.2)) (0, w) α =
      chargeSeries (fun κ : Fin 3 → ℕ => smallTaylorCoeff F5 (0, w) ![α 0, α 1, κ 0, κ 1, κ 2]) ζ := by
  -- analyticity of the slice
  have hvec : ∀ y : (Fin 2 → ℂ) × ComplexSpace a,
      AnalyticAt ℂ (fun y : (Fin 2 → ℂ) × ComplexSpace a =>
        ((![y.1 0, y.1 1, ζ 0, ζ 1, ζ 2] : Fin 5 → ℂ), y.2)) y := by
    intro y
    have hcoord : ∀ i : Fin 2, AnalyticAt ℂ (fun y : (Fin 2 → ℂ) × ComplexSpace a => y.1 i) y := by
      intro i
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticAt y.1).comp
        analyticAt_fst
    have hpi : AnalyticAt ℂ (fun y : (Fin 2 → ℂ) × ComplexSpace a =>
        (![y.1 0, y.1 1, ζ 0, ζ 1, ζ 2] : Fin 5 → ℂ)) y := by
      refine analyticAt_pi_iff.mpr fun i => ?_
      fin_cases i
      · exact hcoord 0
      · exact hcoord 1
      · exact analyticAt_const
      · exact analyticAt_const
      · exact analyticAt_const
    exact hpi.prod analyticAt_snd
  have hslice_an : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w →
      (∀ t, ‖y.1 t - (0 : Fin 2 → ℂ) t‖ ≤ ρ) → AnalyticAt ℂ (fun y : (Fin 2 → ℂ) × ComplexSpace a =>
        F5 (![y.1 0, y.1 1, ζ 0, ζ 1, ζ 2], y.2)) y := by
    intro y hy hyb
    have hy' : ∀ t, ‖y.1 t‖ ≤ ρ := fun t => by simpa using hyb t
    have hmem : ∀ t, ‖(![y.1 0, y.1 1, ζ 0, ζ 1, ζ 2] : Fin 5 → ℂ) t - (0 : Fin 5 → ℂ) t‖ ≤ ρ := by
      intro t
      fin_cases t
      · simpa using hy' 0
      · simpa using hy' 1
      · simpa using (hζ 0).le
      · simpa using (hζ 1).le
      · simpa using (hζ 2).le
    exact ((hF _ (by simpa using hy) hmem).1).comp (hvec y)
  have hb : ∀ u : Fin 2 → ℂ, (∀ t, ‖u t‖ < ρ) →
      HasSum (fun α' : Fin 2 → ℕ => chargeSeries
          (fun κ : Fin 3 → ℕ => smallTaylorCoeff F5 (0, w) ![α' 0, α' 1, κ 0, κ 1, κ 2]) ζ *
          ∏ t, u t ^ α' t)
        ((fun y : (Fin 2 → ℂ) × ComplexSpace a => F5 (![y.1 0, y.1 1, ζ 0, ζ 1, ζ 2], y.2))
          ((0 : Fin 2 → ℂ) + u, w)) := by
    intro u hu
    have hvs : ∀ t, ‖(![u 0, u 1, ζ 0, ζ 1, ζ 2] : Fin 5 → ℂ) t‖ < ρ := by
      intro t
      fin_cases t
      · simpa using hu 0
      · simpa using hu 1
      · simpa using hζ 0
      · simpa using hζ 1
      · simpa using hζ 2
    have E5 := Hilbert16.OneRateLayers.hasSum_smallTaylorCoeff_polydisc
      (c := ((0 : Fin 5 → ℂ), w)) hρ (fun y hy hyb => (hF y hy hyb).1) hvs
    dsimp only at E5
    rw [zero_add] at E5
    have hsplit : HasSum (fun x : (Fin 2 → ℕ) × (Fin 3 → ℕ) =>
        smallTaylorCoeff F5 (0, w) (splitEquiv 2 3 x) *
          ∏ t, (![u 0, u 1, ζ 0, ζ 1, ζ 2] : Fin 5 → ℂ) t ^ (splitEquiv 2 3 x) t)
        (F5 (![u 0, u 1, ζ 0, ζ 1, ζ 2], w)) :=
      (Equiv.hasSum_iff (splitEquiv 2 3)).mpr E5
    have hsumE := hsplit.summable
    have hfiber : ∀ α' : Fin 2 → ℕ,
        ∑' κ : Fin 3 → ℕ, smallTaylorCoeff F5 (0, w) (splitEquiv 2 3 (α', κ)) *
          ∏ t, (![u 0, u 1, ζ 0, ζ 1, ζ 2] : Fin 5 → ℂ) t ^ (splitEquiv 2 3 (α', κ)) t =
        chargeSeries (fun κ : Fin 3 → ℕ => smallTaylorCoeff F5 (0, w)
          ![α' 0, α' 1, κ 0, κ 1, κ 2]) ζ * ∏ t, u t ^ α' t := by
      intro α'
      have hsplit_app : ∀ κ : Fin 3 → ℕ,
          splitEquiv 2 3 (α', κ) = ![α' 0, α' 1, κ 0, κ 1, κ 2] := by
        intro κ
        funext i
        fin_cases i <;> rfl
      have hterm : ∀ κ : Fin 3 → ℕ,
          smallTaylorCoeff F5 (0, w) (splitEquiv 2 3 (α', κ)) *
            ∏ t, (![u 0, u 1, ζ 0, ζ 1, ζ 2] : Fin 5 → ℂ) t ^ (splitEquiv 2 3 (α', κ)) t =
          (∏ t, u t ^ α' t) * (smallTaylorCoeff F5 (0, w) ![α' 0, α' 1, κ 0, κ 1, κ 2] *
            chargeMonomial ζ κ) := by
        intro κ
        rw [hsplit_app κ]
        simp [Fin.prod_univ_five, Fin.prod_univ_three, Fin.prod_univ_two, chargeMonomial]
        ring
      rw [tsum_congr hterm, tsum_mul_left]
      unfold chargeSeries
      ring
    have key : HasSum (fun α' : Fin 2 → ℕ => chargeSeries
        (fun κ : Fin 3 → ℕ => smallTaylorCoeff F5 (0, w) ![α' 0, α' 1, κ 0, κ 1, κ 2]) ζ *
        ∏ t, u t ^ α' t) (F5 (![u 0, u 1, ζ 0, ζ 1, ζ 2], w)) := by
      have hfinal := hsplit.prod_fiberwise (fun α' => (hsumE.prod_factor α').hasSum)
      convert hfinal using 1
      funext α'
      exact (hfiber α').symm
    have hval : (fun y : (Fin 2 → ℂ) × ComplexSpace a => F5 (![y.1 0, y.1 1, ζ 0, ζ 1, ζ 2], y.2))
        ((0 : Fin 2 → ℂ) + u, w) = F5 (![u 0, u 1, ζ 0, ζ 1, ζ 2], w) := by
      simp
    rw [hval]
    exact key
  exact Hilbert16.AdditiveA.SlowChargeFactors.coeff_eq_of_hasSum_small (c := ((0 : Fin 2 → ℂ), w))
    hρ hslice_an hb α


/-- Taylor coefficients are additive for functions analytic near the centre. -/
private theorem smallTaylorCoeff_add_small {p n : ℕ} {f g : (Fin p → ℂ) × ComplexSpace n → ℂ}
    {c : (Fin p → ℂ) × ComplexSpace n} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ∀ y, y.2 = c.2 → (∀ t, ‖y.1 t - c.1 t‖ ≤ ρ) → AnalyticAt ℂ f y)
    (hg : ∀ y, y.2 = c.2 → (∀ t, ‖y.1 t - c.1 t‖ ≤ ρ) → AnalyticAt ℂ g y) (β : Fin p → ℕ) :
    smallTaylorCoeff (fun y => f y + g y) c β = smallTaylorCoeff f c β + smallTaylorCoeff g c β := by
  refine coeff_eq_of_hasSum_small (b := fun β => smallTaylorCoeff f c β + smallTaylorCoeff g c β)
    hρ (fun y hy hyb => (hf y hy hyb).add (hg y hy hyb)) ?_ β
  intro h hh
  have h1 := Hilbert16.OneRateLayers.hasSum_smallTaylorCoeff_polydisc hρ hf hh
  have h2 := Hilbert16.OneRateLayers.hasSum_smallTaylorCoeff_polydisc hρ hg hh
  convert h1.add h2 using 1
  funext β'
  ring

/-- Taylor coefficients commute with multiplication by a constant. -/
private theorem smallTaylorCoeff_const_mul_small {p n : ℕ} {f : (Fin p → ℂ) × ComplexSpace n → ℂ}
    {c : (Fin p → ℂ) × ComplexSpace n} {ρ : ℝ} (hρ : 0 < ρ) (s : ℂ)
    (hf : ∀ y, y.2 = c.2 → (∀ t, ‖y.1 t - c.1 t‖ ≤ ρ) → AnalyticAt ℂ f y) (β : Fin p → ℕ) :
    smallTaylorCoeff (fun y => s * f y) c β = s * smallTaylorCoeff f c β := by
  refine coeff_eq_of_hasSum_small (b := fun β => s * smallTaylorCoeff f c β) hρ
    (fun y hy hyb => (analyticAt_const (v := s)).mul (hf y hy hyb)) ?_ β
  intro h hh
  have h1 := Hilbert16.OneRateLayers.hasSum_smallTaylorCoeff_polydisc hρ hf hh
  convert h1.mul_left s using 1
  funext β'
  ring

/-- Finitely many exponentially decaying bounds have a common exponent. -/
private theorem exists_common_exp {ι : Type*} [DecidableEq ι] (s : Finset ι) (d C : ι → ℝ)
    (hd : ∀ i ∈ s, 0 < d i) (hC : ∀ i ∈ s, 0 ≤ C i) :
    ∃ d0 : ℝ, 0 < d0 ∧ ∃ C0 : ℝ, 0 ≤ C0 ∧
      ∀ i ∈ s, ∀ x : ℝ, 0 ≤ x → C i * Real.exp (-(d i * x)) ≤ C0 * Real.exp (-(d0 * x)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, 0, le_rfl, by simp⟩
  | insert i s hi ih =>
    obtain ⟨d0, hd0, C0, hC0, hbd⟩ := ih (fun j hj => hd j (Finset.mem_insert_of_mem hj))
      (fun j hj => hC j (Finset.mem_insert_of_mem hj))
    have hdi : 0 < d i := hd i (Finset.mem_insert_self _ _)
    have hCi : 0 ≤ C i := hC i (Finset.mem_insert_self _ _)
    refine ⟨min d0 (d i), lt_min hd0 hdi, C0 + C i, add_nonneg hC0 hCi, ?_⟩
    intro j hj x hx
    rcases Finset.mem_insert.mp hj with hji | hj'
    · subst hji
      have hm : min d0 (d j) * x ≤ d j * x := mul_le_mul_of_nonneg_right (min_le_right _ _) hx
      have hle : Real.exp (-(d j * x)) ≤ Real.exp (-(min d0 (d j) * x)) :=
        Real.exp_le_exp.mpr (by linarith)
      have h1 : C j * Real.exp (-(d j * x)) ≤ C j * Real.exp (-(min d0 (d j) * x)) :=
        mul_le_mul_of_nonneg_left hle hCi
      have h2 : C j * Real.exp (-(min d0 (d j) * x)) ≤
          (C0 + C j) * Real.exp (-(min d0 (d j) * x)) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      exact h1.trans h2
    · have h1 := hbd j hj' x hx
      have hm : min d0 (d i) * x ≤ d0 * x := mul_le_mul_of_nonneg_right (min_le_left _ _) hx
      have hle : Real.exp (-(d0 * x)) ≤ Real.exp (-(min d0 (d i) * x)) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : C0 * Real.exp (-(d0 * x)) ≤ C0 * Real.exp (-(min d0 (d i) * x)) :=
        mul_le_mul_of_nonneg_left hle hC0
      have h3 : C0 * Real.exp (-(min d0 (d i) * x)) ≤
          (C0 + C i) * Real.exp (-(min d0 (d i) * x)) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      exact h1.trans (h2.trans h3)

/-- `J² ≤ 2 · 2^J` for natural numbers. -/
private theorem sq_le_two_mul_two_pow (J : ℕ) : (J : ℝ) ^ 2 ≤ 2 * 2 ^ J := by
  induction J with
  | zero => norm_num
  | succ k ih =>
    rcases Nat.lt_or_ge k 3 with hk | hk
    · interval_cases k <;> norm_num
    · have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
      have h1 : ((k : ℝ) + 1) ^ 2 ≤ 2 * (k : ℝ) ^ 2 := by nlinarith
      have h2 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
      push_cast
      rw [h2]
      linarith

/-- The cross terms of a product of two truncated Gevrey-type series, at total order at least `J`,
are exponentially small in `J`. -/
private theorem cross_term_bound (G p A : ℝ) (hG : 0 < G) (hA : 0 ≤ A) (hp : 0 < p)
    (hpG : p * G ≤ 1 / 8) (J : ℕ) (x : ℂ) (hx : 0 < ‖x‖) (hJ : (J : ℝ) ≤ p * ‖x‖)
    (c : ℕ → ℕ → ℂ)
    (hc : ∀ k m, ‖c k m‖ ≤ A * G ^ (k + m) * (k.factorial : ℝ) * (m.factorial : ℝ)) :
    ‖∑ k ∈ Finset.range J, ∑ m ∈ Finset.range J,
        (if J ≤ k + m then x⁻¹ ^ (k + m) * c k m else 0)‖ ≤ 2 * A * (1 / 2) ^ J := by
  have hterm : ∀ k ∈ Finset.range J, ∀ m ∈ Finset.range J,
      ‖(if J ≤ k + m then x⁻¹ ^ (k + m) * c k m else 0)‖ ≤ A * (1 / 4) ^ J := by
    intro k hk m hm
    have hkJ : k < J := Finset.mem_range.mp hk
    have hmJ : m < J := Finset.mem_range.mp hm
    split_ifs with hkm
    · set n := k + m with hn
      have hnJ : (n : ℝ) < 2 * (J : ℝ) := by
        have : (n : ℝ) ≤ (J : ℝ) + (J : ℝ) - 2 := by
          have h1 : (k : ℝ) ≤ (J : ℝ) - 1 := by
            have : k + 1 ≤ J := hkJ
            have : (k : ℝ) + 1 ≤ (J : ℝ) := by exact_mod_cast this
            linarith
          have h2 : (m : ℝ) ≤ (J : ℝ) - 1 := by
            have : m + 1 ≤ J := hmJ
            have : (m : ℝ) + 1 ≤ (J : ℝ) := by exact_mod_cast this
            linarith
          rw [hn]; push_cast; linarith
        linarith
      -- the factorials are bounded by a power of `n`
      have hfac : (k.factorial : ℝ) * (m.factorial : ℝ) ≤ (n : ℝ) ^ n := by
        have hk1 : k.factorial ≤ n ^ k := by
          calc k.factorial ≤ k ^ k := Nat.factorial_le_pow k
            _ ≤ n ^ k := Nat.pow_le_pow_left (by omega) k
        have hm1 : m.factorial ≤ n ^ m := by
          calc m.factorial ≤ m ^ m := Nat.factorial_le_pow m
            _ ≤ n ^ m := Nat.pow_le_pow_left (by omega) m
        have : k.factorial * m.factorial ≤ n ^ k * n ^ m := Nat.mul_le_mul hk1 hm1
        rw [← pow_add, ← hn] at this
        exact_mod_cast this
      have hnorm : ‖x⁻¹ ^ n * c k m‖ ≤ A * (G * (n : ℝ) / ‖x‖) ^ n := by
        rw [norm_mul, norm_pow, norm_inv]
        have hc' := hc k m
        rw [← hn] at hc'
        have hxn : 0 < ‖x‖ ^ n := pow_pos hx n
        calc ‖x‖⁻¹ ^ n * ‖c k m‖ ≤ ‖x‖⁻¹ ^ n * (A * G ^ n * (k.factorial : ℝ) * (m.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left hc' (by positivity)
          _ = A * (G ^ n * (k.factorial : ℝ) * (m.factorial : ℝ)) / ‖x‖ ^ n := by
              rw [inv_pow, div_eq_mul_inv]; ring
          _ ≤ A * (G ^ n * (n : ℝ) ^ n) / ‖x‖ ^ n := by
              apply div_le_div_of_nonneg_right _ hxn.le
              have hG' : 0 ≤ G ^ n := by positivity
              have hfac' := mul_le_mul_of_nonneg_left hfac hG'
              have hA' := mul_le_mul_of_nonneg_left hfac' hA
              calc A * (G ^ n * (k.factorial : ℝ) * (m.factorial : ℝ))
                  = A * (G ^ n * ((k.factorial : ℝ) * (m.factorial : ℝ))) := by ring
                _ ≤ A * (G ^ n * (n : ℝ) ^ n) := by
                    apply mul_le_mul_of_nonneg_left _ hA
                    exact mul_le_mul_of_nonneg_left hfac hG'
          _ = A * (G * (n : ℝ) / ‖x‖) ^ n := by
              rw [div_pow, mul_pow]; ring
      have hratio : G * (n : ℝ) / ‖x‖ ≤ 1 / 4 := by
        rw [div_le_iff₀ hx]
        have h2 : (n : ℝ) ≤ 2 * p * ‖x‖ := by linarith
        have h3 : G * (n : ℝ) ≤ G * (2 * p * ‖x‖) := mul_le_mul_of_nonneg_left h2 hG.le
        nlinarith
      have hpow : (G * (n : ℝ) / ‖x‖) ^ n ≤ (1 / 4) ^ J := by
        have hnn : 0 ≤ G * (n : ℝ) / ‖x‖ := by positivity
        calc (G * (n : ℝ) / ‖x‖) ^ n ≤ (1 / 4) ^ n := pow_le_pow_left₀ hnn hratio n
          _ ≤ (1 / 4) ^ J := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      calc ‖x⁻¹ ^ n * c k m‖ ≤ A * (G * (n : ℝ) / ‖x‖) ^ n := hnorm
        _ ≤ A * (1 / 4) ^ J := mul_le_mul_of_nonneg_left hpow hA
    · simp [hA]
  have hsum_bound : ‖∑ k ∈ Finset.range J, ∑ m ∈ Finset.range J,
        (if J ≤ k + m then x⁻¹ ^ (k + m) * c k m else 0)‖ ≤
      ∑ k ∈ Finset.range J, ∑ m ∈ Finset.range J, A * (1 / 4) ^ J := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    exact hterm k hk m hm
  refine hsum_bound.trans ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hJ2 := sq_le_two_mul_two_pow J
  have hpos : 0 ≤ (1 / 4 : ℝ) ^ J := by positivity
  calc (J : ℝ) * ((J : ℝ) * (A * (1 / 4) ^ J))
      = A * ((J : ℝ) ^ 2 * (1 / 4) ^ J) := by ring
    _ ≤ A * ((2 * 2 ^ J) * (1 / 4) ^ J) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hJ2 hpos) hA
    _ = 2 * A * (1 / 2) ^ J := by
        have : (2 : ℝ) ^ J * (1 / 4) ^ J = (1 / 2) ^ J := by
          rw [← mul_pow]; norm_num
        calc A * ((2 * 2 ^ J) * (1 / 4) ^ J) = 2 * A * (2 ^ J * (1 / 4) ^ J) := by ring
          _ = 2 * A * (1 / 2) ^ J := by rw [this]

/-- The truncated geometric series of the outer error. -/
private theorem sum_powers_small_bound (G p : ℝ) (hG : 0 < G) (hp : 0 < p) (hpG : p * G ≤ 1 / 8)
    (J : ℕ) (x : ℂ) (hx : 0 < ‖x‖) (hJ : (J : ℝ) ≤ p * ‖x‖) :
    ∑ k ∈ Finset.range J, ‖x⁻¹ ^ k‖ * (G ^ k * (k.factorial : ℝ)) ≤ 2 := by
  have hterm : ∀ k ∈ Finset.range J, ‖x⁻¹ ^ k‖ * (G ^ k * (k.factorial : ℝ)) ≤ (1 / 8) ^ k := by
    intro k hk
    have hkJ : k < J := Finset.mem_range.mp hk
    have hkp : (k : ℝ) ≤ p * ‖x‖ := by
      have : (k : ℝ) ≤ (J : ℝ) := by exact_mod_cast hkJ.le
      linarith
    have hfac : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
    have hratio : (k : ℝ) / ‖x‖ ≤ p := by
      rw [div_le_iff₀ hx]; linarith
    have hnorm : ‖x⁻¹ ^ k‖ = 1 / ‖x‖ ^ k := by
      rw [norm_pow, norm_inv, one_div, inv_pow]
    rw [hnorm]
    calc 1 / ‖x‖ ^ k * (G ^ k * (k.factorial : ℝ))
        ≤ 1 / ‖x‖ ^ k * (G ^ k * (k : ℝ) ^ k) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = (G * (k : ℝ) / ‖x‖) ^ k := by
          rw [div_pow, mul_pow]; ring
      _ ≤ (G * p) ^ k := by
          apply pow_le_pow_left₀ (by positivity)
          rw [div_eq_mul_inv, mul_comm (G : ℝ), mul_assoc]
          have : (k : ℝ) * ‖x‖⁻¹ ≤ p := by
            rw [← div_eq_mul_inv]; exact hratio
          nlinarith
      _ ≤ (1 / 8) ^ k := by
          apply pow_le_pow_left₀ (by positivity)
          linarith
  calc ∑ k ∈ Finset.range J, ‖x⁻¹ ^ k‖ * (G ^ k * (k.factorial : ℝ))
      ≤ ∑ k ∈ Finset.range J, (1 / 8 : ℝ) ^ k := Finset.sum_le_sum hterm
    _ ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1 / 8 : ℝ) ≠ 1)]
        have h0 : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ J := by positivity
        have h1 : (1 / 8 : ℝ) ^ J ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        rw [div_le_iff_of_neg (by norm_num)]
        linarith


/-- The two-variable slice map `y ↦ (![y.1 0, y.1 1, ζ 0, ζ 1, ζ 2], y.2)` is analytic. -/
private theorem analyticAt_slice_vec {a : ℕ} (ζ : Fin 3 → ℂ) (y : (Fin 2 → ℂ) × ComplexSpace a) :
    AnalyticAt ℂ (fun y : (Fin 2 → ℂ) × ComplexSpace a =>
      ((![y.1 0, y.1 1, ζ 0, ζ 1, ζ 2] : Fin 5 → ℂ), y.2)) y := by
  have hcoord : ∀ i : Fin 2, AnalyticAt ℂ (fun y : (Fin 2 → ℂ) × ComplexSpace a => y.1 i) y := by
    intro i
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticAt y.1).comp
      analyticAt_fst
  have hpi : AnalyticAt ℂ (fun y : (Fin 2 → ℂ) × ComplexSpace a =>
      (![y.1 0, y.1 1, ζ 0, ζ 1, ζ 2] : Fin 5 → ℂ)) y := by
    refine analyticAt_pi_iff.mpr fun i => ?_
    fin_cases i
    · exact hcoord 0
    · exact hcoord 1
    · exact analyticAt_const
    · exact analyticAt_const
    · exact analyticAt_const
  exact hpi.prod analyticAt_snd

/-- The formal product of one charge is analytic on the polydisc of radius `formalRadius`. -/
private theorem formalProduct_analyticAt {d : ℕ} {r θ₀ s₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} {F : ℂ → ℂ → ComplexSpace a → ℂ}
    (Φ : SlowChargeFactors d r θ₀ s₀ α₀ room upper F) (jQ jq : ℕ)
    {y : (Fin 5 → ℂ) × ComplexSpace a} (hy1 : y.1 ∈ Metric.ball (0 : Fin 5 → ℂ) Φ.formalRadius)
    (hy2 : y.2 ∈ room) : AnalyticAt ℂ (Φ.formalProduct jQ jq) y := by
  unfold SlowChargeFactors.formalProduct
  refine Finset.analyticAt_fun_sum _ fun k _ => ?_
  have hO : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a => Φ.outerFormal jQ k p.1 p.2) y :=
    Φ.outerFormal_analytic jQ k y ⟨hy1, hy2⟩
  have hfst0 : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a => p.1 0) y :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (0 : Fin 5)).analyticAt y.1).comp
      analyticAt_fst
  have hmap : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a => (p.1 0, p.2)) y :=
    hfst0.prod analyticAt_snd
  have hz : y.1 0 ∈ Metric.ball (0 : ℂ) Φ.formalRadius := by
    rw [Metric.mem_ball, dist_zero_right] at hy1 ⊢
    exact lt_of_le_of_lt (norm_le_pi_norm y.1 0) hy1
  have hIg : AnalyticAt ℂ (fun p : ℂ × ComplexSpace a => Φ.innerFormal (jq - k) p.1 p.2)
      (y.1 0, y.2) := Φ.innerFormal_analytic (jq - k) (y.1 0, y.2) ⟨hz, hy2⟩
  have hI : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a => Φ.innerFormal (jq - k) (p.1 0) p.2) y :=
    AnalyticAt.comp (f := fun p : (Fin 5 → ℂ) × ComplexSpace a => (p.1 0, p.2)) (x := y) hIg hmap
  exact hO.mul hI

/-- Norm bound of the formal product on the polydisc of radius `formalRadius`. -/
private theorem formalProduct_norm_le {d : ℕ} {r θ₀ s₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} {F : ℂ → ℂ → ComplexSpace a → ℂ}
    (Φ : SlowChargeFactors d r θ₀ s₀ α₀ room upper F) (jQ jq : ℕ)
    {y : (Fin 5 → ℂ) × ComplexSpace a} (hy1 : y.1 ∈ Metric.ball (0 : Fin 5 → ℂ) Φ.formalRadius)
    (hy2 : y.2 ∈ room) :
    ‖Φ.formalProduct jQ jq y‖ ≤
      ((jq : ℝ) + 1) * Φ.gevrey ^ (jQ + jq + 2) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) := by
  unfold SlowChargeFactors.formalProduct
  have hy1' := hy1
  rw [Metric.mem_ball, dist_zero_right] at hy1'
  have hG : 0 ≤ Φ.gevrey := by linarith [Φ.one_le_gevrey]
  have hterm : ∀ k ∈ Finset.range (jq + 1),
      ‖Φ.outerFormal jQ k y.1 y.2 * Φ.innerFormal (jq - k) (y.1 0) y.2‖ ≤
        Φ.gevrey ^ (jQ + jq + 2) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) := by
    intro k hk
    have hkjq : k ≤ jq := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hz : y.1 ∈ Metric.ball (0 : Fin 5 → ℂ) Φ.formalRadius := by
      rw [Metric.mem_ball, dist_zero_right]; exact hy1'
    have hO := Φ.outerFormal_bound jQ k y.1 y.2 (by simpa using hz) hy2
    have hz0 : ‖y.1 0‖ < Φ.formalRadius := lt_of_le_of_lt (norm_le_pi_norm y.1 0) hy1'
    have hI := Φ.innerFormal_bound (jq - k) (y.1 0) y.2 hz0 hy2
    rw [norm_mul]
    have hprod : ‖Φ.outerFormal jQ k y.1 y.2‖ * ‖Φ.innerFormal (jq - k) (y.1 0) y.2‖ ≤
        Φ.gevrey ^ (jQ + k + 1) * (jQ.factorial : ℝ) * (k.factorial : ℝ) *
          (Φ.gevrey ^ (jq - k + 1) * ((jq - k).factorial : ℝ)) :=
      mul_le_mul hO hI (norm_nonneg _) (by positivity)
    have hexp : Φ.gevrey ^ (jQ + k + 1) * Φ.gevrey ^ (jq - k + 1) = Φ.gevrey ^ (jQ + jq + 2) := by
      rw [← pow_add]; congr 1; omega
    have hfac : (k.factorial : ℝ) * ((jq - k).factorial : ℝ) ≤ (jq.factorial : ℝ) := by
      have hdvd := Nat.factorial_mul_factorial_dvd_factorial hkjq
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) hdvd
    calc ‖Φ.outerFormal jQ k y.1 y.2‖ * ‖Φ.innerFormal (jq - k) (y.1 0) y.2‖
        ≤ Φ.gevrey ^ (jQ + k + 1) * (jQ.factorial : ℝ) * (k.factorial : ℝ) *
          (Φ.gevrey ^ (jq - k + 1) * ((jq - k).factorial : ℝ)) := hprod
      _ = (Φ.gevrey ^ (jQ + k + 1) * Φ.gevrey ^ (jq - k + 1)) *
          ((jQ.factorial : ℝ) * ((k.factorial : ℝ) * ((jq - k).factorial : ℝ))) := by ring
      _ ≤ Φ.gevrey ^ (jQ + jq + 2) * ((jQ.factorial : ℝ) * (jq.factorial : ℝ)) := by
          rw [hexp]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg _)
      _ = Φ.gevrey ^ (jQ + jq + 2) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) := by ring
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum hterm).trans ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  apply le_of_eq
  ring

/-- Re-indexing a sum over `jq < J` and `k ≤ jq` as a double sum over `k, m < J` with `k + m < J`. -/
private theorem sum_antidiagonal_reindex {M : Type*} [AddCommMonoid M] (J : ℕ) (f : ℕ → ℕ → M) :
    ∑ jq ∈ Finset.range J, ∑ k ∈ Finset.range (jq + 1), f k (jq - k) =
      ∑ k ∈ Finset.range J, ∑ m ∈ Finset.range J, (if k + m < J then f k m else 0) := by
  have inner : ∀ n ∈ Finset.range J, ∑ k ∈ Finset.range (n + 1), f k (n - k) =
      ∑ k ∈ Finset.range J, ∑ m ∈ Finset.range J, (if k + m = n then f k m else 0) := by
    intro n hn
    have hnJ : n < J := Finset.mem_range.mp hn
    have step : ∀ k ∈ Finset.range J,
        ∑ m ∈ Finset.range J, (if k + m = n then f k m else 0) =
          if k ≤ n then f k (n - k) else 0 := by
      intro k _
      by_cases hkn : k ≤ n
      · rw [if_pos hkn, Finset.sum_eq_single (n - k)]
        · rw [if_pos (by omega)]
        · intro m _ hm
          rw [if_neg (by omega)]
        · intro h
          exact absurd (Finset.mem_range.mpr (by omega)) h
      · rw [if_neg hkn, Finset.sum_eq_zero]
        intro m _
        rw [if_neg (by omega)]
    rw [Finset.sum_congr rfl step, ← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [Finset.sum_congr rfl inner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]


/-- The sup-norm of the five-vector `(u 0, u 1, ζ 0, ζ 1, ζ 2)` is below `R` when all entries are. -/
private theorem norm_slice_vec_lt {R : ℝ} (hR : 0 < R) (u : Fin 2 → ℂ) (ζ : Fin 3 → ℂ)
    (hu : ∀ t, ‖u t‖ < R) (hζ : ∀ t, ‖ζ t‖ < R) :
    ‖(![u 0, u 1, ζ 0, ζ 1, ζ 2] : Fin 5 → ℂ)‖ < R := by
  rw [pi_norm_lt_iff hR]
  intro t
  fin_cases t
  · simpa using hu 0
  · simpa using hu 1
  · simpa using hζ 0
  · simpa using hζ 1
  · simpa using hζ 2

/-- The outer formal coefficient, with the clock arguments fixed, is analytic in the profile ratios. -/
private theorem outerFormal_slice_analyticAt {d : ℕ} {r θ₀ s₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool} {F : ℂ → ℂ → ComplexSpace a → ℂ}
    (Φ : SlowChargeFactors d r θ₀ s₀ α₀ room upper F) (jQ k : ℕ) (ζ' : Fin 3 → ℂ)
    {y : (Fin 2 → ℂ) × ComplexSpace a} (hy1 : ∀ t, ‖y.1 t‖ < Φ.formalRadius)
    (hζ : ∀ t, ‖ζ' t‖ < Φ.formalRadius) (hy2 : y.2 ∈ room) :
    AnalyticAt ℂ (fun y : (Fin 2 → ℂ) × ComplexSpace a =>
      Φ.outerFormal jQ k ![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] y.2) y := by
  have hR : 0 < Φ.formalRadius := lt_of_le_of_lt (norm_nonneg _) (hy1 0)
  have hball : (![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] : Fin 5 → ℂ) ∈ Metric.ball 0 Φ.formalRadius := by
    rw [Metric.mem_ball, dist_zero_right]
    exact norm_slice_vec_lt hR y.1 ζ' hy1 hζ
  have hO : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a => Φ.outerFormal jQ k p.1 p.2)
      ((![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] : Fin 5 → ℂ), y.2) :=
    Φ.outerFormal_analytic jQ k _ ⟨hball, hy2⟩
  exact AnalyticAt.comp (f := fun y : (Fin 2 → ℂ) × ComplexSpace a =>
    ((![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] : Fin 5 → ℂ), y.2)) (x := y) hO
    (analyticAt_slice_vec ζ' y)

/-- The outer formal coefficient is bounded by its Gevrey bound on the slice polydisc. -/
private theorem outerFormal_slice_norm_le {d : ℕ} {r θ₀ s₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool} {F : ℂ → ℂ → ComplexSpace a → ℂ}
    (Φ : SlowChargeFactors d r θ₀ s₀ α₀ room upper F) (jQ k : ℕ) (ζ' : Fin 3 → ℂ)
    (y : (Fin 2 → ℂ) × ComplexSpace a)
    (hy1 : ∀ t, ‖y.1 t‖ < Φ.formalRadius) (hζ : ∀ t, ‖ζ' t‖ < Φ.formalRadius)
    (hy2 : y.2 ∈ room) :
    ‖Φ.outerFormal jQ k ![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] y.2‖ ≤
      Φ.gevrey ^ (jQ + k + 1) * (jQ.factorial : ℝ) * (k.factorial : ℝ) := by
  have hR : 0 < Φ.formalRadius := lt_of_le_of_lt (norm_nonneg _) (hy1 0)
  have hball : (![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] : Fin 5 → ℂ) ∈ Metric.ball 0 Φ.formalRadius := by
    rw [Metric.mem_ball, dist_zero_right]
    exact norm_slice_vec_lt hR y.1 ζ' hy1 hζ
  exact Φ.outerFormal_bound jQ k _ y.2 hball hy2

/-- The inner formal coefficient, as a function of the profile ratio and the bounded arguments, is
analytic where the ratio lies in the disc of radius `formalRadius`. -/
private theorem innerFormal_slice_analyticAt {d : ℕ} {r θ₀ s₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool} {F : ℂ → ℂ → ComplexSpace a → ℂ}
    (Φ : SlowChargeFactors d r θ₀ s₀ α₀ room upper F) (m : ℕ)
    {y : (Fin 2 → ℂ) × ComplexSpace a} (hy1 : ‖y.1 0‖ < Φ.formalRadius) (hy2 : y.2 ∈ room) :
    AnalyticAt ℂ (fun y : (Fin 2 → ℂ) × ComplexSpace a => Φ.innerFormal m (y.1 0) y.2) y := by
  have hfst0 : AnalyticAt ℂ (fun p : (Fin 2 → ℂ) × ComplexSpace a => p.1 0) y :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).analyticAt y.1).comp
      analyticAt_fst
  have hmap : AnalyticAt ℂ (fun p : (Fin 2 → ℂ) × ComplexSpace a => (p.1 0, p.2)) y :=
    hfst0.prod analyticAt_snd
  have hz : y.1 0 ∈ Metric.ball (0 : ℂ) Φ.formalRadius := by
    rw [Metric.mem_ball, dist_zero_right]; exact hy1
  have hIg : AnalyticAt ℂ (fun p : ℂ × ComplexSpace a => Φ.innerFormal m p.1 p.2)
      (y.1 0, y.2) := Φ.innerFormal_analytic m (y.1 0, y.2) ⟨hz, hy2⟩
  exact AnalyticAt.comp (f := fun p : (Fin 2 → ℂ) × ComplexSpace a => (p.1 0, p.2)) (x := y) hIg hmap

/-- The outer coefficient of the charge, with the profile ratios and bounded arguments as variables, is
analytic on the inner room and the small polydisc. -/
private theorem outerSlice_analyticAt {d : ℕ} {r θ₀ s₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool} {F : ℂ → ℂ → ComplexSpace a → ℂ}
    (Φ : SlowChargeFactors d r θ₀ s₀ α₀ room upper F) (jQ : ℕ) (q : ℂ) (ζ' : Fin 3 → ℂ)
    (hq : q ∈ additiveInnerRoom θ₀ α₀ upper) (hζ : ζ' ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * r))
    {y : (Fin 2 → ℂ) × ComplexSpace a} (hy1 : ∀ t, ‖y.1 t‖ < 2 * r) (hy2 : y.2 ∈ room) :
    AnalyticAt ℂ (fun y : (Fin 2 → ℂ) × ComplexSpace a =>
      Φ.outer jQ q ![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] y.2) y := by
  have hr : 0 < 2 * r := lt_of_le_of_lt (norm_nonneg _) (hy1 0)
  have hζ' : ∀ t, ‖ζ' t‖ < 2 * r := by
    intro t
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr] at hζ
    exact hζ t
  have hball : (![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] : Fin 5 → ℂ) ∈ Metric.ball 0 (2 * r) := by
    rw [Metric.mem_ball, dist_zero_right]
    exact norm_slice_vec_lt hr y.1 ζ' hy1 hζ'
  have hO : AnalyticAt ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => Φ.outer jQ p.1 p.2.1 p.2.2)
      (q, (![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] : Fin 5 → ℂ), y.2) :=
    Φ.outer_analytic jQ _ ⟨hq, hball, hy2⟩
  exact AnalyticAt.comp (f := fun y : (Fin 2 → ℂ) × ComplexSpace a =>
    (q, (![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] : Fin 5 → ℂ), y.2)) (x := y) hO
    (analyticAt_const.prod (analyticAt_slice_vec ζ' y))


/-- Product of two truncated sums in the variable `x`, regrouped by the total power. -/
private theorem sum_mul_sum_regroup (n J : ℕ) (x : ℂ) (coO bI : ℕ → ℕ → ℂ) :
    ∑ i ∈ Finset.range (n + 1), (∑ k ∈ Finset.range J, coO k i * x ^ k) *
        (∑ m ∈ Finset.range J, bI m (n - i) * x ^ m) =
      ∑ k ∈ Finset.range J, ∑ m ∈ Finset.range J, x ^ (k + m) *
        ∑ i ∈ Finset.range (n + 1), coO k i * bI m (n - i) := by
  calc ∑ i ∈ Finset.range (n + 1), (∑ k ∈ Finset.range J, coO k i * x ^ k) *
        (∑ m ∈ Finset.range J, bI m (n - i) * x ^ m)
      = ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range J, ∑ m ∈ Finset.range J,
          (coO k i * x ^ k) * (bI m (n - i) * x ^ m) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ k ∈ Finset.range J, ∑ i ∈ Finset.range (n + 1), ∑ m ∈ Finset.range J,
          (coO k i * x ^ k) * (bI m (n - i) * x ^ m) := Finset.sum_comm
    _ = ∑ k ∈ Finset.range J, ∑ m ∈ Finset.range J, ∑ i ∈ Finset.range (n + 1),
          (coO k i * x ^ k) * (bI m (n - i) * x ^ m) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k ∈ Finset.range J, ∑ m ∈ Finset.range J, x ^ (k + m) *
          ∑ i ∈ Finset.range (n + 1), coO k i * bI m (n - i) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_add]
        ring

/-- Algebraic decomposition of the difference between the infinite-anchor coefficient and the
truncated charge series into a cross term and two error terms. -/
private theorem infinite_decomposition (n J : ℕ) (x : ℂ) (coO : ℕ → ℕ → ℂ) (coOut : ℕ → ℂ)
    (bI : ℕ → ℕ → ℂ) (B : ℕ → ℂ) :
    ∑ i ∈ Finset.range (n + 1), coOut i * B (n - i) -
        ∑ jq ∈ Finset.range J, (∑ k ∈ Finset.range (jq + 1),
          ∑ i ∈ Finset.range (n + 1), coO k i * bI (jq - k) (n - i)) * x ^ jq =
      (∑ k ∈ Finset.range J, ∑ m ∈ Finset.range J, (if J ≤ k + m then x ^ (k + m) *
          ∑ i ∈ Finset.range (n + 1), coO k i * bI m (n - i) else 0)) +
      ∑ i ∈ Finset.range (n + 1), (∑ k ∈ Finset.range J, coO k i * x ^ k) *
        (B (n - i) - ∑ m ∈ Finset.range J, bI m (n - i) * x ^ m) +
      ∑ i ∈ Finset.range (n + 1), (coOut i - ∑ k ∈ Finset.range J, coO k i * x ^ k) * B (n - i) := by
  -- the truncated charge series, regrouped by the total power
  have hR : ∑ jq ∈ Finset.range J, (∑ k ∈ Finset.range (jq + 1),
      ∑ i ∈ Finset.range (n + 1), coO k i * bI (jq - k) (n - i)) * x ^ jq =
      ∑ k ∈ Finset.range J, ∑ m ∈ Finset.range J, (if k + m < J then x ^ (k + m) *
          ∑ i ∈ Finset.range (n + 1), coO k i * bI m (n - i) else 0) := by
    rw [← sum_antidiagonal_reindex J (fun k m => x ^ (k + m) *
      ∑ i ∈ Finset.range (n + 1), coO k i * bI m (n - i))]
    refine Finset.sum_congr rfl fun jq hjq => ?_
    have hjq' : ∀ k ∈ Finset.range (jq + 1), x ^ (k + (jq - k)) = x ^ jq := by
      intro k hk
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      congr 1
      omega
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← hjq' k hk]
    ring
  rw [hR]
  have hsplit : ∑ i ∈ Finset.range (n + 1), coOut i * B (n - i) =
      ∑ i ∈ Finset.range (n + 1), (∑ k ∈ Finset.range J, coO k i * x ^ k) *
        (B (n - i) - ∑ m ∈ Finset.range J, bI m (n - i) * x ^ m) +
      ∑ i ∈ Finset.range (n + 1), (∑ k ∈ Finset.range J, coO k i * x ^ k) *
        ∑ m ∈ Finset.range J, bI m (n - i) * x ^ m +
      ∑ i ∈ Finset.range (n + 1), (coOut i - ∑ k ∈ Finset.range J, coO k i * x ^ k) * B (n - i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsplit, sum_mul_sum_regroup n J x coO bI]
  have hcross : ∀ k ∈ Finset.range J, ∀ m ∈ Finset.range J,
      x ^ (k + m) * (∑ i ∈ Finset.range (n + 1), coO k i * bI m (n - i)) =
        (if k + m < J then x ^ (k + m) * ∑ i ∈ Finset.range (n + 1), coO k i * bI m (n - i) else 0) +
        (if J ≤ k + m then x ^ (k + m) * ∑ i ∈ Finset.range (n + 1), coO k i * bI m (n - i) else 0) := by
    intro k _ m _
    by_cases h : k + m < J
    · rw [if_pos h, if_neg (by omega), add_zero]
    · rw [if_neg h, if_pos (by omega), zero_add]
  rw [Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun m hm => hcross k hk m hm]
  simp only [Finset.sum_add_distrib]
  ring


/-- The inner formal coefficient is analytic in the ratio on the whole disc of radius `formalRadius`. -/
private theorem innerFormal_analyticOn {d : ℕ} {r θ₀ s₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool} {F : ℂ → ℂ → ComplexSpace a → ℂ}
    (Φ : SlowChargeFactors d r θ₀ s₀ α₀ room upper F) (m : ℕ) (w : ComplexSpace a) (hw : w ∈ room) :
    AnalyticOnNhd ℂ (fun z : ℂ => Φ.innerFormal m z w) (Metric.ball 0 Φ.formalRadius) := by
  intro z hz
  have hIg : AnalyticAt ℂ (fun p : ℂ × ComplexSpace a => Φ.innerFormal m p.1 p.2) (z, w) :=
    Φ.innerFormal_analytic m (z, w) ⟨hz, hw⟩
  exact AnalyticAt.comp (f := fun z : ℂ => (z, w)) (x := z) hIg
    (analyticAt_id.prod analyticAt_const)

/-- Cauchy bound of the coefficient of an outer formal coefficient at a multi-index. -/
private theorem outerFormal_coeff_bound {d : ℕ} {r θ₀ s₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool} {F : ℂ → ℂ → ComplexSpace a → ℂ}
    (Φ : SlowChargeFactors d r θ₀ s₀ α₀ room upper F) (hr : 0 < r) (hR : 2 * r < Φ.formalRadius)
    (jQ k : ℕ) (ζ' : Fin 3 → ℂ) (hζ : ∀ t, ‖ζ' t‖ < 2 * r) (w : ComplexSpace a) (hw : w ∈ room)
    (i j : ℕ) :
    ‖smallTaylorCoeff (fun y : (Fin 2 → ℂ) × ComplexSpace a =>
        Φ.outerFormal jQ k ![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] y.2) (0, w) ![i, j]‖ ≤
      Φ.gevrey ^ (jQ + k + 1) * (jQ.factorial : ℝ) * (k.factorial : ℝ) / r ^ (i + j) := by
  have hζF : ∀ t, ‖ζ' t‖ < Φ.formalRadius := fun t => lt_trans (hζ t) (by linarith)
  have h := Hilbert16.OneRateLayers.smallTaylorCoeff_norm_le_polydisc
    (c := ((0 : Fin 2 → ℂ), w)) (ρ := r)
    (M := Φ.gevrey ^ (jQ + k + 1) * (jQ.factorial : ℝ) * (k.factorial : ℝ)) hr
    (fun y hy hyb => by
      have hy1 : ∀ t, ‖y.1 t‖ < Φ.formalRadius := by
        intro t
        have := hyb t
        simp only [Prod.fst, Pi.zero_apply, sub_zero] at this
        exact lt_of_le_of_lt this (by linarith)
      have hy2 : y.2 ∈ room := by rw [hy]; exact hw
      exact ⟨outerFormal_slice_analyticAt Φ jQ k ζ' hy1 hζF hy2,
        outerFormal_slice_norm_le Φ jQ k ζ' y hy1 hζF hy2⟩) ![i, j]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h
  exact h

/-- Cauchy bound of the coefficient of the product of an outer formal coefficient with an inner formal
coefficient, at the multi-index `α` of the slice. -/
private theorem product_coeff_bound {d : ℕ} {r θ₀ s₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool} {F : ℂ → ℂ → ComplexSpace a → ℂ}
    (Φ : SlowChargeFactors d r θ₀ s₀ α₀ room upper F) (hr : 0 < r) (hR : 2 * r < Φ.formalRadius)
    (jQ k m : ℕ) (ζ' : Fin 3 → ℂ) (hζ : ∀ t, ‖ζ' t‖ < 2 * r) (w : ComplexSpace a) (hw : w ∈ room)
    (α : Fin 2 → ℕ) :
    ‖smallTaylorCoeff (fun y : (Fin 2 → ℂ) × ComplexSpace a =>
        Φ.outerFormal jQ k ![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] y.2 * Φ.innerFormal m (y.1 0) y.2) (0, w) α‖ ≤
      Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * Φ.gevrey / r ^ (α 0 + α 1) *
        (Φ.gevrey ^ (k + m) * (k.factorial : ℝ) * (m.factorial : ℝ)) := by
  have hζF : ∀ t, ‖ζ' t‖ < Φ.formalRadius := fun t => lt_trans (hζ t) (by linarith)
  have hG0 : 0 ≤ Φ.gevrey := by linarith [Φ.one_le_gevrey]
  have h := Hilbert16.OneRateLayers.smallTaylorCoeff_norm_le_polydisc
    (c := ((0 : Fin 2 → ℂ), w)) (ρ := r)
    (M := (Φ.gevrey ^ (jQ + k + 1) * (jQ.factorial : ℝ) * (k.factorial : ℝ)) *
      (Φ.gevrey ^ (m + 1) * (m.factorial : ℝ))) hr
    (fun y hy hyb => by
      have hy1 : ∀ t, ‖y.1 t‖ < Φ.formalRadius := by
        intro t
        have := hyb t
        simp only [Prod.fst, Pi.zero_apply, sub_zero] at this
        exact lt_of_le_of_lt this (by linarith)
      have hy2 : y.2 ∈ room := by rw [hy]; exact hw
      have hz0 : ‖y.1 0‖ < Φ.formalRadius := hy1 0
      have hO := outerFormal_slice_analyticAt Φ jQ k ζ' hy1 hζF hy2
      have hI := innerFormal_slice_analyticAt Φ m hz0 hy2
      refine ⟨hO.mul hI, ?_⟩
      rw [Pi.mul_apply, norm_mul]
      exact mul_le_mul (outerFormal_slice_norm_le Φ jQ k ζ' y hy1 hζF hy2)
        (by simpa using Φ.innerFormal_bound m (y.1 0) y.2 hz0 hy2) (norm_nonneg _)
        (mul_nonneg (mul_nonneg (pow_nonneg hG0 _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))) α
  have hsum : ∑ t, α t = α 0 + α 1 := by simp [Fin.sum_univ_two]
  rw [hsum] at h
  refine h.trans (le_of_eq ?_)
  ring


/-- The outer formal coefficient as a function of the profile ratios, with the bounded arguments
`y.2` and the clock arguments `ζ'` fixed. -/
private def oSlice {d : ℕ} {r θ₀ s₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    {F : ℂ → ℂ → ComplexSpace a → ℂ} (Φ : SlowChargeFactors d r θ₀ s₀ α₀ room upper F) (jQ k : ℕ)
    (ζ' : Fin 3 → ℂ) : (Fin 2 → ℂ) × ComplexSpace a → ℂ :=
  fun y => Φ.outerFormal jQ k ![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] y.2

/-- The inner formal coefficient as a function of the profile ratio and the bounded arguments. -/
private def iSlice {d : ℕ} {r θ₀ s₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    {F : ℂ → ℂ → ComplexSpace a → ℂ} (Φ : SlowChargeFactors d r θ₀ s₀ α₀ room upper F) (m : ℕ) :
    (Fin 2 → ℂ) × ComplexSpace a → ℂ :=
  fun y => Φ.innerFormal m (y.1 0) y.2

/-- Among finitely many positive numbers there is a positive common lower bound. -/
private theorem exists_pos_le_all {ι : Type*} [DecidableEq ι] (s : Finset ι) (P : ι → ℝ)
    (hP : ∀ i ∈ s, 0 < P i) : ∃ p : ℝ, 0 < p ∧ ∀ i ∈ s, p ≤ P i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert i s hi ih =>
    obtain ⟨p, hp, hpl⟩ := ih (fun j hj => hP j (Finset.mem_insert_of_mem hj))
    refine ⟨min p (P i), lt_min hp (hP i (Finset.mem_insert_self _ _)), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hpl j hj')

/-- `(1/2)^J` is bounded by an exponential in `p ‖q‖` as soon as `J ≥ p ‖q‖ / 2`. -/
private theorem half_pow_le_exp (p x : ℝ) (J : ℕ) (hx : 0 ≤ x) (hJ : p * x ≤ 2 * (J : ℝ)) :
    (1 / 2 : ℝ) ^ J ≤ Real.exp (-(p * Real.log 2 / 2 * x)) := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : (1 / 2 : ℝ) ^ J = Real.exp (-((J : ℝ) * Real.log 2)) := by
    rw [one_div, inv_pow, ← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ J), Real.log_pow,
      Real.exp_neg]
  rw [h1]
  apply Real.exp_le_exp.mpr
  nlinarith


/-- Taylor coefficients commute with a constant factor on the right. -/
private theorem smallTaylorCoeff_mul_const_small {p n : ℕ} {f : (Fin p → ℂ) × ComplexSpace n → ℂ}
    {c : (Fin p → ℂ) × ComplexSpace n} {ρ : ℝ} (hρ : 0 < ρ) (s : ℂ)
    (hf : ∀ y, y.2 = c.2 → (∀ t, ‖y.1 t - c.1 t‖ ≤ ρ) → AnalyticAt ℂ f y) (β : Fin p → ℕ) :
    smallTaylorCoeff (fun y => f y * s) c β = smallTaylorCoeff f c β * s := by
  have hfun : (fun y => f y * s) = (fun y => s * f y) := by
    funext y
    ring
  rw [hfun, smallTaylorCoeff_const_mul_small hρ s hf β]
  ring

/-- Splitting the outer coefficient into its truncated formal expansion and a remainder. -/
private theorem outer_coeff_split {d : ℕ} {r θ₀ s₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} {F : ℂ → ℂ → ComplexSpace a → ℂ}
    (Φ : SlowChargeFactors d r θ₀ s₀ α₀ room upper F) (hr : 0 < r)
    (jQ : ℕ) (q : ℂ) (ζ' : Fin 3 → ℂ) (w : ComplexSpace a) (hw : w ∈ room)
    (hq : q ∈ additiveInnerRoom θ₀ α₀ upper) (hζ : ζ' ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * r))
    (J i j : ℕ) :
    smallTaylorCoeff (Φ.outerSlice jQ q ζ') (0, w) ![i, j] =
      smallTaylorCoeff (fun y : (Fin 2 → ℂ) × ComplexSpace a =>
          Φ.outer jQ q ![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] y.2 -
            ∑ k ∈ Finset.range J, Φ.outerFormal jQ k ![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] y.2 * q⁻¹ ^ k)
        (0, w) ![i, j] +
      ∑ k ∈ Finset.range J, smallTaylorCoeff (oSlice Φ jQ k ζ') (0, w) ![i, j] * q⁻¹ ^ k := by
  have hR : 0 < 2 * r := by linarith
  have hζ2 : ∀ t, ‖ζ' t‖ < 2 * r := by
    intro t
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hR] at hζ
    exact hζ t
  have hR' : 2 * r < Φ.formalRadius := by linarith [Φ.formalRadius_gt]
  have hζF : ∀ t, ‖ζ' t‖ < Φ.formalRadius := fun t => (hζ2 t).trans (by linarith)
  -- analyticity on the polydisc of radius `r`
  have hpoly : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, (∀ t, ‖y.1 t - (0 : Fin 2 → ℂ) t‖ ≤ r) →
      ∀ t, ‖y.1 t‖ < 2 * r := by
    intro y hy t
    have := hy t
    simp only [Pi.zero_apply, sub_zero] at this
    linarith
  have hOan : ∀ k, ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w →
      (∀ t, ‖y.1 t - ((0 : Fin 2 → ℂ), w).1 t‖ ≤ r) → AnalyticAt ℂ (oSlice Φ jQ k ζ') y := by
    intro k y hy hyb
    have hy1 : ∀ t, ‖y.1 t‖ < Φ.formalRadius := fun t => (hpoly y hyb t).trans (by linarith)
    have hy2 : y.2 ∈ room := by rw [hy]; exact hw
    exact outerFormal_slice_analyticAt Φ jQ k ζ' hy1 hζF hy2
  have hTan : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w →
      (∀ t, ‖y.1 t - ((0 : Fin 2 → ℂ), w).1 t‖ ≤ r) →
      AnalyticAt ℂ (fun y : (Fin 2 → ℂ) × ComplexSpace a =>
        ∑ k ∈ Finset.range J, Φ.outerFormal jQ k ![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] y.2 * q⁻¹ ^ k) y := by
    intro y hy hyb
    refine Finset.analyticAt_fun_sum _ fun k _ => ?_
    exact (hOan k y hy hyb).mul analyticAt_const
  have hOutan : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w →
      (∀ t, ‖y.1 t - ((0 : Fin 2 → ℂ), w).1 t‖ ≤ r) →
      AnalyticAt ℂ (fun y : (Fin 2 → ℂ) × ComplexSpace a =>
        Φ.outer jQ q ![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] y.2) y := by
    intro y hy hyb
    have hy1 : ∀ t, ‖y.1 t‖ < 2 * r := hpoly y hyb
    have hy2 : y.2 ∈ room := by rw [hy]; exact hw
    exact outerSlice_analyticAt Φ jQ q ζ' hq hζ hy1 hy2
  have hEan : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w →
      (∀ t, ‖y.1 t - ((0 : Fin 2 → ℂ), w).1 t‖ ≤ r) →
      AnalyticAt ℂ (fun y : (Fin 2 → ℂ) × ComplexSpace a =>
        Φ.outer jQ q ![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] y.2 -
          ∑ k ∈ Finset.range J, Φ.outerFormal jQ k ![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] y.2 * q⁻¹ ^ k) y :=
    fun y hy hyb => (hOutan y hy hyb).sub (hTan y hy hyb)
  have hsplit : (Φ.outerSlice jQ q ζ') = fun y : (Fin 2 → ℂ) × ComplexSpace a =>
      (Φ.outer jQ q ![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] y.2 -
          ∑ k ∈ Finset.range J, Φ.outerFormal jQ k ![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] y.2 * q⁻¹ ^ k) +
        ∑ k ∈ Finset.range J, Φ.outerFormal jQ k ![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] y.2 * q⁻¹ ^ k := by
    funext y
    simp only [SlowChargeFactors.outerSlice]
    ring
  have hT : smallTaylorCoeff (fun y : (Fin 2 → ℂ) × ComplexSpace a =>
      ∑ k ∈ Finset.range J, Φ.outerFormal jQ k ![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] y.2 * q⁻¹ ^ k)
      (0, w) ![i, j] =
      ∑ k ∈ Finset.range J, smallTaylorCoeff (oSlice Φ jQ k ζ') (0, w) ![i, j] * q⁻¹ ^ k := by
    refine (smallTaylorCoeff_sum_small (f := fun k y => oSlice Φ jQ k ζ' y * q⁻¹ ^ k)
      (Finset.range J) hr (fun k _ y hy hyb => (hOan k y hy hyb).mul analyticAt_const) _).trans ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    exact smallTaylorCoeff_mul_const_small hr _ (fun y hy hyb => hOan k y hy hyb) _
  rw [hsplit, smallTaylorCoeff_add_small hr (fun y hy hyb => hEan y hy hyb)
    (fun y hy hyb => hTan y hy hyb), hT]


/-- The Taylor coefficient of an outer slice times an inner slice is the Leibniz convolution. -/
private theorem product_coeff_leibniz {d : ℕ} {r θ₀ s₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} {F : ℂ → ℂ → ComplexSpace a → ℂ}
    (Φ : SlowChargeFactors d r θ₀ s₀ α₀ room upper F) (hr : 0 < r) (hR : r < Φ.formalRadius)
    (jQ k m : ℕ) (ζ' : Fin 3 → ℂ) (hζF : ∀ t, ‖ζ' t‖ < Φ.formalRadius)
    (w : ComplexSpace a) (hw : w ∈ room) (α : Fin 2 → ℕ) :
    smallTaylorCoeff (fun y : (Fin 2 → ℂ) × ComplexSpace a => oSlice Φ jQ k ζ' y * iSlice Φ m y)
        (0, w) α =
      ∑ i ∈ Finset.range (α 0 + 1), smallTaylorCoeff (oSlice Φ jQ k ζ') (0, w) ![i, α 1] *
        oneVarCoeff (fun z => Φ.innerFormal m z w) (α 0 - i) := by
  have hyr : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, (∀ t, ‖y.1 t - (0 : Fin 2 → ℂ) t‖ ≤ r) →
      ∀ t, ‖y.1 t‖ < Φ.formalRadius := by
    intro y hy t
    have := hy t
    simp only [Pi.zero_apply, sub_zero] at this
    exact lt_of_le_of_lt this hR
  refine smallTaylorCoeff_mul_one (ρ := r) (R := Φ.formalRadius)
    (M := Φ.gevrey ^ (jQ + k + 1) * (jQ.factorial : ℝ) * (k.factorial : ℝ))
    (w := w) (O := oSlice Φ jQ k ζ') (f := fun y : (Fin 2 → ℂ) × ComplexSpace a =>
      oSlice Φ jQ k ζ' y * iSlice Φ m y) (g := fun z => Φ.innerFormal m z w) hr hR ?_ ?_
    (innerFormal_analyticOn Φ m w hw) ?_ α
  · intro y hy hyb
    have hy1 := hyr y hyb
    have hy2 : y.2 ∈ room := by rw [hy]; exact hw
    exact ⟨outerFormal_slice_analyticAt Φ jQ k ζ' hy1 hζF hy2,
      outerFormal_slice_norm_le Φ jQ k ζ' y hy1 hζF hy2⟩
  · intro y hy hyb
    have hy1 := hyr y hyb
    have hy2 : y.2 ∈ room := by rw [hy]; exact hw
    exact (outerFormal_slice_analyticAt Φ jQ k ζ' hy1 hζF hy2).mul
      (innerFormal_slice_analyticAt Φ m (hy1 0) hy2)
  · intro y hy
    show oSlice Φ jQ k ζ' y * iSlice Φ m y = oSlice Φ jQ k ζ' y * Φ.innerFormal m (y.1 0) w
    rw [iSlice, hy]

/-- The charge series at order `jq` is the sum of the Leibniz coefficients of the products of the
outer and inner formal coefficients. -/
private theorem charge_eq_sum {d : ℕ} {r θ₀ s₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} {F : ℂ → ℂ → ComplexSpace a → ℂ}
    (Φ : SlowChargeFactors d r θ₀ s₀ α₀ room upper F) (hr : 0 < r)
    (hR : 2 * r < Φ.formalRadius) (jQ jq : ℕ) (ζ' : Fin 3 → ℂ)
    (hζ : ζ' ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * r)) (w : ComplexSpace a) (hw : w ∈ room)
    (α : Fin 2 → ℕ) :
    chargeSeries (fun κ' => Φ.formalCoeff jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ' =
      ∑ k ∈ Finset.range (jq + 1),
        smallTaylorCoeff (fun y : (Fin 2 → ℂ) × ComplexSpace a =>
          oSlice Φ jQ k ζ' y * iSlice Φ (jq - k) y) (0, w) α := by
  have hζ2 : ∀ t, ‖ζ' t‖ < 2 * r := by
    intro t
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by linarith)] at hζ
    exact hζ t
  have hζF : ∀ t, ‖ζ' t‖ < Φ.formalRadius := fun t => (hζ2 t).trans (by linarith)
  set ρT : ℝ := (2 * r + Φ.formalRadius) / 2 with hρT
  have hρT0 : 0 < ρT := by rw [hρT]; linarith
  have hρTR : ρT < Φ.formalRadius := by rw [hρT]; linarith
  have hζT : ∀ t, ‖ζ' t‖ < ρT := fun t => by
    have := hζ2 t
    rw [hρT]
    linarith
  have hF : ∀ y : (Fin 5 → ℂ) × ComplexSpace a, y.2 = w →
      (∀ t, ‖y.1 t - (0 : Fin 5 → ℂ) t‖ ≤ ρT) →
      AnalyticAt ℂ (Φ.formalProduct jQ jq) y ∧
        ‖Φ.formalProduct jQ jq y‖ ≤
          ((jq : ℝ) + 1) * Φ.gevrey ^ (jQ + jq + 2) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) := by
    intro y hy hyb
    have hy1 : y.1 ∈ Metric.ball (0 : Fin 5 → ℂ) Φ.formalRadius := by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by linarith)]
      intro t
      have := hyb t
      simp only [Pi.zero_apply, sub_zero] at this
      exact lt_of_le_of_lt this hρTR
    have hy2 : y.2 ∈ room := by rw [hy]; exact hw
    exact ⟨formalProduct_analyticAt Φ jQ jq hy1 hy2, formalProduct_norm_le Φ jQ jq hy1 hy2⟩
  have key := smallTaylorCoeff_slice_eq_chargeSeries (F5 := Φ.formalProduct jQ jq) (ρ := ρT)
    (M := ((jq : ℝ) + 1) * Φ.gevrey ^ (jQ + jq + 2) * (jQ.factorial : ℝ) * (jq.factorial : ℝ))
    hρT0 hF ζ' hζT α
  have key' : chargeSeries (fun κ' => Φ.formalCoeff jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ' =
      smallTaylorCoeff (fun y : (Fin 2 → ℂ) × ComplexSpace a =>
        Φ.formalProduct jQ jq (![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2], y.2)) (0, w) α := key.symm
  rw [key']
  have hfun : (fun y : (Fin 2 → ℂ) × ComplexSpace a =>
      Φ.formalProduct jQ jq (![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2], y.2)) =
      fun y => ∑ k ∈ Finset.range (jq + 1), oSlice Φ jQ k ζ' y * iSlice Φ (jq - k) y := rfl
  rw [hfun]
  refine smallTaylorCoeff_sum_small (f := fun k y => oSlice Φ jQ k ζ' y * iSlice Φ (jq - k) y)
    (Finset.range (jq + 1)) hr ?_ α
  intro k _ y hy hyb
  have hy1 : ∀ t, ‖y.1 t‖ < Φ.formalRadius := by
    intro t
    have := hyb t
    simp only [Pi.zero_apply, sub_zero] at this
    exact lt_of_le_of_lt this (by linarith)
  have hy2 : y.2 ∈ room := by rw [hy]; exact hw
  exact (outerFormal_slice_analyticAt Φ jQ k ζ' hy1 hζF hy2).mul
    (innerFormal_slice_analyticAt Φ (jq - k) (hy1 0) hy2)


/-- The outer remainder (the outer coefficient minus its truncated formal expansion) has Taylor
coefficients bounded by its sup-norm on the polydisc of radius `r`, divided by `r^{|β|}`. -/
private theorem outer_remainder_coeff_bound {d : ℕ} {r θ₀ s₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool} {F : ℂ → ℂ → ComplexSpace a → ℂ}
    (Φ : SlowChargeFactors d r θ₀ s₀ α₀ room upper F) (hr : 0 < r)
    (jQ : ℕ) (q : ℂ) (ζ' : Fin 3 → ℂ) (w : ComplexSpace a) (hw : w ∈ room)
    (hq : q ∈ additiveInnerRoom θ₀ α₀ upper) (hζ : ζ' ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * r))
    (J : ℕ) (M : ℝ)
    (hEb : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w →
      (∀ t, ‖y.1 t - (0 : Fin 2 → ℂ) t‖ ≤ r) →
      ‖Φ.outer jQ q ![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] y.2 -
          ∑ k ∈ Finset.range J, Φ.outerFormal jQ k ![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] y.2 * q⁻¹ ^ k‖ ≤ M)
    (i j : ℕ) :
    ‖smallTaylorCoeff (fun y : (Fin 2 → ℂ) × ComplexSpace a =>
        Φ.outer jQ q ![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] y.2 -
          ∑ k ∈ Finset.range J, Φ.outerFormal jQ k ![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] y.2 * q⁻¹ ^ k)
        (0, w) ![i, j]‖ ≤ M / r ^ (i + j) := by
  have hR : 0 < 2 * r := by linarith
  have hζ2 : ∀ t, ‖ζ' t‖ < 2 * r := by
    intro t
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hR] at hζ
    exact hζ t
  have hR' : 2 * r < Φ.formalRadius := by linarith [Φ.formalRadius_gt]
  have hζF : ∀ t, ‖ζ' t‖ < Φ.formalRadius := fun t => (hζ2 t).trans (by linarith)
  have hpoly : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, (∀ t, ‖y.1 t - (0 : Fin 2 → ℂ) t‖ ≤ r) →
      ∀ t, ‖y.1 t‖ < 2 * r := by
    intro y hy t
    have := hy t
    simp only [Pi.zero_apply, sub_zero] at this
    linarith
  have hOan : ∀ k, ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w →
      (∀ t, ‖y.1 t - ((0 : Fin 2 → ℂ), w).1 t‖ ≤ r) → AnalyticAt ℂ (oSlice Φ jQ k ζ') y := by
    intro k y hy hyb
    have hy1 : ∀ t, ‖y.1 t‖ < Φ.formalRadius := fun t => (hpoly y hyb t).trans (by linarith)
    have hy2 : y.2 ∈ room := by rw [hy]; exact hw
    exact outerFormal_slice_analyticAt Φ jQ k ζ' hy1 hζF hy2
  have hTan : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w →
      (∀ t, ‖y.1 t - ((0 : Fin 2 → ℂ), w).1 t‖ ≤ r) →
      AnalyticAt ℂ (fun y : (Fin 2 → ℂ) × ComplexSpace a =>
        ∑ k ∈ Finset.range J, Φ.outerFormal jQ k ![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] y.2 * q⁻¹ ^ k) y := by
    intro y hy hyb
    refine Finset.analyticAt_fun_sum _ fun k _ => ?_
    exact (hOan k y hy hyb).mul analyticAt_const
  have hOutan : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w →
      (∀ t, ‖y.1 t - ((0 : Fin 2 → ℂ), w).1 t‖ ≤ r) →
      AnalyticAt ℂ (fun y : (Fin 2 → ℂ) × ComplexSpace a =>
        Φ.outer jQ q ![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] y.2) y := by
    intro y hy hyb
    have hy1 : ∀ t, ‖y.1 t‖ < 2 * r := hpoly y hyb
    have hy2 : y.2 ∈ room := by rw [hy]; exact hw
    exact outerSlice_analyticAt Φ jQ q ζ' hq hζ hy1 hy2
  have hEan : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w →
      (∀ t, ‖y.1 t - ((0 : Fin 2 → ℂ), w).1 t‖ ≤ r) →
      AnalyticAt ℂ (fun y : (Fin 2 → ℂ) × ComplexSpace a =>
        Φ.outer jQ q ![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] y.2 -
          ∑ k ∈ Finset.range J, Φ.outerFormal jQ k ![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] y.2 * q⁻¹ ^ k) y :=
    fun y hy hyb => (hOutan y hy hyb).sub (hTan y hy hyb)
  have h := Hilbert16.OneRateLayers.smallTaylorCoeff_norm_le_polydisc
    (c := ((0 : Fin 2 → ℂ), w)) (ρ := r) (M := M) hr
    (fun y hy hyb => ⟨hEan y hy hyb, hEb y hy hyb⟩) ![i, j]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h
  exact h



/-- The norm of a sum of three complex numbers is at most the sum of their norms. -/
private theorem norm_add_three_le (X Y Z : ℂ) : ‖X + Y + Z‖ ≤ ‖X‖ + ‖Y‖ + ‖Z‖ := by
  calc ‖X + Y + Z‖ ≤ ‖X + Y‖ + ‖Z‖ := norm_add_le _ _
    _ ≤ ‖X‖ + ‖Y‖ + ‖Z‖ := by linarith [norm_add_le X Y]

/-- The estimate for one fixed `jQ, q, ζ', w, J`, with explicit constants. -/
private theorem core_estimate {d : ℕ} {r θ₀ s₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} {F : ℂ → ℂ → ComplexSpace a → ℂ}
    (Φ : SlowChargeFactors d r θ₀ s₀ α₀ room upper F) (hr : 0 < r) (hθ₀ : 1 ≤ θ₀)
    (α : Fin 2 → ℕ) (p dO CO d0 C0 : ℝ) (hp : 0 < p) (hpG : p * Φ.gevrey ≤ 1 / 8)
    (hdO : 0 < dO) (hCO : 0 ≤ CO) (hd0 : 0 < d0) (hC0 : 0 ≤ C0)
    (CBB : ℕ → ℝ) (hCBB : ∀ β, 0 ≤ CBB β)
    (hOB : ∀ (j : ℕ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      q ∈ additiveInnerRoom θ₀ α₀ upper → ζ ∈ Metric.ball 0 (2 * r) → w ∈ room →
      ∀ J : ℕ, p * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ p * ‖q‖ →
        ‖Φ.outer j q ζ w - ∑ k ∈ Finset.range J, Φ.outerFormal j k ζ w * q⁻¹ ^ k‖ ≤
          CO * Φ.gevrey ^ (j + 1) * (j.factorial : ℝ) * Real.exp (-(dO * ‖q‖)))
    (hIB : ∀ β ∈ Finset.range (α 0 + 1), ∀ (q : ℂ) (w : ComplexSpace a),
      q ∈ additiveInnerRoom θ₀ α₀ upper → w ∈ room → ∀ J : ℕ,
        p * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ p * ‖q‖ →
        ‖Φ.innerInfinite β q w - ∑ k ∈ Finset.range J,
          (iteratedDeriv β (fun z => Φ.innerFormal k z w) 0 / (β.factorial : ℂ)) * q⁻¹ ^ k‖ ≤
            C0 * Real.exp (-(d0 * ‖q‖)))
    (hCB : ∀ β, ∀ (q : ℂ) (w : ComplexSpace a), q ∈ additiveInnerRoom θ₀ α₀ upper → w ∈ room →
      ‖Φ.innerInfinite β q w‖ ≤ CBB β)
    (jQ : ℕ) (q : ℂ) (ζ' : Fin 3 → ℂ) (w : ComplexSpace a) (hq : q ∈ additiveInnerRoom θ₀ α₀ upper)
    (hζ : ζ' ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * r)) (hw : w ∈ room) (J : ℕ)
    (hJ1 : p * ‖q‖ ≤ 2 * (J : ℝ)) (hJ2 : (J : ℝ) ≤ p * ‖q‖) (decay : ℝ)
    (hdecay : decay ≤ min dO (min d0 (p * Real.log 2 / 2))) :
    ‖Φ.infiniteCoeff jQ α q ζ' w - ∑ jq ∈ Finset.range J,
        chargeSeries (fun κ' => Φ.formalCoeff jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ' * q⁻¹ ^ jq‖ ≤
      Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(decay * ‖q‖)) *
        (2 * Φ.gevrey * (1 / r) ^ (α 0 + α 1) + ∑ i ∈ Finset.range (α 0 + 1),
          (2 * C0 * (1 / r) ^ (i + α 1) + CO * (1 / r) ^ (i + α 1) * CBB (α 0 - i))) := by
  have hG : 0 < Φ.gevrey := by linarith [Φ.one_le_gevrey]
  have hG0 : 0 ≤ Φ.gevrey := hG.le
  have hR2 : 2 * r < Φ.formalRadius := by linarith [Φ.formalRadius_gt]
  have hRr : r < Φ.formalRadius := by linarith [Φ.formalRadius_gt]
  have hqre : θ₀ < q.re := hq.1
  have hqpos : 0 < ‖q‖ := by
    refine norm_pos_iff.mpr ?_
    intro h
    rw [h, Complex.zero_re] at hqre
    linarith
  have hζ2 : ∀ t, ‖ζ' t‖ < 2 * r := by
    intro t
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by linarith)] at hζ
    exact hζ t
  have hζF : ∀ t, ‖ζ' t‖ < Φ.formalRadius := fun t => (hζ2 t).trans hR2
  -- the exponential factors
  have hexp_le : ∀ c : ℝ, decay ≤ c → Real.exp (-(c * ‖q‖)) ≤ Real.exp (-(decay * ‖q‖)) := by
    intro c hc
    apply Real.exp_le_exp.mpr
    have : decay * ‖q‖ ≤ c * ‖q‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    linarith
  have hdO' : decay ≤ dO := hdecay.trans (min_le_left _ _)
  have hd0' : decay ≤ d0 := hdecay.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hlog' : decay ≤ p * Real.log 2 / 2 := hdecay.trans ((min_le_right _ _).trans (min_le_right _ _))
  set e : ℝ := Real.exp (-(decay * ‖q‖)) with he
  have he_pos : 0 < e := Real.exp_pos _
  have hAnn : 0 ≤ Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * Φ.gevrey / r ^ (α 0 + α 1) :=
    div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hG0 _) (Nat.cast_nonneg _)) hG0)
      (pow_nonneg hr.le _)
  -- the decomposition of the difference
  have hinf : Φ.infiniteCoeff jQ α q ζ' w = ∑ i ∈ Finset.range (α 0 + 1),
      smallTaylorCoeff (Φ.outerSlice jQ q ζ') (0, w) ![i, α 1] * Φ.innerInfinite (α 0 - i) q w :=
    rfl
  have hRHS : ∑ jq ∈ Finset.range J, chargeSeries
      (fun κ' => Φ.formalCoeff jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ' * q⁻¹ ^ jq =
      ∑ jq ∈ Finset.range J, (∑ k ∈ Finset.range (jq + 1), ∑ i ∈ Finset.range (α 0 + 1),
        smallTaylorCoeff (oSlice Φ jQ k ζ') (0, w) ![i, α 1] *
          oneVarCoeff (fun z => Φ.innerFormal (jq - k) z w) (α 0 - i)) * q⁻¹ ^ jq := by
    refine Finset.sum_congr rfl fun jq _ => ?_
    rw [charge_eq_sum Φ hr hR2 jQ jq ζ' hζ w hw α]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    exact product_coeff_leibniz Φ hr hRr jQ k (jq - k) ζ' hζF w hw α
  have hD := infinite_decomposition (α 0) J q⁻¹
    (fun k i => smallTaylorCoeff (oSlice Φ jQ k ζ') (0, w) ![i, α 1])
    (fun i => smallTaylorCoeff (Φ.outerSlice jQ q ζ') (0, w) ![i, α 1])
    (fun m β => oneVarCoeff (fun z => Φ.innerFormal m z w) β)
    (fun β => Φ.innerInfinite β q w)
  beta_reduce at hD
  rw [hinf, hRHS, hD]
  -- the cross term
  have hc : ∀ k m : ℕ, ‖∑ i ∈ Finset.range (α 0 + 1), smallTaylorCoeff (oSlice Φ jQ k ζ') (0, w) ![i, α 1] *
      oneVarCoeff (fun z => Φ.innerFormal m z w) (α 0 - i)‖ ≤
      (Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * Φ.gevrey / r ^ (α 0 + α 1)) *
        Φ.gevrey ^ (k + m) * (k.factorial : ℝ) * (m.factorial : ℝ) := by
    intro k m
    rw [← product_coeff_leibniz Φ hr hRr jQ k m ζ' hζF w hw α]
    have h := product_coeff_bound Φ hr hR2 jQ k m ζ' hζ2 w hw α
    calc _ ≤ _ := h
      _ = _ := by ring
  have hX := cross_term_bound (Φ.gevrey) p (Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * Φ.gevrey /
      r ^ (α 0 + α 1)) hG hAnn hp hpG J q hqpos hJ2 _ hc
  have hX' : ‖∑ k ∈ Finset.range J, ∑ m ∈ Finset.range J,
      (if J ≤ k + m then q⁻¹ ^ (k + m) * ∑ i ∈ Finset.range (α 0 + 1),
        smallTaylorCoeff (oSlice Φ jQ k ζ') (0, w) ![i, α 1] *
          oneVarCoeff (fun z => Φ.innerFormal m z w) (α 0 - i) else 0)‖ ≤
      Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * e * (2 * Φ.gevrey * (1 / r) ^ (α 0 + α 1)) := by
    refine hX.trans ?_
    have hhalf := half_pow_le_exp p ‖q‖ J (norm_nonneg _) hJ1
    have hhalf' : (1 / 2 : ℝ) ^ J ≤ e := hhalf.trans (hexp_le _ hlog')
    have hA2 : 0 ≤ Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * Φ.gevrey / r ^ (α 0 + α 1) := hAnn
    calc 2 * (Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * Φ.gevrey / r ^ (α 0 + α 1)) * (1 / 2) ^ J
        ≤ 2 * (Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * Φ.gevrey / r ^ (α 0 + α 1)) * e :=
          mul_le_mul_of_nonneg_left hhalf' (by linarith)
      _ = Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * e * (2 * Φ.gevrey * (1 / r) ^ (α 0 + α 1)) := by
          rw [one_div_pow]
          ring
  -- the truncated outer coefficients are bounded
  have htb : ∀ i ∈ Finset.range (α 0 + 1),
      ‖∑ k ∈ Finset.range J, smallTaylorCoeff (oSlice Φ jQ k ζ') (0, w) ![i, α 1] * q⁻¹ ^ k‖ ≤
        Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * (1 / r) ^ (i + α 1) * 2 := by
    intro i _
    have hsum := sum_powers_small_bound (Φ.gevrey) p hG hp hpG J q hqpos hJ2
    have hpow0 : 0 ≤ (1 / r) ^ (i + α 1) := pow_nonneg (one_div_nonneg.mpr hr.le) _
    have hG1 : 0 ≤ Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * (1 / r) ^ (i + α 1) :=
      mul_nonneg (mul_nonneg (pow_nonneg hG0 _) (Nat.cast_nonneg _)) hpow0
    calc ‖∑ k ∈ Finset.range J, smallTaylorCoeff (oSlice Φ jQ k ζ') (0, w) ![i, α 1] * q⁻¹ ^ k‖
        ≤ ∑ k ∈ Finset.range J, ‖smallTaylorCoeff (oSlice Φ jQ k ζ') (0, w) ![i, α 1] * q⁻¹ ^ k‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range J, (Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * (1 / r) ^ (i + α 1)) *
          (‖q⁻¹ ^ k‖ * (Φ.gevrey ^ k * (k.factorial : ℝ))) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul]
          have hco : ‖smallTaylorCoeff (oSlice Φ jQ k ζ') (0, w) ![i, α 1]‖ ≤
              Φ.gevrey ^ (jQ + k + 1) * (jQ.factorial : ℝ) * (k.factorial : ℝ) / r ^ (i + α 1) :=
            outerFormal_coeff_bound Φ hr hR2 jQ k ζ' hζ2 w hw i (α 1)
          calc ‖smallTaylorCoeff (oSlice Φ jQ k ζ') (0, w) ![i, α 1]‖ * ‖q⁻¹ ^ k‖
              ≤ (Φ.gevrey ^ (jQ + k + 1) * (jQ.factorial : ℝ) * (k.factorial : ℝ) / r ^ (i + α 1)) *
                  ‖q⁻¹ ^ k‖ := mul_le_mul_of_nonneg_right hco (norm_nonneg _)
            _ = (Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * (1 / r) ^ (i + α 1)) *
                  (‖q⁻¹ ^ k‖ * (Φ.gevrey ^ k * (k.factorial : ℝ))) := by
                rw [div_eq_mul_inv, one_div_pow, inv_pow]
                ring
      _ = (Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * (1 / r) ^ (i + α 1)) *
          ∑ k ∈ Finset.range J, ‖q⁻¹ ^ k‖ * (Φ.gevrey ^ k * (k.factorial : ℝ)) := by
          rw [Finset.mul_sum]
      _ ≤ (Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * (1 / r) ^ (i + α 1)) * 2 :=
          mul_le_mul_of_nonneg_left hsum hG1
      _ = Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * (1 / r) ^ (i + α 1) * 2 := rfl
  -- the first error term
  have hEB : ∀ i ∈ Finset.range (α 0 + 1),
      ‖(∑ k ∈ Finset.range J, smallTaylorCoeff (oSlice Φ jQ k ζ') (0, w) ![i, α 1] * q⁻¹ ^ k) *
        (Φ.innerInfinite (α 0 - i) q w - ∑ m ∈ Finset.range J,
          oneVarCoeff (fun z => Φ.innerFormal m z w) (α 0 - i) * q⁻¹ ^ m)‖ ≤
      Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * e * (2 * C0 * (1 / r) ^ (i + α 1)) := by
    intro i hi
    have hmem : α 0 - i ∈ Finset.range (α 0 + 1) := Finset.mem_range.mpr (by omega)
    have hB : ‖Φ.innerInfinite (α 0 - i) q w - ∑ m ∈ Finset.range J,
        oneVarCoeff (fun z => Φ.innerFormal m z w) (α 0 - i) * q⁻¹ ^ m‖ ≤ C0 * e :=
      (hIB (α 0 - i) hmem q w hq hw J hJ1 hJ2).trans
        (mul_le_mul_of_nonneg_left (hexp_le d0 hd0') hC0)
    rw [norm_mul]
    have hpow0 : 0 ≤ (1 / r) ^ (i + α 1) := pow_nonneg (one_div_nonneg.mpr hr.le) _
    calc ‖∑ k ∈ Finset.range J, smallTaylorCoeff (oSlice Φ jQ k ζ') (0, w) ![i, α 1] * q⁻¹ ^ k‖ *
        ‖Φ.innerInfinite (α 0 - i) q w - ∑ m ∈ Finset.range J,
          oneVarCoeff (fun z => Φ.innerFormal m z w) (α 0 - i) * q⁻¹ ^ m‖
        ≤ (Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * (1 / r) ^ (i + α 1) * 2) * (C0 * e) :=
          mul_le_mul (htb i hi) hB (norm_nonneg _)
            (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hG0 _) (Nat.cast_nonneg _)) hpow0)
              (by norm_num))
      _ = Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * e * (2 * C0 * (1 / r) ^ (i + α 1)) := by ring
  -- the second error term
  have hEA : ∀ i ∈ Finset.range (α 0 + 1),
      ‖(smallTaylorCoeff (Φ.outerSlice jQ q ζ') (0, w) ![i, α 1] -
          ∑ k ∈ Finset.range J, smallTaylorCoeff (oSlice Φ jQ k ζ') (0, w) ![i, α 1] * q⁻¹ ^ k) *
        Φ.innerInfinite (α 0 - i) q w‖ ≤
      Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * e *
        (CO * (1 / r) ^ (i + α 1) * CBB (α 0 - i)) := by
    intro i _
    have hsplit := outer_coeff_split Φ hr jQ q ζ' w hw hq hζ J i (α 1)
    have hEb : ∀ y : (Fin 2 → ℂ) × ComplexSpace a, y.2 = w →
        (∀ t, ‖y.1 t - (0 : Fin 2 → ℂ) t‖ ≤ r) →
        ‖Φ.outer jQ q ![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] y.2 -
            ∑ k ∈ Finset.range J, Φ.outerFormal jQ k ![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] y.2 * q⁻¹ ^ k‖ ≤
          CO * Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(dO * ‖q‖)) := by
      intro y hy hyb
      have hy2 : y.2 ∈ room := by rw [hy]; exact hw
      have hy1 : ∀ t, ‖y.1 t‖ < 2 * r := fun t => by
        have := hyb t
        simp only [Pi.zero_apply, sub_zero] at this
        linarith
      have hball : (![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] : Fin 5 → ℂ) ∈ Metric.ball 0 (2 * r) := by
        rw [Metric.mem_ball, dist_zero_right]
        exact norm_slice_vec_lt (by linarith) y.1 ζ' hy1 hζ2
      exact hOB jQ q _ y.2 hq hball hy2 J hJ1 hJ2
    have hR := outer_remainder_coeff_bound Φ hr jQ q ζ' w hw hq hζ J _ hEb i (α 1)
    have hcoeff : smallTaylorCoeff (Φ.outerSlice jQ q ζ') (0, w) ![i, α 1] -
        ∑ k ∈ Finset.range J, smallTaylorCoeff (oSlice Φ jQ k ζ') (0, w) ![i, α 1] * q⁻¹ ^ k =
        smallTaylorCoeff (fun y : (Fin 2 → ℂ) × ComplexSpace a =>
          Φ.outer jQ q ![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] y.2 -
            ∑ k ∈ Finset.range J, Φ.outerFormal jQ k ![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] y.2 * q⁻¹ ^ k)
          (0, w) ![i, α 1] := by
      rw [hsplit]
      ring
    rw [hcoeff, norm_mul]
    have hB : ‖Φ.innerInfinite (α 0 - i) q w‖ ≤ CBB (α 0 - i) := hCB (α 0 - i) q w hq hw
    have hMe : CO * Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(dO * ‖q‖)) / r ^ (i + α 1) ≤
        CO * Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * e / r ^ (i + α 1) := by
      apply div_le_div_of_nonneg_right _ (pow_nonneg hr.le _)
      apply mul_le_mul_of_nonneg_left (hexp_le dO hdO') 
      exact mul_nonneg (mul_nonneg hCO (pow_nonneg hG0 _)) (Nat.cast_nonneg _)
    have hMe' : CO * Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(dO * ‖q‖)) / r ^ (i + α 1) ≤
        Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * e * (CO * (1 / r) ^ (i + α 1)) := by
      refine hMe.trans (le_of_eq ?_)
      rw [one_div_pow]
      ring
    have hMnn : 0 ≤ CO * Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(dO * ‖q‖)) /
        r ^ (i + α 1) :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCO (pow_nonneg hG0 _)) (Nat.cast_nonneg _))
        (Real.exp_pos _).le) (pow_nonneg hr.le _)
    calc ‖smallTaylorCoeff (fun y : (Fin 2 → ℂ) × ComplexSpace a =>
          Φ.outer jQ q ![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] y.2 -
            ∑ k ∈ Finset.range J, Φ.outerFormal jQ k ![y.1 0, y.1 1, ζ' 0, ζ' 1, ζ' 2] y.2 * q⁻¹ ^ k)
          (0, w) ![i, α 1]‖ * ‖Φ.innerInfinite (α 0 - i) q w‖
        ≤ (CO * Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(dO * ‖q‖)) / r ^ (i + α 1)) *
            CBB (α 0 - i) := mul_le_mul hR hB (norm_nonneg _) hMnn
      _ ≤ (Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * e * (CO * (1 / r) ^ (i + α 1))) * CBB (α 0 - i) :=
          mul_le_mul_of_nonneg_right hMe' (hCBB _)
      _ = Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * e *
          (CO * (1 / r) ^ (i + α 1) * CBB (α 0 - i)) := by ring
  -- combine the three pieces
  have hErrB := (norm_sum_le _ _).trans (Finset.sum_le_sum hEB)
  have hErrA := (norm_sum_le _ _).trans (Finset.sum_le_sum hEA)
  refine (norm_add_three_le _ _ _).trans ?_
  have hEq : Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * e *
      (2 * Φ.gevrey * (1 / r) ^ (α 0 + α 1) + ∑ i ∈ Finset.range (α 0 + 1),
        (2 * C0 * (1 / r) ^ (i + α 1) + CO * (1 / r) ^ (i + α 1) * CBB (α 0 - i))) =
      Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * e * (2 * Φ.gevrey * (1 / r) ^ (α 0 + α 1)) +
        ∑ i ∈ Finset.range (α 0 + 1), Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * e *
          (2 * C0 * (1 / r) ^ (i + α 1)) +
        ∑ i ∈ Finset.range (α 0 + 1), Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * e *
          (CO * (1 / r) ^ (i + α 1) * CBB (α 0 - i)) := by
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    ring
  rw [hEq]
  linarith [hX', hErrB, hErrA]


/-- The infinite-anchor profile coefficient is its optimal `q⁻¹` expansion with the canonical formal
coefficients, up to `e^{-decay ‖q‖}`.
Proof sketch: (1) re-expansion: for `ζ' ∈ ball 0 (2 r)`, `chargeSeries (κ' ↦ formalCoeff jQ jq ![α 0, α 1, κ'] w) ζ'`
is the `![α 0, α 1]` Taylor coefficient at `0` of `u ↦ formalProduct jQ jq (![u 0, u 1, ζ'], w)` (absolute
convergence on the polydisc of radius `< formalRadius`, uniqueness of power-series coefficients). (2) Product
rule: that coefficient is `∑_{k ≤ jq} ∑_{i ≤ α 0}` (coefficient `![i, α 1]` of the slice of `outerFormal jQ k`) ×
(`iteratedDeriv (α 0 - i) (innerFormal (jq - k) · w) 0 / (α 0 - i)!`), `innerFormal` depending on `u 0` only.
(3) `smallTaylorCoeff (outerSlice jQ q ζ') (0, w) β` minus `∑_{k<J}` (same coefficient of the slice of
`outerFormal jQ k`) `q⁻¹^k` is `≤ C g^{jQ+1} jQ! e^{-c‖q‖} (3r/2)^{-|β|}` (Cauchy on the bidisc applied to the error
of `Φ.outer_formal`); `Φ.infinite_formal (α 0 - i)` for the jets; the Cauchy product of the two truncations
as in `exists_fringeCoeff_innerFormal` (coefficient bounds from `Φ.outerFormal_bound`, `Φ.innerFormal_bound`).
Source: `06-additive.tex:993–1001,1018–1020,1299–1311`. -/
theorem exists_infiniteCoeff_formal (hr : 0 < r) (hθ₀ : 1 ≤ θ₀)
    (Φ : SlowChargeFactors d r θ₀ s₀ α₀ room upper F) (α : Fin 2 → ℕ) :
    ∃ G proportion₀ : ℝ, 0 < G ∧ 0 < proportion₀ ∧
      ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
      ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ (jQ : ℕ) (q : ℂ) (ζ' : Fin 3 → ℂ) (w : ComplexSpace a),
        q ∈ additiveInnerRoom θ₀ α₀ upper → ζ' ∈ Metric.ball 0 (2 * r) → w ∈ room →
        ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
          ‖Φ.infiniteCoeff jQ α q ζ' w -
              ∑ jq ∈ Finset.range J,
                chargeSeries
                  (fun κ' => Φ.formalCoeff jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ' * q⁻¹ ^ jq‖ ≤
            constant * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(decay * ‖q‖)) := by
  classical
  have hG : 0 < Φ.gevrey := by linarith [Φ.one_le_gevrey]
  have hG0 : 0 ≤ Φ.gevrey := hG.le
  obtain ⟨po, hpo, hpo'⟩ := Φ.outer_formal
  choose PI hPI0 hPI using Φ.infinite_formal
  obtain ⟨pI, hpI, hpI'⟩ := exists_pos_le_all (Finset.range (α 0 + 1)) PI (fun β _ => hPI0 β)
  choose CBB hCBB using Φ.innerInfinite_bound
  have hcap : 0 < 1 / (8 * Φ.gevrey) := div_pos one_pos (by linarith)
  refine ⟨Φ.gevrey, min po (min pI (1 / (8 * Φ.gevrey))), hG,
    lt_min hpo (lt_min hpI hcap), ?_⟩
  intro p hp hple
  have hpo_le : p ≤ po := hple.trans (min_le_left _ _)
  have hpI_le : p ≤ pI := hple.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hpG_le : p ≤ 1 / (8 * Φ.gevrey) := hple.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hpG : p * Φ.gevrey ≤ 1 / 8 := by
    rw [le_div_iff₀ (by linarith)] at hpG_le
    nlinarith
  obtain ⟨dO, CO, hdO, hCO, hOB⟩ := hpo' p hp hpo_le
  have hβ : ∀ β ∈ Finset.range (α 0 + 1), ∃ dβ Cβ : ℝ, 0 < dβ ∧ 0 < Cβ ∧
      ∀ (q : ℂ) (w : ComplexSpace a), q ∈ additiveInnerRoom θ₀ α₀ upper → w ∈ room →
      ∀ J : ℕ, p * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ p * ‖q‖ →
        ‖Φ.innerInfinite β q w - ∑ k ∈ Finset.range J,
          (iteratedDeriv β (fun z => Φ.innerFormal k z w) 0 / (β.factorial : ℂ)) * q⁻¹ ^ k‖ ≤
            Cβ * Real.exp (-(dβ * ‖q‖)) := by
    intro β hβ
    exact hPI β p hp (hpI_le.trans (hpI' β hβ))
  choose! dI CI hdI hCI hIB using hβ
  obtain ⟨d0, hd0, C0, hC0, hCb⟩ := exists_common_exp (Finset.range (α 0 + 1)) dI CI
    (fun β hβ => hdI β hβ) (fun β hβ => (hCI β hβ).le)
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdec_pos : 0 < min dO (min d0 (p * Real.log 2 / 2)) :=
    lt_min hdO (lt_min hd0 (div_pos (mul_pos hp hlog) two_pos))
  set CB' : ℕ → ℝ := fun β => max (CBB β) 0 with hCB'def
  have hCB'0 : ∀ β, 0 ≤ CB' β := fun β => le_max_right _ _
  have hCB' : ∀ β (q : ℂ) (w : ComplexSpace a), q ∈ additiveInnerRoom θ₀ α₀ upper → w ∈ room →
      ‖Φ.innerInfinite β q w‖ ≤ CB' β := fun β q w hq hw =>
    (hCBB β q w hq hw).trans (le_max_left _ _)
  set K : ℝ := 2 * Φ.gevrey * (1 / r) ^ (α 0 + α 1) + ∑ i ∈ Finset.range (α 0 + 1),
    (2 * C0 * (1 / r) ^ (i + α 1) + CO * (1 / r) ^ (i + α 1) * CB' (α 0 - i)) with hKdef
  have hK0 : 0 ≤ K := by
    have hpw : ∀ i : ℕ, 0 ≤ (1 / r) ^ i := fun i => pow_nonneg (one_div_nonneg.mpr hr.le) i
    have hterm : ∀ i ∈ Finset.range (α 0 + 1), 0 ≤ 2 * C0 * (1 / r) ^ (i + α 1) +
        CO * (1 / r) ^ (i + α 1) * CB' (α 0 - i) := fun i _ => by
      have := hpw (i + α 1)
      have := hCB'0 (α 0 - i)
      positivity
    have hsum0 := Finset.sum_nonneg hterm
    have hfirst : 0 ≤ 2 * Φ.gevrey * (1 / r) ^ (α 0 + α 1) :=
      mul_nonneg (mul_nonneg (by norm_num) hG0) (hpw _)
    rw [hKdef]
    linarith
  refine ⟨min dO (min d0 (p * Real.log 2 / 2)), K + 1, hdec_pos, by linarith, ?_⟩
  intro jQ q ζ' w hq hζ hw J hJ1 hJ2
  have hIB' : ∀ β ∈ Finset.range (α 0 + 1), ∀ (q : ℂ) (w : ComplexSpace a),
      q ∈ additiveInnerRoom θ₀ α₀ upper → w ∈ room → ∀ J : ℕ,
        p * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ p * ‖q‖ →
        ‖Φ.innerInfinite β q w - ∑ k ∈ Finset.range J,
          (iteratedDeriv β (fun z => Φ.innerFormal k z w) 0 / (β.factorial : ℂ)) * q⁻¹ ^ k‖ ≤
            C0 * Real.exp (-(d0 * ‖q‖)) := fun β hβ q w hq hw J h1 h2 =>
    (hIB β hβ q w hq hw J h1 h2).trans (hCb β hβ ‖q‖ (norm_nonneg _))
  have hcore := core_estimate Φ hr hθ₀ α p dO CO d0 C0 hp hpG hdO hCO.le hd0 hC0 CB' hCB'0 hOB hIB'
    hCB' jQ q ζ' w hq hζ hw J hJ1 hJ2 (min dO (min d0 (p * Real.log 2 / 2))) le_rfl
  have hE0 : 0 ≤ Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(min dO (min d0 (p * Real.log 2 / 2)) * ‖q‖)) :=
    mul_nonneg (mul_nonneg (pow_nonneg hG0 _) (Nat.cast_nonneg _)) (Real.exp_pos _).le
  calc _ ≤ Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(min dO (min d0 (p * Real.log 2 / 2)) * ‖q‖)) * K := hcore
    _ ≤ Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(min dO (min d0 (p * Real.log 2 / 2)) * ‖q‖)) * (K + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hE0
    _ = (K + 1) * Φ.gevrey ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(min dO (min d0 (p * Real.log 2 / 2)) * ‖q‖)) := by ring

end SlowChargeFactors

end Hilbert16.AdditiveA
