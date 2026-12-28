import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.MixedLayers.Pending.PolydiscTaylor
import Hilbert16.MixedLayers.PolydiscCauchy
import Hilbert16.OneRateLayers.NormalResidualDefs
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
/-!
# Remainder of the multi-index Taylor polynomial
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Asymptotics Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

private theorem summable_half_multiindex (m : ℕ) :
    Summable (fun α : Fin m → ℕ => (1 / 2 : ℝ) ^ ∑ i, α i) := by
  classical
  induction m with
  | zero =>
      letI : Subsingleton (Fin 0 → ℕ) := ⟨fun f g => funext fun i => Fin.elim0 i⟩
      letI : Fintype (Fin 0 → ℕ) :=
        Fintype.ofSubsingleton (fun i => Fin.elim0 i)
      exact (hasSum_fintype (fun _ : Fin 0 → ℕ => (1 : ℝ))).summable.congr fun α => by
        simp
  | succ m ih =>
      let e : ℕ × (Fin m → ℕ) ≃ (Fin (m + 1) → ℕ) :=
        Fin.snocEquiv (fun _ : Fin (m + 1) => ℕ)
      have hprod : Summable (fun p : ℕ × (Fin m → ℕ) =>
          (1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ ∑ i, p.2 i) := by
        exact Summable.mul_of_nonneg
          (f := fun k : ℕ => (1 / 2 : ℝ) ^ k)
          (g := fun β : Fin m → ℕ => (1 / 2 : ℝ) ^ ∑ i, β i)
          summable_geometric_two ih
          (fun _ => by positivity) (fun _ => by positivity)
      have hpull := (e.symm.summable_iff).2 hprod
      refine hpull.congr ?_
      intro α
      change (1 / 2 : ℝ) ^ α (Fin.last m) *
          (1 / 2 : ℝ) ^ ∑ i : Fin m, (Fin.init α) i =
        (1 / 2 : ℝ) ^ ∑ i : Fin (m + 1), α i
      rw [Fin.sum_univ_castSucc]
      simp [Fin.init, pow_add, mul_comm]

private theorem finiteFastPolynomial_eval_as_sum {m N : ℕ}
    (c : (Fin m → ℕ) → ℂ) (X : ComplexSpace m) :
    MvPolynomial.eval X (finiteFastPolynomial N c) =
      ∑ μ ∈ ((Finset.univ : Finset (Fin m → Fin (N + 1))).filter
        (fun μ => (∑ i, (μ i).val) ≤ N)),
        c (fun i => (μ i).val) * fastMonomial X (fun i => (μ i).val) := by
  classical
  unfold finiteFastPolynomial
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro μ hμ
  rw [MvPolynomial.eval_monomial]
  rw [Finsupp.prod_fintype
    (Finsupp.equivFunOnFinite.symm (fun i => (μ i).val)) (fun i k => X i ^ k)
    (by intro i; simp)]
  simp [fastMonomial, Finsupp.equivFunOnFinite]

/- Proof sketch. Let `r = ρ / 2`, `M` a bound of `f` on `closedBall 0 r` (compact, continuous). Cauchy: `Hilbert16.MixedLayers.norm_complexProfileJet_div_factorial_le` with `c = 0`, all radii `r` gives `‖multiTaylorCoefficient f α‖ ≤ M * r⁻¹ ^ (∑ i, α i)`. `exists_polydisc_taylor` gives `HasSum (fun α => multiTaylorCoefficient f α * fastMonomial X α) (f X)` for `‖X‖ < c * r`. `MvPolynomial.eval X (finiteFastPolynomial N a) = ∑_{|α| ≤ N} a α * fastMonomial X α` (unfold `finiteFastPolynomial`, `MvPolynomial.eval_monomial`, `Finsupp.equivFunOnFinite` reindexing, or via `finiteFastPolynomial_coeff`). So the remainder is the sum over `|α| > N`, bounded by `∑_{n > N} #{α : |α| = n} * M * (‖X‖ / r) ^ n ≤ M ∑_{n > N} (n + 1) ^ m q ^ n` with `q = ‖X‖ / r ≤ 1 / 2` (`‖X i‖ ≤ ‖X‖`), hence `≤ C * ‖X‖ ^ (N + 1)` for `‖X‖ ≤ min (c * r) r / 2` (`(n + 1) ^ m (1/2) ^ (n - N - 1)` summable). Conclude with `Asymptotics.IsBigO.of_bound` and `Metric.eventually_nhds_iff`. -/
/-- An analytic function differs from its multi-index Taylor polynomial of total degree `N` by `O(‖X‖ ^ (N + 1))` at the origin. -/
theorem multiTaylor_remainder_isBigO {m : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {f : ComplexSpace m → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 ρ)) (N : ℕ) :
    (fun X => f X - MvPolynomial.eval X (finiteFastPolynomial N (multiTaylorCoefficient f)))
      =O[𝓝 0] (fun X : ComplexSpace m => ‖X‖ ^ (N + 1)) := by
  classical
  let r : ℝ := ρ / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hball : Metric.closedBall (0 : ComplexSpace m) r ⊆ Metric.ball 0 ρ := by
    intro Y hY
    rw [Metric.mem_ball, dist_zero_right]
    have hYn : ‖Y‖ ≤ r := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hY
    dsimp [r] at hYn ⊢
    linarith
  have hfcont : ContinuousOn f (Metric.closedBall 0 r) := hf.continuousOn.mono hball
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ComplexSpace m) r).exists_bound_of_continuousOn hfcont
  have hM0 : 0 ≤ M := by
    have hzero : (0 : ComplexSpace m) ∈ Metric.closedBall 0 r := by
      simpa [Metric.mem_closedBall, dist_self] using hr.le
    exact (norm_nonneg (f 0)).trans (hM 0 hzero)
  have hcoordBall : ∀ y : ComplexSpace m,
      (∀ i, ‖y i - (0 : ComplexSpace m) i‖ ≤ r) → y ∈ Metric.closedBall 0 r := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr.le]
    intro i
    simpa using hy i
  have hcoordOpen : ∀ y : ComplexSpace m,
      (∀ i, ‖y i - (0 : ComplexSpace m) i‖ ≤ r) → y ∈ Metric.ball 0 ρ := by
    intro y hy
    exact hball (hcoordBall y hy)
  have hMcoord : ∀ y : ComplexSpace m,
      (∀ i, ‖y i - (0 : ComplexSpace m) i‖ ≤ r) → ‖f y‖ ≤ M := by
    intro y hy
    exact hM y (hcoordBall y hy)
  have hcoeff : ∀ α : Fin m → ℕ,
      ‖multiTaylorCoefficient f α‖ ≤ M * ∏ i, r⁻¹ ^ α i := by
    intro α
    have h := Hilbert16.MixedLayers.norm_complexProfileJet_div_factorial_le
      hf (fun _ => hr) hcoordOpen hMcoord α
    simpa [multiTaylorCoefficient] using h
  obtain ⟨c, hc, hTaylor⟩ := Hilbert16.MixedLayers.exists_polydisc_taylor m
  have hTaylorX : ∀ X : ComplexSpace m, ‖X‖ < c * r →
      HasSum (fun α : Fin m → ℕ => multiTaylorCoefficient f α * fastMonomial X α) (f X) := by
    intro X hX
    have hbound : ∀ Y ∈ Metric.closedBall (0 : ComplexSpace m) r, ‖f Y‖ ≤ M := hM
    have hball' : Metric.closedBall (0 : ComplexSpace m) r ⊆ Metric.ball 0 ρ := hball
    simpa [multiTaylorCoefficient, fastMonomial] using
      hTaylor f (Metric.ball 0 ρ) r M hr hf hball' hbound X hX
  let S : Finset (Fin m → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin m → Fin (N + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ N)
  let φ : (Fin m → Fin (N + 1)) → (Fin m → ℕ) := fun μ i => (μ i).val
  let A : Finset (Fin m → ℕ) := S.image φ
  have hφinj : Set.InjOn φ S := by
    intro μ hμ ν hν heq
    funext i
    apply Fin.ext
    exact congrFun heq i
  have hmem (α : Fin m → ℕ) : α ∈ A ↔ (∑ i, α i) ≤ N := by
    constructor
    · intro hα
      rcases Finset.mem_image.mp hα with ⟨μ, hμ, rfl⟩
      simpa [φ] using (Finset.mem_filter.mp hμ).2
    · intro hα
      have hcoord (i : Fin m) : α i ≤ N := by
        calc
          α i ≤ ∑ j : Fin m, α j :=
            Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
          _ ≤ N := hα
      let μ : Fin m → Fin (N + 1) := fun i => ⟨α i, Nat.lt_succ_of_le (hcoord i)⟩
      apply Finset.mem_image.mpr
      refine ⟨μ, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [μ] using hα
      · funext i
        simp [φ, μ]
  have hpoly (X : ComplexSpace m) :
      MvPolynomial.eval X (finiteFastPolynomial N (multiTaylorCoefficient f)) =
        ∑ α ∈ A, multiTaylorCoefficient f α * fastMonomial X α := by
    calc
      MvPolynomial.eval X (finiteFastPolynomial N (multiTaylorCoefficient f)) =
          ∑ μ ∈ S, multiTaylorCoefficient f (φ μ) * fastMonomial X (φ μ) := by
        simpa [S, φ] using finiteFastPolynomial_eval_as_sum
          (N := N) (c := multiTaylorCoefficient f) X
      _ = ∑ α ∈ A, multiTaylorCoefficient f α * fastMonomial X α := by
        change
          (∑ μ ∈ S, multiTaylorCoefficient f (φ μ) * fastMonomial X (φ μ)) =
            ∑ α ∈ S.image φ, multiTaylorCoefficient f α * fastMonomial X α
        rw [Finset.sum_image hφinj]
  let g : (Fin m → ℕ) → ℝ := fun α => (1 / 2 : ℝ) ^ ∑ i, α i
  have hg : Summable g := summable_half_multiindex m
  let C : ℝ := M * (2 / r) ^ (N + 1) * ∑' α, g α
  have hC0 : 0 ≤ C := by
    apply mul_nonneg
    · apply mul_nonneg hM0
      positivity
    · exact tsum_nonneg fun α => by positivity
  let δ : ℝ := min (c * r) (r / 2)
  have hδ : 0 < δ := lt_min (mul_pos hc hr) (by positivity)
  have hrem (X : ComplexSpace m) (hX : ‖X‖ < δ) :
      ‖f X - MvPolynomial.eval X (finiteFastPolynomial N (multiTaylorCoefficient f))‖ ≤
        C * ‖X‖ ^ (N + 1) := by
    have hXc : ‖X‖ < c * r := lt_of_lt_of_le hX (min_le_left _ _)
    have hXr : ‖X‖ < r / 2 := lt_of_lt_of_le hX (min_le_right _ _)
    let q : ℝ := ‖X‖ / r
    have hq0 : 0 ≤ q := by dsimp [q]; positivity
    have hqhalf : q ≤ 1 / 2 := by
      dsimp [q]
      rw [div_le_iff₀ hr]
      nlinarith
    have hTaylorAtX := hTaylorX X hXc
    let term : (Fin m → ℕ) → ℂ := fun α => multiTaylorCoefficient f α * fastMonomial X α
    let cut : (Fin m → ℕ) → ℂ := fun α => if (∑ i, α i) ≤ N then term α else 0
    let tail : (Fin m → ℕ) → ℂ := fun α => if N < ∑ i, α i then term α else 0
    have hHead0 : HasSum cut (∑ α ∈ A, cut α) := by
      apply hasSum_sum_of_ne_finset_zero
      intro α hα
      have hnot : ¬ (∑ i, α i) ≤ N := fun h => hα ((hmem α).2 h)
      simp [cut, hnot]
    have hHeadSum : ∑ α ∈ A, cut α = ∑ α ∈ A, term α := by
      apply Finset.sum_congr rfl
      intro α hα
      simp [cut, (hmem α).1 hα]
    have hHead : HasSum cut (∑ α ∈ A, term α) := by
      rw [← hHeadSum]
      exact hHead0
    have hTail : HasSum tail
        (f X - MvPolynomial.eval X (finiteFastPolynomial N (multiTaylorCoefficient f))) := by
      convert hTaylorAtX.sub hHead using 1
      · funext α
        by_cases hα : (∑ i, α i) ≤ N
        · simp [tail, cut, term, hα]
        · have hlt : N < ∑ i, α i := Nat.lt_of_not_ge hα
          simp [tail, cut, term, hα, hlt]
      · rw [hpoly]
    have hmonomial (α : Fin m → ℕ) :
        ‖fastMonomial X α‖ ≤ ∏ i, ‖X‖ ^ α i := by
      unfold fastMonomial
      simp only [norm_prod, norm_pow]
      apply Finset.prod_le_prod₀
      · intro i hi
        positivity
      · intro i hi
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm X i) _
    have htermBound (α : Fin m → ℕ) :
        ‖term α‖ ≤ M * q ^ (∑ i, α i) := by
      have h := hcoeff α
      have hm := hmonomial α
      calc
        ‖term α‖ ≤ ‖multiTaylorCoefficient f α‖ * ‖fastMonomial X α‖ := norm_mul_le _ _
        _ ≤ (M * ∏ i, r⁻¹ ^ α i) * ∏ i, ‖X‖ ^ α i := by
          calc
            _ ≤ (M * ∏ i, r⁻¹ ^ α i) * ‖fastMonomial X α‖ :=
              mul_le_mul_of_nonneg_right h (norm_nonneg _)
            _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)
        _ = M * ∏ i, q ^ α i := by
          calc
            _ = M * ((∏ i, r⁻¹ ^ α i) * ∏ i, ‖X‖ ^ α i) := by ring
            _ = M * ∏ i, (r⁻¹ ^ α i * ‖X‖ ^ α i) := by
              rw [← Finset.prod_mul_distrib]
            _ = M * ∏ i, q ^ α i := by
              congr 1
              apply Finset.prod_congr rfl
              intro i hi
              rw [← mul_pow]
              simp [q, div_eq_mul_inv, mul_comm]
        _ = M * q ^ (∑ i, α i) := by
          rw [Finset.prod_pow_eq_pow_sum]
    have hCpoint : ∀ α, ‖tail α‖ ≤
        (M * (2 / r) ^ (N + 1) * ‖X‖ ^ (N + 1)) * g α := by
      intro α
      by_cases hα : N < ∑ i, α i
      · have hdeg : N + 1 ≤ ∑ i, α i := Nat.succ_le_iff.mpr hα
        obtain ⟨k, hk⟩ : ∃ k, (∑ i, α i) = N + 1 + k :=
          ⟨(∑ i, α i) - (N + 1), (Nat.add_sub_of_le hdeg).symm⟩
        have hpow : q ^ k ≤ (1 / 2 : ℝ) ^ k :=
          pow_le_pow_left₀ hq0 hqhalf k
        have hcancel : (2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ (N + 1) = 1 := by
          rw [← mul_pow]
          norm_num
        have hrewrite : (1 / 2 : ℝ) ^ k = (2 : ℝ) ^ (N + 1) * g α := by
          change (1 / 2 : ℝ) ^ k =
            (2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ ∑ i, α i
          rw [hk]
          calc
            (1 / 2 : ℝ) ^ k =
                ((2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ (N + 1)) * (1 / 2 : ℝ) ^ k := by
                  rw [hcancel]
                  ring
            _ = (2 : ℝ) ^ (N + 1) * ((1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ k) := by ring
            _ = (2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ (N + 1 + k) := by rw [← pow_add]
        have hbase : q * 2 = (2 / r) * ‖X‖ := by
          dsimp [q]
          field_simp
        have hconst : q ^ (N + 1) * (2 : ℝ) ^ (N + 1) =
            (2 / r) ^ (N + 1) * ‖X‖ ^ (N + 1) := by
          calc
            q ^ (N + 1) * (2 : ℝ) ^ (N + 1) = (q * 2) ^ (N + 1) := by rw [← mul_pow]
            _ = ((2 / r) * ‖X‖) ^ (N + 1) := by rw [hbase]
            _ = (2 / r) ^ (N + 1) * ‖X‖ ^ (N + 1) := mul_pow _ _ _
        have hqdeg : q ^ (∑ i, α i) ≤
            q ^ (N + 1) * (2 : ℝ) ^ (N + 1) * g α := by
          calc
            q ^ (∑ i, α i) = q ^ (N + 1) * q ^ k := by rw [hk, pow_add]
            _ ≤ q ^ (N + 1) * (1 / 2 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_left hpow (pow_nonneg hq0 _)
            _ = q ^ (N + 1) * (2 : ℝ) ^ (N + 1) * g α := by rw [hrewrite]; ring
        have hmain := htermBound α
        simpa [tail, hα, C, hconst, mul_assoc, mul_left_comm, mul_comm] using
          (calc
            ‖term α‖ ≤ M * q ^ (∑ i, α i) := hmain
            _ ≤ M * (q ^ (N + 1) * (2 : ℝ) ^ (N + 1) * g α) := by
              exact mul_le_mul_of_nonneg_left hqdeg hM0)
      · simp [tail, hα]
        have hscale : 0 ≤ (2 / r : ℝ) ^ (N + 1) :=
          pow_nonneg (div_nonneg (by norm_num) hr.le) _
        have hnormpow : 0 ≤ ‖X‖ ^ (N + 1) := pow_nonneg (norm_nonneg X) _
        have hgeo : 0 ≤ g α := by dsimp [g]; positivity
        exact mul_nonneg (mul_nonneg (mul_nonneg hM0 hscale) hnormpow) hgeo
    have hmajor : Summable (fun α =>
        (M * (2 / r) ^ (N + 1) * ‖X‖ ^ (N + 1)) * g α) :=
      hg.mul_left (M * (2 / r) ^ (N + 1) * ‖X‖ ^ (N + 1))
    have hnormTail : Summable (fun α => ‖tail α‖) :=
      hmajor.of_norm_bounded fun α => by
        simpa [Real.norm_eq_abs, abs_of_nonneg (by positivity :
          0 ≤ (M * (2 / r) ^ (N + 1) * ‖X‖ ^ (N + 1)) * g α)] using hCpoint α
    have hnormTsum : ‖∑' α, tail α‖ ≤
        (M * (2 / r) ^ (N + 1) * ‖X‖ ^ (N + 1)) * ∑' α, g α := by
      calc
        ‖∑' α, tail α‖ ≤ ∑' α, ‖tail α‖ := norm_tsum_le_tsum_norm hnormTail
        _ ≤ ∑' α, (M * (2 / r) ^ (N + 1) * ‖X‖ ^ (N + 1)) * g α :=
          hnormTail.tsum_le_tsum (fun α => hCpoint α) hmajor
        _ = (M * (2 / r) ^ (N + 1) * ‖X‖ ^ (N + 1)) * ∑' α, g α :=
          hg.tsum_mul_left _
    calc
      ‖f X - MvPolynomial.eval X (finiteFastPolynomial N (multiTaylorCoefficient f))‖ =
          ‖∑' α, tail α‖ := by rw [← hTail.tsum_eq]
      _ ≤ (M * (2 / r) ^ (N + 1) * ‖X‖ ^ (N + 1)) * ∑' α, g α := hnormTsum
      _ = C * ‖X‖ ^ (N + 1) := by
        dsimp [C]
        ring
  refine Asymptotics.IsBigO.of_bound (C + 1) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ComplexSpace m) hδ] with X hX
  have hX' : ‖X‖ < δ := by
    simpa [Metric.mem_ball, dist_zero_right] using hX
  calc
    ‖f X - MvPolynomial.eval X (finiteFastPolynomial N (multiTaylorCoefficient f))‖ ≤
        C * ‖X‖ ^ (N + 1) := hrem X hX'
    _ ≤ (C + 1) * ‖‖X‖ ^ (N + 1)‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg X) _)]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (norm_nonneg X) _)

end Hilbert16.OneRateLayers
