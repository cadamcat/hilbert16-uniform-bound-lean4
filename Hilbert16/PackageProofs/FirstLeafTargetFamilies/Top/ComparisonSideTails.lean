import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonSideEstimate
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonSideGeometry
/-!
# Three numerical side-error terms

Source: 02-flags.tex:581–597,672–690; 03-separation.tex:1080–1092.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Side
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {P : FreePath F}

/-- Bounds for the actual three side-error terms give a small rate cosine. -/
theorem side_rate_cos_of_tails {P1 : ℕ → FreePath F} (G : ∀ q, AngularGeometry (P1 q))
    {K W : ℝ} {N : ℕ} (hK : ∀ q, (G q).constant ≤ K)
    (hW : ∀ q, (G q).sideWeight ≤ W) (hN : ∀ q, (G q).polylogPower ≤ N)
    {δ : ℝ} (hδ : 0 < δ) (q : ℕ) (sign : Bool) (j : Fin m) (u : ℝ)
    (hu : ((G q).room sign j).start < u) (herr : (G q).error.value u ≤ 1)
    (hf : 2 < (P1 q).referenceLog j u)
    (hσle : (∑ i ∈ Finset.univ.filter (fun i : Fin m => j < i),
        Real.exp (-((P1 q).referenceLog j u - (P1 q).referenceLog i u))) ≤
      Real.exp (-2) / (2 * (G q).sideWeight))
    (hpoly1_val : (P1 q).referenceLog j u * (1 + Real.log ((P1 q).referenceLog j u)) ^ N *
      Real.exp (-((P1 q).referenceLog j u)) < δ / (6 * Real.exp 1 * K))
    (hover_val : (1 + Real.log ((P1 q).referenceLog j u)) ^ N / (P1 q).referenceLog j u <
      δ / (24 * (Real.exp 1) ^ 2 * K))
    (hgap_small : ∀ i ∈ Finset.univ.filter (fun i : Fin m => j < i),
      let gap := (P1 q).referenceLog j u - (P1 q).referenceLog i u
      1 ≤ gap ∧ gap * (1 + Real.log gap) ^ N * Real.exp (-gap) <
        δ / (12 * (Real.exp 1) ^ 2 * W * K ^ 2 * (m : ℝ))) :
    (P1 q).rate j u * Real.cos (lateralSign sign *
      (((G q).determination sign j).logarithm j (atHeight sign u (((G q).room sign j).side u))).im) ≤ δ := by
  have hK_pos : 0 < K := (G 0).constant_positive.trans_le (hK 0)
  have hW_pos : 0 < W := (G 0).sideWeight_positive.trans_le (hW 0)
  have hm_real : 0 < (m : ℝ) := Nat.cast_pos.mpr j.pos
  let ε1 : ℝ := δ / (6 * Real.exp 1 * K)
  let ε3 : ℝ := δ / (24 * (Real.exp 1) ^ 2 * K)
  let ε2 : ℝ := δ / (12 * (Real.exp 1) ^ 2 * W * K ^ 2 * (m : ℝ))
  set s := Finset.univ.filter (fun i : Fin m => j < i)
  have hmain := ec_side_rate_cos_le (G q) sign j hu herr hf hσle
  have hL_pos : 0 < (P1 q).referenceLog j u := by linarith [hf]
  have hL_ge1 : 1 ≤ (P1 q).referenceLog j u := by linarith [hf]
  have hlog_ge0 : 0 ≤ Real.log ((P1 q).referenceLog j u) := Real.log_nonneg hL_ge1
  have hbase_ge1 : 1 ≤ 1 + Real.log ((P1 q).referenceLog j u) := by linarith
  have hpow_le : (1 + Real.log ((P1 q).referenceLog j u)) ^ (G q).polylogPower ≤
      (1 + Real.log ((P1 q).referenceLog j u)) ^ N :=
    pow_le_pow_right₀ hbase_ge1 (hN q)
  have hrate_bound := ((G q).real_rate_bounds sign j j u hu).2
  have hrate_le : (P1 q).rate j u ≤ K * (P1 q).referenceLog j u *
      (1 + Real.log ((P1 q).referenceLog j u)) ^ N := by
    calc (P1 q).rate j u
        ≤ (G q).constant * (P1 q).referenceLog j u *
            (1 + Real.log ((P1 q).referenceLog j u)) ^ (G q).polylogPower := hrate_bound
      _ ≤ K * (P1 q).referenceLog j u *
            (1 + Real.log ((P1 q).referenceLog j u)) ^ (G q).polylogPower := by
          gcongr; exact hK q
      _ ≤ K * (P1 q).referenceLog j u *
            (1 + Real.log ((P1 q).referenceLog j u)) ^ N := by
          gcongr
  have hTerm1 : (P1 q).rate j u * (G q).error.value u *
      Real.exp (-((P1 q).referenceLog j u)) ≤
      K * ((P1 q).referenceLog j u *
        (1 + Real.log ((P1 q).referenceLog j u)) ^ N *
        Real.exp (-((P1 q).referenceLog j u))) := by
    have h1 : (P1 q).rate j u * (G q).error.value u *
        Real.exp (-((P1 q).referenceLog j u)) ≤
        (P1 q).rate j u * 1 * Real.exp (-((P1 q).referenceLog j u)) := by
      have : 0 ≤ (P1 q).rate j u := ((G q).rates_positive sign j u hu).le
      gcongr
    have h2 : (P1 q).rate j u * 1 * Real.exp (-((P1 q).referenceLog j u)) ≤
        (K * (P1 q).referenceLog j u *
          (1 + Real.log ((P1 q).referenceLog j u)) ^ N) *
          Real.exp (-((P1 q).referenceLog j u)) := by
      rw [mul_one]
      have : 0 ≤ (P1 q).rate j u := ((G q).rates_positive sign j u hu).le
      gcongr
    have h3 : (K * (P1 q).referenceLog j u *
        (1 + Real.log ((P1 q).referenceLog j u)) ^ N) *
        Real.exp (-((P1 q).referenceLog j u)) =
        K * ((P1 q).referenceLog j u *
          (1 + Real.log ((P1 q).referenceLog j u)) ^ N *
          Real.exp (-((P1 q).referenceLog j u))) := by ring
    exact h1.trans (h2.trans_eq h3)
  have hTerm1_bound : 2 * Real.exp 1 * ((P1 q).rate j u * (G q).error.value u *
      Real.exp (-((P1 q).referenceLog j u))) ≤ δ / 3 := by
    have hmul : 2 * Real.exp 1 * ((P1 q).rate j u * (G q).error.value u *
        Real.exp (-((P1 q).referenceLog j u))) ≤
        2 * Real.exp 1 * (K * ε1) := by
      have := mul_le_mul_of_nonneg_left hpoly1_val.le hK_pos.le
      calc 2 * Real.exp 1 * ((P1 q).rate j u * (G q).error.value u *
            Real.exp (-((P1 q).referenceLog j u)))
          ≤ 2 * Real.exp 1 * (K * ((P1 q).referenceLog j u *
              (1 + Real.log ((P1 q).referenceLog j u)) ^ N *
              Real.exp (-((P1 q).referenceLog j u)))) :=
            mul_le_mul_of_nonneg_left hTerm1 (by positivity)
        _ ≤ 2 * Real.exp 1 * (K * ε1) := by gcongr
    have heq : 2 * Real.exp 1 * (K * ε1) = δ / 3 := by
      dsimp [ε1]
      field_simp; ring
    exact hmul.trans_eq heq
  have hhalf : (P1 q).referenceLog j u / 2 ≤ (P1 q).referenceLog j u - 1 := by linarith
  have hden : ((P1 q).referenceLog j u / 2) ^ 2 ≤ ((P1 q).referenceLog j u - 1) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hhalf 2
  have hdiv : (P1 q).rate j u / ((P1 q).referenceLog j u - 1) ^ 2 ≤
      (P1 q).rate j u / ((P1 q).referenceLog j u / 2) ^ 2 :=
    div_le_div_of_nonneg_left ((G q).rates_positive sign j u hu).le (pow_pos (by linarith) 2) hden
  have hsq : ((P1 q).referenceLog j u / 2) ^ 2 = ((P1 q).referenceLog j u) ^ 2 / 4 := by ring
  have hdiv2 : (P1 q).rate j u / ((P1 q).referenceLog j u - 1) ^ 2 ≤
      4 * K * ((1 + Real.log ((P1 q).referenceLog j u)) ^ N / (P1 q).referenceLog j u) := by
    calc (P1 q).rate j u / ((P1 q).referenceLog j u - 1) ^ 2
        ≤ (P1 q).rate j u / ((P1 q).referenceLog j u / 2) ^ 2 := hdiv
      _ = (P1 q).rate j u * 4 / ((P1 q).referenceLog j u) ^ 2 := by rw [hsq]; field_simp
      _ ≤ (K * (P1 q).referenceLog j u *
            (1 + Real.log ((P1 q).referenceLog j u)) ^ N) * 4 /
            ((P1 q).referenceLog j u) ^ 2 := by gcongr
      _ = 4 * K * ((1 + Real.log ((P1 q).referenceLog j u)) ^ N / (P1 q).referenceLog j u) := by
          field_simp
  have hTerm3_bound : 2 * Real.exp 1 * ((P1 q).rate j u * Real.exp 1 /
      ((P1 q).referenceLog j u - 1) ^ 2) ≤ δ / 3 := by
    have h1 : 2 * Real.exp 1 * ((P1 q).rate j u * Real.exp 1 /
        ((P1 q).referenceLog j u - 1) ^ 2) =
        2 * (Real.exp 1) ^ 2 * ((P1 q).rate j u / ((P1 q).referenceLog j u - 1) ^ 2) := by
      ring
    have h2 : 2 * (Real.exp 1) ^ 2 * ((P1 q).rate j u / ((P1 q).referenceLog j u - 1) ^ 2) ≤
        2 * (Real.exp 1) ^ 2 * (4 * K * ε3) := by
      have := (mul_le_mul_of_nonneg_left hover_val.le (by positivity : 0 ≤ 4 * K))
      have hcomp := hdiv2.trans this
      exact mul_le_mul_of_nonneg_left hcomp (by positivity)
    have heq : 2 * (Real.exp 1) ^ 2 * (4 * K * ε3) = δ / 3 := by
      dsimp [ε3]
      field_simp
      ring
    rw [h1]
    exact h2.trans_eq heq
  have hgap_terms : ∀ i ∈ s,
      Real.exp (-((P1 q).referenceLog j u - (P1 q).referenceLog i u)) *
        ((P1 q).rate j u - (P1 q).rate i u) ≤ K * ε2 := by
    intro i hi
    have hi' : j < i := by simpa [s, Finset.mem_filter] using hi
    set gap := (P1 q).referenceLog j u - (P1 q).referenceLog i u
    have hgap_ge1 := (hgap_small i hi).1
    have hgap_log : 0 ≤ Real.log gap := Real.log_nonneg hgap_ge1
    have hgap_base : 1 ≤ 1 + Real.log gap := by linarith
    have hgap_pow : (1 + Real.log gap) ^ (G q).polylogPower ≤ (1 + Real.log gap) ^ N :=
      pow_le_pow_right₀ hgap_base (hN q)
    have hrate_diff := ((G q).real_gap_bounds sign j j i u hu hi').2
    have hdiff_le : (P1 q).rate j u - (P1 q).rate i u ≤ K * gap * (1 + Real.log gap) ^ N := by
      calc (P1 q).rate j u - (P1 q).rate i u
          ≤ (G q).constant * gap * (1 + Real.log gap) ^ (G q).polylogPower := hrate_diff
        _ ≤ K * gap * (1 + Real.log gap) ^ (G q).polylogPower := by
            gcongr; exact hK q
        _ ≤ K * gap * (1 + Real.log gap) ^ N := by
            gcongr
    have hpoly2_val : gap * (1 + Real.log gap) ^ N * Real.exp (-gap) < ε2 :=
      (hgap_small i hi).2
    calc Real.exp (-gap) * ((P1 q).rate j u - (P1 q).rate i u)
        ≤ Real.exp (-gap) * (K * gap * (1 + Real.log gap) ^ N) := by
          gcongr
      _ = K * (gap * (1 + Real.log gap) ^ N * Real.exp (-gap)) := by ring
      _ ≤ K * ε2 := mul_le_mul_of_nonneg_left hpoly2_val.le hK_pos.le
  have hsum_gap_le : ∑ i ∈ s, Real.exp (-((P1 q).referenceLog j u - (P1 q).referenceLog i u)) *
      ((P1 q).rate j u - (P1 q).rate i u) ≤ (m : ℝ) * (K * ε2) := by
    have h1 : ∑ i ∈ s, Real.exp (-((P1 q).referenceLog j u - (P1 q).referenceLog i u)) *
        ((P1 q).rate j u - (P1 q).rate i u) ≤ ∑ i ∈ s, K * ε2 :=
      Finset.sum_le_sum hgap_terms
    have h2 : ∑ i ∈ s, K * ε2 = (s.card : ℝ) * (K * ε2) := by
      simp [nsmul_eq_mul]
    have hs_card : (s.card : ℝ) ≤ (m : ℝ) := by
      have : s.card ≤ m := by simpa using (Finset.card_le_univ s)
      exact Nat.cast_le.mpr this
    have h3 : (s.card : ℝ) * (K * ε2) ≤ (m : ℝ) * (K * ε2) :=
      mul_le_mul_of_nonneg_right hs_card (by positivity)
    exact h1.trans (h2.trans_le h3)
  have hTerm2_bound : 2 * Real.exp 1 * (2 * (G q).sideWeight * (G q).constant * Real.exp 1 *
      (∑ i ∈ s, Real.exp (-((P1 q).referenceLog j u - (P1 q).referenceLog i u)) *
        ((P1 q).rate j u - (P1 q).rate i u))) ≤ δ / 3 := by
    have hcoeff : 2 * (G q).sideWeight * (G q).constant * Real.exp 1 ≤
        2 * W * K * Real.exp 1 := by
      have hW' := hW q
      have hK' := hK q
      have : 0 ≤ (G q).constant := (G q).constant_positive.le
      have : 0 ≤ (G q).sideWeight := (G q).sideWeight_positive.le
      gcongr
    have hmul : 2 * (G q).sideWeight * (G q).constant * Real.exp 1 *
        (∑ i ∈ s, Real.exp (-((P1 q).referenceLog j u - (P1 q).referenceLog i u)) *
          ((P1 q).rate j u - (P1 q).rate i u)) ≤
        (2 * W * K * Real.exp 1) * ((m : ℝ) * (K * ε2)) := by
      have hnonneg : 0 ≤ ∑ i ∈ s, Real.exp (-((P1 q).referenceLog j u - (P1 q).referenceLog i u)) *
          ((P1 q).rate j u - (P1 q).rate i u) := by
        refine Finset.sum_nonneg fun i hi => ?_
        have hi' : j < i := by simpa [s, Finset.mem_filter] using hi
        have horder := (G q).real_rate_order sign j j i u hu hi'
        exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr horder.le)
      exact mul_le_mul hcoeff hsum_gap_le hnonneg (by positivity)
    have htot : 2 * Real.exp 1 * (2 * (G q).sideWeight * (G q).constant * Real.exp 1 *
        (∑ i ∈ s, Real.exp (-((P1 q).referenceLog j u - (P1 q).referenceLog i u)) *
          ((P1 q).rate j u - (P1 q).rate i u))) ≤
        2 * Real.exp 1 * ((2 * W * K * Real.exp 1) * ((m : ℝ) * (K * ε2))) :=
      mul_le_mul_of_nonneg_left hmul (by positivity)
    have heq : 2 * Real.exp 1 * ((2 * W * K * Real.exp 1) * ((m : ℝ) * (K * ε2))) =
        δ / 3 := by
      dsimp [ε2]
      field_simp; ring
    exact htot.trans_eq heq
  have hphase_eq : ecPhase (G q) sign j j u (((G q).room sign j).side u) =
      lateralSign sign * (((G q).determination sign j).logarithm j
        (atHeight sign u (((G q).room sign j).side u))).im := rfl
  rw [hphase_eq] at hmain
  have hcomb : 2 * Real.exp 1 * (
      (P1 q).rate j u * (G q).error.value u * Real.exp (-((P1 q).referenceLog j u)) +
      2 * (G q).sideWeight * (G q).constant * Real.exp 1 *
        (∑ i ∈ s, Real.exp (-((P1 q).referenceLog j u - (P1 q).referenceLog i u)) *
          ((P1 q).rate j u - (P1 q).rate i u)) +
      (P1 q).rate j u * Real.exp 1 / ((P1 q).referenceLog j u - 1) ^ 2) ≤ δ := by
    have hdist : 2 * Real.exp 1 * (
        (P1 q).rate j u * (G q).error.value u * Real.exp (-((P1 q).referenceLog j u)) +
        2 * (G q).sideWeight * (G q).constant * Real.exp 1 *
          (∑ i ∈ s, Real.exp (-((P1 q).referenceLog j u - (P1 q).referenceLog i u)) *
            ((P1 q).rate j u - (P1 q).rate i u)) +
        (P1 q).rate j u * Real.exp 1 / ((P1 q).referenceLog j u - 1) ^ 2) =
        2 * Real.exp 1 * ((P1 q).rate j u * (G q).error.value u *
          Real.exp (-((P1 q).referenceLog j u))) +
        2 * Real.exp 1 * (2 * (G q).sideWeight * (G q).constant * Real.exp 1 *
          (∑ i ∈ s, Real.exp (-((P1 q).referenceLog j u - (P1 q).referenceLog i u)) *
            ((P1 q).rate j u - (P1 q).rate i u))) +
        2 * Real.exp 1 * ((P1 q).rate j u * Real.exp 1 /
          ((P1 q).referenceLog j u - 1) ^ 2) := by ring
    rw [hdist]
    linarith [hTerm1_bound, hTerm2_bound, hTerm3_bound]
  exact hmain.trans hcomb

end Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Side
