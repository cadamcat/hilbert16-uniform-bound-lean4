import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonSideTails
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonSideThresholds
/-! # One level makes the side rate cosines small for every geometry with given bounds

For a constant, a side weight bound, a polylogarithmic power and every `δ > 0` there is one level such that, for every
angular geometry on a path with these bounds, at every time at which the path is ready at that level and the geometry
error is at most `1`, the rate times the cosine of the geometry's own phase at its side is at most `δ` at every band
whose room has started (`exists_level_side_rate_cos`). The level reads only the band logarithms and their gaps, so it
passes between paths with the same reference logarithms at the time.
Source: `02-flags.tex:581–597,672–690`; `03-separation.tex:1080–1092`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint
  Hilbert16.PackageProofs.FirstLeafProbeFamilies.CollarComparison.Side

variable {m k : ℕ} {F : FlagSignature m k}

/-- One level, depending only on the bounds of the geometry and on `δ`, makes the rate times the cosine of the own phase
at the side at most `δ` wherever the path is ready at the level and the geometry error is at most `1`.
Source: `02-flags.tex:581–597,672–690`; `03-separation.tex:1080–1092`. -/
theorem exists_level_side_rate_cos (K W : ℝ) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : ℝ, ∀ (P : FreePath F) (G : AngularGeometry P), G.constant ≤ K → G.sideWeight ≤ W →
      G.polylogPower ≤ N → ∀ u : ℝ, (rateGapLevelThreshold m Q).Ready P u → G.error.value u ≤ 1 →
      ∀ (sign : Bool) (j : Fin m), (G.room sign j).start < u →
        P.rate j u * Real.cos (lateralSign sign *
          ((G.determination sign j).logarithm j (atHeight sign u ((G.room sign j).side u))).im) ≤ δ := by
  by_cases hm : m = 0
  · subst hm
    exact ⟨0, fun P G _ _ _ u _ _ sign j => Fin.elim0 j⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have hm_real : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  set K' : ℝ := max K 1 with hK'_def
  set W' : ℝ := max W 1 with hW'_def
  have hK_pos : 0 < K' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hW_pos : 0 < W' := lt_of_lt_of_le one_pos (le_max_right _ _)
  let ε1 : ℝ := δ / (6 * Real.exp 1 * K')
  have he1_pos : 0 < ε1 := by positivity
  let ε3 : ℝ := δ / (24 * (Real.exp 1) ^ 2 * K')
  have he3_pos : 0 < ε3 := by positivity
  let ε2 : ℝ := δ / (12 * (Real.exp 1) ^ 2 * W' * K' ^ 2 * (m : ℝ))
  have he2_pos : 0 < ε2 := by positivity
  let σ_bound : ℝ := Real.exp (-2) / (2 * W' * (m : ℝ))
  have hσ_pos : 0 < σ_bound := by positivity
  obtain ⟨T_poly1, hT_poly1⟩ := eventually_atTop.mp
    ((ec_poly_exp_neg_tendsto N).eventually (Iio_mem_nhds he1_pos))
  obtain ⟨T_over, hT_over⟩ := eventually_atTop.mp
    ((ec_log_poly_over_tendsto N).eventually (Iio_mem_nhds he3_pos))
  obtain ⟨T_poly2, hT_poly2⟩ := eventually_atTop.mp
    ((ec_poly_exp_neg_tendsto N).eventually (Iio_mem_nhds he2_pos))
  obtain ⟨T_exp, hT_exp⟩ := eventually_atTop.mp
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (Iio_mem_nhds hσ_pos))
  let T_log := max 3 (max T_poly1 T_over)
  let T_gap := max 1 (max T_exp T_poly2)
  refine ⟨max T_log T_gap, fun P G hK hW hN u ready herr sign j hu => ?_⟩
  have hK' : G.constant ≤ K' := hK.trans (le_max_left _ _)
  have hW' : G.sideWeight ≤ W' := hW.trans (le_max_left _ _)
  have hlogQ : ∀ l : Fin m, max T_log T_gap ≤ P.referenceLog l u := fun l =>
    ready (RateExpression.logarithm l, max T_log T_gap)
      (List.mem_map.mpr ⟨_, mem_allRateGapExpressions (Or.inl ⟨l, rfl⟩), rfl⟩)
  have hgapQ : ∀ a c : Fin m, a < c → max T_log T_gap ≤ P.referenceLog a u - P.referenceLog c u := by
    intro a c hac
    have h := ready (RateExpression.add (.logarithm a) (.mul (.constant (-1)) (.logarithm c)), max T_log T_gap)
      (List.mem_map.mpr ⟨_, mem_allRateGapExpressions (Or.inr (Or.inr (Or.inl ⟨a, c, hac, rfl⟩))), rfl⟩)
    simp only [RateExpression.eval] at h
    linarith
  have hj_ready : T_log ≤ P.referenceLog j u := (le_max_left _ _).trans (hlogQ j)
  have hf : 2 < P.referenceLog j u := by
    have : 3 ≤ T_log := le_max_left _ _
    linarith
  set s := Finset.univ.filter (fun i : Fin m => j < i)
  have hgap_bounds : ∀ i ∈ s,
      1 ≤ P.referenceLog j u - P.referenceLog i u ∧ T_gap ≤ P.referenceLog j u - P.referenceLog i u := by
    intro i hi
    have hi' : j < i := by simpa [s, Finset.mem_filter] using hi
    have hsub : T_gap ≤ P.referenceLog j u - P.referenceLog i u := (le_max_right _ _).trans (hgapQ j i hi')
    have : 1 ≤ T_gap := le_max_left _ _
    exact ⟨by linarith, hsub⟩
  have hσle : (∑ i ∈ s, Real.exp (-(P.referenceLog j u - P.referenceLog i u))) ≤
      Real.exp (-2) / (2 * G.sideWeight) := by
    have hterm_le : ∀ i ∈ s, Real.exp (-(P.referenceLog j u - P.referenceLog i u)) ≤ Real.exp (-T_gap) :=
      fun i hi => Real.exp_le_exp.mpr (neg_le_neg (hgap_bounds i hi).2)
    have hsum_le : ∑ i ∈ s, Real.exp (-(P.referenceLog j u - P.referenceLog i u)) ≤
        (s.card : ℝ) * Real.exp (-T_gap) := by
      have h1 := Finset.sum_le_sum hterm_le
      have h2 : ∑ i ∈ s, Real.exp (-T_gap) = (s.card : ℝ) * Real.exp (-T_gap) := by
        simp [nsmul_eq_mul]
      exact h1.trans_eq h2
    have hs_card : (s.card : ℝ) ≤ (m : ℝ) := by
      have : s.card ≤ m := by simpa using (Finset.card_le_univ s)
      exact Nat.cast_le.mpr this
    have hsum_m : (s.card : ℝ) * Real.exp (-T_gap) ≤ (m : ℝ) * Real.exp (-T_gap) :=
      mul_le_mul_of_nonneg_right hs_card (Real.exp_pos _).le
    have hT_gap_exp : T_exp ≤ T_gap := (le_max_left T_exp T_poly2).trans (le_max_right 1 _)
    have hexp_le : Real.exp (-T_gap) ≤ Real.exp (-T_exp) :=
      Real.exp_le_exp.mpr (neg_le_neg hT_gap_exp)
    have hexp_lt : Real.exp (-T_exp) < σ_bound := hT_exp T_exp le_rfl
    have hprod : (m : ℝ) * Real.exp (-T_gap) ≤ Real.exp (-2) / (2 * W') := by
      have hprod' : (m : ℝ) * Real.exp (-T_gap) ≤ (m : ℝ) * (Real.exp (-2) / (2 * W' * (m : ℝ))) :=
        (mul_le_mul_of_nonneg_left hexp_le hm_real.le).trans
          (mul_le_mul_of_nonneg_left hexp_lt.le hm_real.le)
      calc (m : ℝ) * Real.exp (-T_gap)
          ≤ (m : ℝ) * (Real.exp (-2) / (2 * W' * (m : ℝ))) := hprod'
        _ = Real.exp (-2) / (2 * W') := by
            field_simp [hm_real.ne']
    have hW_le : Real.exp (-2) / (2 * W') ≤ Real.exp (-2) / (2 * G.sideWeight) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (mul_pos two_pos G.sideWeight_positive)
        (mul_le_mul_of_nonneg_left hW' two_pos.le)
    exact hsum_le.trans (hsum_m.trans (hprod.trans hW_le))
  refine side_rate_cos_of_tails (P1 := fun _ : ℕ => P) (fun _ => G) (K := K') (W := W') (N := N)
    (fun _ => hK') (fun _ => hW') (fun _ => hN) hδ 0 sign j u hu herr hf hσle ?_ ?_ ?_
  · have hT : T_poly1 ≤ P.referenceLog j u := by
      have : T_poly1 ≤ T_log := (le_max_left T_poly1 T_over).trans (le_max_right 3 _)
      linarith [hj_ready]
    exact hT_poly1 _ hT
  · have hT : T_over ≤ P.referenceLog j u := by
      have : T_over ≤ T_log := (le_max_right T_poly1 T_over).trans (le_max_right 3 _)
      linarith [hj_ready]
    exact hT_over _ hT
  · intro i hi
    refine ⟨(hgap_bounds i hi).1, ?_⟩
    have hT : T_poly2 ≤ P.referenceLog j u - P.referenceLog i u :=
      ((le_max_right T_exp T_poly2).trans (le_max_right 1 _)).trans (hgap_bounds i hi).2
    exact hT_poly2 _ hT

#print axioms exists_level_side_rate_cos

end Hilbert16.CleanRoom
