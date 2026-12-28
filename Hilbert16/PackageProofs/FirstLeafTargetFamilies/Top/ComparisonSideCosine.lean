import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonSideTails
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonSideThresholds
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonTails
/-!
# One finite threshold makes all side rate cosines small

Source: 02-flags.tex:581–597,672–690; 03-separation.tex:1080–1092.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Side
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {P : FreePath F}

/-- The rate times the cosine of the own phase at the side is uniformly small along
`readyFilter`. Source: 02-flags.tex:581–597,672–690. -/
theorem uniform_side_rate_cos_threshold {R : PacketRequest m n k b} (A : ControlledPacketTests F b R ℕ)
    {P1 : ℕ → FreePath F} (G : ∀ q, AngularGeometry (P1 q))
    (hlog : ∀ q, (P1 q).referenceLog = (A.test q).path.referenceLog)
    {K W : ℝ} {N : ℕ} (e : VanishingModulus) (hK : ∀ q, (G q).constant ≤ K)
    (hW : ∀ q, (G q).sideWeight ≤ W) (hN : ∀ q, (G q).polylogPower ≤ N)
    (he : ∀ q u, (G q).commonStart < u → (G q).error.value u ≤ e.value u) {δ : ℝ} (hδ : 0 < δ) :
    ∃ H : RateThreshold m, familyGate A H ∧ H.ClockFree ∧ ∀ q u, H.Ready (A.test q).path u →
      ∀ sign (j : Fin m), ((G q).room sign j).start < u →
      (P1 q).rate j u * Real.cos (lateralSign sign *
        (((G q).determination sign j).logarithm j
          (atHeight sign u (((G q).room sign j).side u))).im) ≤ δ := by
  by_cases hm : m = 0
  · subst hm
    exact ⟨⟨[]⟩, fun e he => by simp at he, fun e he => by simp at he, fun q u _ sign j => Fin.elim0 j⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have hm_real : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hK_pos : 0 < K := (G 0).constant_positive.trans_le (hK 0)
  have hW_pos : 0 < W := (G 0).sideWeight_positive.trans_le (hW 0)
  let ε1 : ℝ := δ / (6 * Real.exp 1 * K)
  have he1_pos : 0 < ε1 := by positivity
  let ε3 : ℝ := δ / (24 * (Real.exp 1) ^ 2 * K)
  have he3_pos : 0 < ε3 := by positivity
  let ε2 : ℝ := δ / (12 * (Real.exp 1) ^ 2 * W * K ^ 2 * (m : ℝ))
  have he2_pos : 0 < ε2 := by positivity
  let σ_bound : ℝ := Real.exp (-2) / (2 * W * (m : ℝ))
  have hσ_pos : 0 < σ_bound := by positivity
  obtain ⟨T_time, hT_time⟩ := eventually_atTop.mp
    (e.tends_zero.eventually (Iio_mem_nhds one_pos))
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
  let last : Fin m := ⟨m - 1, by omega⟩
  let H : RateThreshold m := ⟨
    (.logarithm last, Real.exp T_time) ::
    ((List.finRange m).map fun j => (.logarithm j, T_log)) ++
    allGaps m T_gap⟩
  have hgate : familyGate A H := by
    intro item hitem
    simp only [H, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_finRange, true_and] at hitem
    rcases hitem with (rfl | ⟨j, hj⟩) | he_gap
    · obtain ⟨t, ht, ht_eq⟩ := A.logarithm_comparisons last
      exact ⟨t, ht, by rw [ht_eq]⟩
    · cases hj
      obtain ⟨t, ht, ht_eq⟩ := A.logarithm_comparisons j
      exact ⟨t, ht, by rw [ht_eq]⟩
    · obtain ⟨a, b, hab, rfl⟩ := allGaps_spec he_gap
      obtain ⟨t, ht, ht_eq⟩ := A.gap_comparisons a b hab
      exact ⟨t, ht, by rw [ht_eq]⟩
  have hfree : H.ClockFree := by
    intro item hitem
    simp only [H, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_finRange, true_and] at hitem
    rcases hitem with (rfl | ⟨j, hj⟩) | he_gap
    · trivial
    · cases hj
      trivial
    · obtain ⟨a, b, hab, rfl⟩ := allGaps_spec he_gap
      simp [RateExpression.ClockFree]
  refine ⟨H, hgate, hfree, fun q u hx sign j hu => ?_⟩
  have hlast_ready := hx (.logarithm last, Real.exp T_time) (by
    simp only [H, List.mem_append, List.mem_cons]
    exact Or.inl (Or.inl trivial))
  dsimp [RateExpression.eval] at hlast_ready
  rw [← hlog q] at hlast_ready
  have hstart_path : (P1 q).start < u :=
    lt_of_le_of_lt (G q).path_start (by rwa [(G q).common_start sign j] at hu)
  have hlast_eq : (P1 q).smallestNode = last := by
    ext
    change (P1 q).smallestNode.val = m - 1
    have := (P1 q).smallest_last
    omega
  have hsmall : (P1 q).referenceLog last u = Real.exp u := by
    rw [← hlast_eq, (P1 q).smallest_log u hstart_path]
  rw [hsmall] at hlast_ready
  have hTu : T_time ≤ u := Real.exp_le_exp.mp hlast_ready
  have herr_e : e.value u ≤ 1 := (hT_time u hTu).le
  have herr : (G q).error.value u ≤ 1 :=
    (he q u (by rw [← (G q).common_start sign j]; exact hu)).trans herr_e
  have hj_ready := hx (.logarithm j, T_log) (by
    simp only [H, List.mem_append, List.mem_cons, List.mem_map, List.mem_finRange, true_and]
    exact Or.inl (Or.inr ⟨j, rfl⟩))
  dsimp [RateExpression.eval] at hj_ready
  rw [← hlog q] at hj_ready
  have hf : 2 < (P1 q).referenceLog j u := by
    have : 3 ≤ T_log := le_max_left _ _
    linarith
  set s := Finset.univ.filter (fun i : Fin m => j < i)
  have hgap_bounds : ∀ i ∈ s,
      1 ≤ (P1 q).referenceLog j u - (P1 q).referenceLog i u ∧
      T_gap ≤ (P1 q).referenceLog j u - (P1 q).referenceLog i u := by
    intro i hi
    have hi' : j < i := by simpa [s, Finset.mem_filter] using hi
    have hgap_in : (.add (.logarithm j) (.mul (.constant (-1)) (.logarithm i)), T_gap) ∈
        H.comparisons := List.mem_append_right _ (mem_allGaps (g := T_gap) hi')
    have hready := hx _ hgap_in
    simp only [RateExpression.eval] at hready
    rw [← hlog q] at hready
    have hsub : T_gap ≤ (P1 q).referenceLog j u - (P1 q).referenceLog i u := by linarith [hready]
    have : 1 ≤ T_gap := le_max_left _ _
    exact ⟨by linarith, hsub⟩
  have hσle : (∑ i ∈ s, Real.exp (-((P1 q).referenceLog j u - (P1 q).referenceLog i u))) ≤
      Real.exp (-2) / (2 * (G q).sideWeight) := by
    have hterm_le : ∀ i ∈ s, Real.exp (-((P1 q).referenceLog j u - (P1 q).referenceLog i u)) ≤
        Real.exp (-T_gap) := fun i hi =>
      Real.exp_le_exp.mpr (neg_le_neg (hgap_bounds i hi).2)
    have hsum_le : ∑ i ∈ s, Real.exp (-((P1 q).referenceLog j u - (P1 q).referenceLog i u)) ≤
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
    have hprod : (m : ℝ) * Real.exp (-T_gap) ≤ Real.exp (-2) / (2 * W) := by
      have hprod' : (m : ℝ) * Real.exp (-T_gap) ≤ (m : ℝ) * (Real.exp (-2) / (2 * W * (m : ℝ))) :=
        (mul_le_mul_of_nonneg_left hexp_le hm_real.le).trans
          (mul_le_mul_of_nonneg_left hexp_lt.le hm_real.le)
      calc (m : ℝ) * Real.exp (-T_gap)
          ≤ (m : ℝ) * (Real.exp (-2) / (2 * W * (m : ℝ))) := hprod'
        _ = Real.exp (-2) / (2 * W) := by
            field_simp [hm_real.ne']
    have hW_le : Real.exp (-2) / (2 * W) ≤ Real.exp (-2) / (2 * (G q).sideWeight) := by
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le
        (mul_pos two_pos (G q).sideWeight_positive)
        (mul_le_mul_of_nonneg_left (hW q) two_pos.le)
    exact hsum_le.trans (hsum_m.trans (hprod.trans hW_le))
  apply side_rate_cos_of_tails G hK hW hN hδ q sign j u hu herr hf hσle
  · have hT : T_poly1 ≤ (P1 q).referenceLog j u := by
      have : T_poly1 ≤ T_log := (le_max_left T_poly1 T_over).trans (le_max_right 3 _)
      linarith [hj_ready]
    exact hT_poly1 _ hT
  · have hT : T_over ≤ (P1 q).referenceLog j u := by
      have : T_over ≤ T_log := (le_max_right T_poly1 T_over).trans (le_max_right 3 _)
      linarith [hj_ready]
    exact hT_over _ hT
  · intro i hi
    refine ⟨(hgap_bounds i hi).1, ?_⟩
    have hT : T_poly2 ≤ (P1 q).referenceLog j u - (P1 q).referenceLog i u :=
      ((le_max_right T_exp T_poly2).trans (le_max_right 1 _)).trans (hgap_bounds i hi).2
    exact hT_poly2 _ hT

/-- The rate times the cosine of the own phase at the side is uniformly small along `readyFilter`. -/
theorem uniform_side_rate_cos {R : PacketRequest m n k b} (A : ControlledPacketTests F b R ℕ)
    {P1 : ℕ → FreePath F} (G : ∀ q, AngularGeometry (P1 q))
    (hlog : ∀ q, (P1 q).referenceLog = (A.test q).path.referenceLog)
    {K W : ℝ} {N : ℕ} (e : VanishingModulus) (hK : ∀ q, (G q).constant ≤ K)
    (hW : ∀ q, (G q).sideWeight ≤ W) (hN : ∀ q, (G q).polylogPower ≤ N)
    (he : ∀ q u, (G q).commonStart < u → (G q).error.value u ≤ e.value u) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in readyFilter A, ∀ sign (j : Fin m), ((G x.1).room sign j).start < x.2 →
      (P1 x.1).rate j x.2 * Real.cos (lateralSign sign *
        (((G x.1).determination sign j).logarithm j
          (atHeight sign x.2 (((G x.1).room sign j).side x.2))).im) ≤ δ := by
  obtain ⟨H, hgate, hfree, h⟩ := uniform_side_rate_cos_threshold A G hlog e hK hW hN he hδ
  filter_upwards [readyFilter_ready_of_clockFree A H hgate hfree] with x hx
  exact h x.1 x.2 hx

end Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Side
