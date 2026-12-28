import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SeamCutoffs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.FamilyCoupling
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.Pending.UniformSeams
import Hilbert16.Separation.StateSeams
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The uniform seam cutoffs with the original clock allowance

The common slope and width estimates already come from the ready filter.
Their thresholds contribute only comparisons allowed by that filter.
The other comparisons used to control the derivative of the seam cutoff
are comparisons of reference logarithms and their gaps.
Source: `03-separation.tex:270–294,379–411,1335–1374`; `04-calculus.tex:59–72`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

open private exists_bound_deriv_smoothTransition exists_exp_div_pow_ge_quadratic expNegModulus
  seamCutoffOf seamCutoffOf_resheet_left seamCutoffOf_resheet_right norm_fderiv_seamCutoffValue'
  deriv_add_const_mul deriv_const_mul norm_bound_resheet_helper seam_logPlusNorm_le_of_norm_le_exp
  rate_le_poly exp_mul_refLog_le_joinCost from Hilbert16.Separation.Pending.UniformSeams

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- One common loss and a threshold within the family's clock values serve all seam cutoffs. -/
theorem exists_uniform_seams_clockWithin {D : PacketData C} {R : PacketRequest m n k b}
    (S : ControlledHistoryFamily D R) (p : Fin m)
    (hslope : ∃ c : ℝ, ∀ᶠ x in readyFilter S.family, ∀ sign (j : Fin m),
      ((S.family.test x.1).geometry.room sign j).start < x.2 →
      |deriv ((S.family.test x.1).geometry.room sign j).good x.2| ≤
        Real.exp (c * (S.family.test x.1).path.referenceLog j x.2))
    (hwidth : ∃ (c : ℝ) (w : ℕ → Bool → Fin m → ℝ → ℝ),
      (∀ q sign j, ContDiffOn ℝ (⊤ : ℕ∞) (w q sign j)
          (Set.Ioi ((S.family.test q).geometry.room sign j).start) ∧
        ∀ u, ((S.family.test q).geometry.room sign j).start < u →
          0 < w q sign j u ∧
            w q sign j u ≤ ((S.family.test q).geometry.room sign j).collarWidth u) ∧
      ∀ᶠ x in readyFilter S.family, ∀ sign (j : Fin m),
        ((S.family.test x.1).geometry.room sign j).start < x.2 →
        |deriv (w x.1 sign j) x.2| ≤
            Real.exp (c * (S.family.test x.1).path.referenceLog j x.2) ∧
          1 / w x.1 sign j x.2 ≤ Real.exp (c * (S.family.test x.1).path.referenceLog j x.2)) :
    ∃ H₀ : RateThreshold m, familyGate S.family H₀ ∧ ClockWithin S.family H₀ ∧ ∃ L : VanishingModulus,
      ∀ H : RateThreshold m, ThresholdAbove S.family H H₀ →
        ∃ σ : ∀ q, StateSeams (S.family.test q) H p, ∀ q, (σ q).loss = L := by
  obtain ⟨c_slope, hslope_ev⟩ := hslope
  obtain ⟨H_slope, hgate_slope, clockSlope, hslope_ready⟩ :=
    (eventually_readyFilter_iff S.family _).mp hslope_ev
  obtain ⟨c_width, w, hw_prop, hwidth_ev⟩ := hwidth
  have hw_diff (q : ℕ) (sign : Bool) (j : Fin m) := (hw_prop q sign j).1
  have hw_bound (q : ℕ) (sign : Bool) (j : Fin m) := (hw_prop q sign j).2
  obtain ⟨H_width, hgate_width, clockWidth, hwidth_ready⟩ :=
    (eventually_readyFilter_iff S.family _).mp hwidth_ev
  obtain ⟨M, hM, hM_bound⟩ := exists_bound_deriv_smoothTransition
  let C : ℝ := max 0 (max c_slope c_width)
  have hC0 : 0 ≤ C := le_max_left _ _
  have hcs : c_slope ≤ C := (le_max_left c_slope c_width).trans (le_max_right 0 _)
  have hcw : c_width ≤ C := (le_max_right c_slope c_width).trans (le_max_right 0 _)
  let A : ℝ := max 0 (Real.log (8 * M)) + 2 * C + 1
  have hA_pos : 0 < A := by
    have : 0 ≤ max 0 (Real.log (8 * M)) := le_max_left _ _
    linarith
  let G := S.family.commonBound
  have hG_pos : 0 < G := S.family.commonBound_positive
  let N := S.family.polylogBound
  obtain ⟨T_quad, hT_quad⟩ := exists_exp_div_pow_ge_quadratic G A (N + 1) hG_pos hA_pos
  let T : ℝ := max T_quad 1
  have hT_ge_quad : T_quad ≤ T := le_max_left _ _
  have hT_ge_one : 1 ≤ T := le_max_right _ _

  have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) p.isLt
  let last : Fin m := ⟨m - 1, by omega⟩
  have hlast_eq (P : FreePath F) : P.smallestNode = last := by
    apply Fin.ext
    show P.smallestNode.val = m - 1
    have hs := P.smallest_last
    omega

  let logComps : List (RateExpression m × ℝ) :=
    (List.finRange m).map fun j => (.logarithm j, T)
  have hgate_log : familyGate S.family ⟨logComps⟩ := by
    intro e he
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
    obtain ⟨t, ht, hte⟩ := S.family.logarithm_comparisons j
    exact ⟨t, ht, hte.symm⟩

  let gapComps : List (RateExpression m × ℝ) :=
    (List.finRange m).filterMap fun j =>
      if hj : j < last then
        some (.add (.logarithm j) (.mul (.constant (-1)) (.logarithm last)), 0)
      else none
  have hgate_gap : familyGate S.family ⟨gapComps⟩ := by
    intro e he
    rcases List.mem_filterMap.mp he with ⟨j, _, hj_eq⟩
    split_ifs at hj_eq with hj
    cases hj_eq
    obtain ⟨t, ht, hte⟩ := S.family.gap_comparisons j last hj
    exact ⟨t, ht, hte.symm⟩

  let H₀ : RateThreshold m :=
    ⟨H_slope.comparisons ++ H_width.comparisons ++ logComps ++ gapComps⟩
  have hgate_0 : familyGate S.family H₀ := by
    intro e he
    change e ∈ H_slope.comparisons ++ H_width.comparisons ++ logComps ++ gapComps at he
    simp only [List.mem_append] at he
    rcases he with ((he | he) | he) | he
    · exact hgate_slope e he
    · exact hgate_width e he
    · exact hgate_log e he
    · exact hgate_gap e he

  have clock : ClockWithin S.family H₀ := by
    intro e he
    change e ∈ H_slope.comparisons ++ H_width.comparisons ++ logComps ++ gapComps at he
    simp only [List.mem_append] at he
    rcases he with ((he | he) | he) | he
    · exact clockSlope e he
    · exact clockWidth e he
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
      exact Or.inl trivial
    · obtain ⟨j, _, he⟩ := List.mem_filterMap.mp he
      split_ifs at he
      cases he
      exact Or.inl ⟨trivial, trivial, trivial⟩
  refine ⟨H₀, hgate_0, clock, expNegModulus, ?_⟩
  intro H hH
  let σ : ∀ q, StateSeams (S.family.test q) H p := fun q =>
    let Tq := S.family.test q
    let Pq := Tq.path
    let g_cut sign j := fun u => (Tq.geometry.room sign j).good u + (1 / 4 : ℝ) * w q sign j u
    let w_cut sign j := fun u => (1 / 2 : ℝ) * w q sign j u
    let g_diff sign j : ContDiffOn ℝ (⊤ : ℕ∞) (g_cut sign j) (Set.Ioi (Tq.geometry.room sign j).start) :=
      (Tq.geometry.room sign j).smooth_good.add
        ((contDiffOn_const (c := (1 / 4 : ℝ))).mul (hw_diff q sign j))
    let w_diff sign j : ContDiffOn ℝ (⊤ : ℕ∞) (w_cut sign j) (Set.Ioi (Tq.geometry.room sign j).start) :=
      (contDiffOn_const (c := (1 / 2 : ℝ))).mul (hw_diff q sign j)
    let w_cut_pos sign j : ∀ u, (Tq.geometry.room sign j).start < u → 0 < w_cut sign j u :=
      fun u hu => mul_pos (by norm_num) ((hw_bound q sign j u hu).1)
    { rule := fun sign j _ =>
        seamCutoffOf (Tq.geometry.room sign j) (g_cut sign j) (w_cut sign j)
          (g_diff sign j) (w_diff sign j) (w_cut_pos sign j)
      left := fun sign j hj z hz hleft =>
        seamCutoffOf_resheet_left (Tq.geometry.room sign j) (w q sign j)
          (hw_diff q sign j)
          (fun u hu => (hw_bound q sign j u hu).1)
          hz hleft
      right := fun sign j hj z hz hright =>
        seamCutoffOf_resheet_right (Tq.geometry.room sign j) (w q sign j)
          (hw_diff q sign j)
          (fun u hu => (hw_bound q sign j u hu).1)
          (fun u hu => (hw_bound q sign j u hu).2)
          hz hright
      loss := expNegModulus
      loss_bound := by
        intro sign j hj z hz hready direction hdir
        have hz_re : (Tq.geometry.room sign j).start < z.re := hz.1.1
        have h0ready : H₀.Ready Pq z.re := hH q z.re hready
        have hslope_r : H_slope.Ready Pq z.re :=
          fun e he => h0ready e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ he)))
        have hwidth_r : H_width.Ready Pq z.re :=
          fun e he => h0ready e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he)))
        have hlog_r : (⟨logComps⟩ : RateThreshold m).Ready Pq z.re :=
          fun e he => h0ready e (List.mem_append_left _ (List.mem_append_right _ he))
        have hgap_r : (⟨gapComps⟩ : RateThreshold m).Ready Pq z.re :=
          fun e he => h0ready e (List.mem_append_right _ he)

        have hstartq : (S.family.test q).geometry.commonStart < z.re := by
          rw [← (S.family.test q).geometry.common_start sign j]
          exact hz_re
        have hg_deriv := hslope_ready q z.re hstartq hslope_r sign j hz_re
        have hw_est := hwidth_ready q z.re hstartq hwidth_r sign j hz_re
        have hw_deriv := hw_est.1
        have hwinv := hw_est.2

        set f := Pq.referenceLog j z.re
        have hmem_log : (.logarithm j, T) ∈ logComps :=
          List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
        have hfT : T ≤ f := hlog_r _ hmem_log
        have hf1 : 1 ≤ f := hT_ge_one.trans hfT
        have hf_quad : T_quad ≤ f := hT_ge_quad.trans hfT
        have hf0 : 0 ≤ f := zero_le_one.trans hf1

        have hC_slope : c_slope * f ≤ C * f := mul_le_mul_of_nonneg_right hcs hf0
        have hg_exp : |deriv (Tq.geometry.room sign j).good z.re| ≤ Real.exp (C * f) :=
          hg_deriv.trans (Real.exp_le_exp.mpr hC_slope)
        have hC_width : c_width * f ≤ C * f := mul_le_mul_of_nonneg_right hcw hf0
        have hw_exp : |deriv (w q sign j) z.re| ≤ Real.exp (C * f) :=
          hw_deriv.trans (Real.exp_le_exp.mpr hC_width)
        have hwinv_exp : 1 / w q sign j z.re ≤ Real.exp (C * f) :=
          hwinv.trans (Real.exp_le_exp.mpr hC_width)

        have hfderiv_bound := norm_fderiv_seamCutoffValue' sign (Tq.geometry.room sign j).start
          (g_cut sign j) (w_cut sign j)
          (g_diff sign j) (w_diff sign j) (w_cut_pos sign j)
          M hM_bound hM.le hz_re direction hdir

        have hg_diff_at : DifferentiableAt ℝ (Tq.geometry.room sign j).good z.re :=
          ((Tq.geometry.room sign j).smooth_good.differentiableOn (by simp) z.re hz_re).differentiableAt
            (isOpen_Ioi.mem_nhds hz_re)
        have hw_diff_at : DifferentiableAt ℝ (w q sign j) z.re :=
          ((hw_diff q sign j).differentiableOn (by simp) z.re hz_re).differentiableAt
            (isOpen_Ioi.mem_nhds hz_re)
        have hdg_eq : deriv (g_cut sign j) z.re =
            deriv (Tq.geometry.room sign j).good z.re + (1 / 4 : ℝ) * deriv (w q sign j) z.re :=
          deriv_add_const_mul _ _ (1 / 4) z.re hg_diff_at hw_diff_at
        have hdw_eq : deriv (w_cut sign j) z.re = (1 / 2 : ℝ) * deriv (w q sign j) z.re :=
          deriv_const_mul (1 / 2) _ z.re hw_diff_at
        have h_wcut_eq : w_cut sign j z.re = (1 / 2 : ℝ) * w q sign j z.re := rfl

        have hnorm_exp := norm_bound_resheet_helper M C A f (w q sign j z.re)
          (deriv (w q sign j) z.re) (deriv (Tq.geometry.room sign j).good z.re)
          hM hf1 hC0 le_rfl (hw_bound q sign j z.re hz_re).1
          hg_exp hw_exp hwinv_exp

        rw [hdg_eq, hdw_eq, h_wcut_eq] at hfderiv_bound

        have hAf0 : 0 ≤ A * f := mul_nonneg hA_pos.le hf0
        have hlogPlus : logPlusNorm (fderiv ℝ
            (seamCutoffOf (Tq.geometry.room sign j) (g_cut sign j) (w_cut sign j)
              (g_diff sign j) (w_diff sign j) (w_cut_pos sign j)).value z direction) ≤ A * f :=
          seam_logPlusNorm_le_of_norm_le_exp hAf0 (hfderiv_bound.trans hnorm_exp)

        have hrate_pos : 0 < Pq.rate j z.re :=
          Tq.geometry.rates_positive sign j z.re hz_re
        have hrate_le : Pq.rate j z.re ≤ G * (1 + f) ^ (N + 1) :=
          rate_le_poly Tq.geometry (S.family.geometry_bound q) (S.family.polylog_bound q) sign j hz_re
        have hquad_le : A * f ^ 2 ≤ Real.exp f / (G * (1 + f) ^ (N + 1)) :=
          hT_quad.2 f hf_quad

        have hu_exp : Real.exp z.re ≤ f := by
          have hstart : Pq.start < z.re := path_start_lt_of_band_mem Tq.geometry hz.1
          have hsmallest_log : Pq.referenceLog Pq.smallestNode z.re = Real.exp z.re :=
            Pq.smallest_log z.re hstart
          have hlast_log : Pq.referenceLog last z.re = Real.exp z.re := by
            rw [← hlast_eq Pq, hsmallest_log]
          have hj_le : j ≤ last := Nat.le_pred_of_lt j.isLt
          rcases lt_or_eq_of_le hj_le with hj_lt | rfl
          · have hmem_gap : (.add (.logarithm j) (.mul (.constant (-1)) (.logarithm last)), (0 : ℝ)) ∈ gapComps :=
              List.mem_filterMap.mpr ⟨j, List.mem_finRange j, by simp only [hj_lt, ↓reduceDIte]⟩
            have hgap_ready := hgap_r _ hmem_gap
            dsimp only [RateExpression.eval] at hgap_ready
            linarith [hlast_log]
          · exact hlast_log.symm.le

        have hjoin := exp_mul_refLog_le_joinCost z.re f (Pq.rate j z.re) G A N
          hG_pos hA_pos hrate_pos hu_exp hquad_le hrate_le
        have hcost_eq : expNegModulus.value z.re * Pq.joinCost j z.re =
            Real.exp (-z.re) * (Real.exp f / Pq.rate j z.re) := rfl
        rw [hcost_eq]
        exact hlogPlus.trans hjoin }
  exact ⟨σ, fun q => rfl⟩

#print axioms exists_uniform_seams_clockWithin

end Hilbert16.CleanRoom
