import Hilbert16.Blueprint.FlagCalculus.Paths
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.BackgroundMarginOrder.ScalarBounds
/-! # Finite agreement order preserves polynomial angular margins -/

noncomputable section

namespace Hilbert16.PackageProofs.BackgroundMarginOrder

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- A fixed finite agreement order turns the supplied endpoint sensitivity into
all requested polynomial margins. Source: 02-flags.tex:745–774. -/
theorem margin_bounds {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} {D : Bool → Fin m → BandDetermination P}
    {N : ℕ} {width start : ℝ} (H : PathEstimates P D N width start)
    (powers : List ℕ) (Q : ℕ) (hQlarge : powers.foldr max 0 + 3 ≤ Q)
    {D0all D1all : Bool → Fin m → BandDetermination P}
    {C : ℝ} (hC : 0 < C) (U_sens ε : ℝ) (hε : 0 < ε)
    (hsens : ∀ sign j l z, j ≤ l → z ∈ angularRange P j width start → U_sens ≤ z.re →
      ‖(D1all sign j).logarithm l z - (D0all sign j).logarithm l z‖ ≤
        C * P.rate l z.re * |z.im| ^ Q) :
    ∃ U : ℝ, ∀ sign j l z, j ≤ l → z ∈ angularRange P j width start → U ≤ z.re →
      (∀ power ∈ powers,
        ‖(D1all sign j).logarithm l z - (D0all sign j).logarithm l z‖ ≤
          ε / (1 + P.referenceLog l z.re) ^ power) ∧
      ‖(D1all sign j).logarithm j z - (D0all sign j).logarithm j z‖ ≤
        ε / P.rate j z.re := by
  let max_p := powers.foldr max 0
  have hQ : 2 ≤ Q := by omega
  by_cases hw : 0 < width
  · let K_ref := C * width ^ Q * (2 : ℝ) ^ (Q - 1 + max_p) / ε
    let K_rate := max 1 (C * width ^ Q / ε)
    have h_ref_ex : ∀ i : Fin m, ∃ a, ∀ x, a ≤ x → max 1 K_ref ≤ P.referenceLog i x := by
      intro i
      exact exists_ge_of_tendsto_atTop (P.referenceLog i) (H.diverges i) (max 1 K_ref)
    obtain ⟨U_ref, hU_ref⟩ := exists_common_ge_fin m (fun i x => max 1 K_ref ≤ P.referenceLog i x) h_ref_ex
    have h_rate_ex : ∀ i : Fin m, ∃ a, ∀ x, a ≤ x → K_rate ≤ P.rate i x := by
      intro i
      exact exists_ge_of_tendsto_atTop (P.rate i) (H.rate_diverges i) K_rate
    obtain ⟨U_rate, hU_rate⟩ := exists_common_ge_fin m (fun i x => K_rate ≤ P.rate i x) h_rate_ex
    let U := max U_sens (max (start + 1) (max U_ref U_rate))
    refine ⟨U, fun sign j l z hjl hz hU_le => ?_⟩
    have hU_sens : U_sens ≤ z.re := (le_max_left U_sens _).trans hU_le
    have hstart_lt : start < z.re := by
      have : start + 1 ≤ z.re := (le_max_left (start + 1) _).trans ((le_max_right U_sens _).trans hU_le)
      linarith
    have hU_ref_le : U_ref ≤ z.re :=
      (le_max_left U_ref U_rate).trans ((le_max_right (start + 1) _).trans ((le_max_right U_sens _).trans hU_le))
    have hU_rate_le : U_rate ≤ z.re :=
      (le_max_right U_ref U_rate).trans ((le_max_right (start + 1) _).trans ((le_max_right U_sens _).trans hU_le))
    have hsens_bound := hsens sign j l z hjl hz hU_sens
    have hj_ang : |z.im| < width / P.rate j z.re := hz.2
    have hrate_j_pos : 0 < P.rate j z.re := (H.positive j z.re hstart_lt).2
    have hrate_l_pos : 0 < P.rate l z.re := (H.positive l z.re hstart_lt).2
    have hrate_order : P.rate l z.re ≤ P.rate j z.re := by
      obtain rfl | hjlt := eq_or_lt_of_le hjl
      · rfl
      · exact (H.rate_order j l z.re hjlt hstart_lt).le
    have h_inv : 1 / P.rate j z.re ≤ 1 / P.rate l z.re :=
      one_div_le_one_div_of_le hrate_l_pos hrate_order
    have h_div_le : width / P.rate j z.re ≤ width / P.rate l z.re := by
      calc width / P.rate j z.re
        _ = width * (1 / P.rate j z.re) := by ring
        _ ≤ width * (1 / P.rate l z.re) := mul_le_mul_of_nonneg_left h_inv hw.le
        _ = width / P.rate l z.re := by ring
    have h_im_le : |z.im| ≤ width / P.rate l z.re := hj_ang.le.trans h_div_le
    have h_im_pow_le : |z.im| ^ Q ≤ (width / P.rate l z.re) ^ Q :=
      pow_le_pow_of_le_base (abs_nonneg _) h_im_le Q
    have h_sens_le : ‖(D1all sign j).logarithm l z -
        (D0all sign j).logarithm l z‖ ≤
          C * width ^ Q / (P.rate l z.re) ^ (Q - 1) := by
      calc ‖(D1all sign j).logarithm l z -
          (D0all sign j).logarithm l z‖
        _ ≤ C * P.rate l z.re * |z.im| ^ Q := hsens_bound
        _ ≤ C * P.rate l z.re * (width / P.rate l z.re) ^ Q := by
          refine mul_le_mul_of_nonneg_left h_im_pow_le ?_
          nlinarith
        _ = C * width ^ Q / (P.rate l z.re) ^ (Q - 1) :=
          rate_pow_reduction C width (P.rate l z.re) Q hQ hrate_l_pos
    have h_first_bound := (H.first_bounds l z.re hstart_lt).1
    have href_l_pos : 0 < P.referenceLog l z.re := by
      have := (H.positive l z.re hstart_lt).1
      linarith
    have h_to_ref := rate_to_ref_log_le C width (P.rate l z.re) (P.referenceLog l z.re) Q
      hC.le hw.le href_l_pos h_first_bound
    have h_ref_1 : 1 ≤ P.referenceLog l z.re := by
      have := hU_ref l z.re hU_ref_le
      exact (le_max_left 1 K_ref).trans this
    have h_ref_K : K_ref ≤ P.referenceLog l z.re := by
      have := hU_ref l z.re hU_ref_le
      exact (le_max_right 1 K_ref).trans this
    have h_goal1 : ∀ power ∈ powers,
        ‖(D1all sign j).logarithm l z -
          (D0all sign j).logarithm l z‖ ≤
            ε / (1 + P.referenceLog l z.re) ^ power := by
      intro power hmem
      have hpower_le : power ≤ max_p := list_le_foldr_max powers power hmem
      have h_bound_le := ref_log_bound_le C width (P.referenceLog l z.re) ε Q power max_p
        hC hw hε (by omega) hpower_le h_ref_1 h_ref_K
      exact h_sens_le.trans (h_to_ref.trans h_bound_le)
    have h_goal2 : ‖(D1all sign j).logarithm j z -
        (D0all sign j).logarithm j z‖ ≤ ε / P.rate j z.re := by
      have hj_sens := hsens sign j j z (le_refl j) hz hU_sens
      have h_im_j_pow_le : |z.im| ^ Q ≤ (width / P.rate j z.re) ^ Q :=
        pow_le_pow_of_le_base (abs_nonneg _) hj_ang.le Q
      have h_sens_j_le : ‖(D1all sign j).logarithm j z -
          (D0all sign j).logarithm j z‖ ≤
            C * width ^ Q / (P.rate j z.re) ^ (Q - 1) := by
        calc ‖(D1all sign j).logarithm j z -
            (D0all sign j).logarithm j z‖
          _ ≤ C * P.rate j z.re * |z.im| ^ Q := hj_sens
          _ ≤ C * P.rate j z.re * (width / P.rate j z.re) ^ Q := by
            refine mul_le_mul_of_nonneg_left h_im_j_pow_le ?_
            nlinarith
          _ = C * width ^ Q / (P.rate j z.re) ^ (Q - 1) :=
            rate_pow_reduction C width (P.rate j z.re) Q hQ hrate_j_pos
      have h_rate_1 : 1 ≤ P.rate j z.re := by
        have := hU_rate j z.re hU_rate_le
        exact (le_max_left 1 (C * width ^ Q / ε)).trans this
      have h_rate_K : C * width ^ Q / ε ≤ P.rate j z.re := by
        have := hU_rate j z.re hU_rate_le
        exact (le_max_right 1 (C * width ^ Q / ε)).trans this
      have h_bound_j := rate_bound_le C width (P.rate j z.re) ε Q (by omega) hε h_rate_1 h_rate_K
      exact h_sens_j_le.trans h_bound_j
    exact ⟨h_goal1, h_goal2⟩
  · have hwidth_le : width ≤ 0 := not_lt.mp hw
    refine ⟨0, fun sign j l z hjl hz hU_le => ?_⟩
    have hz_re : start < z.re := hz.1
    have hrate_pos : 0 < P.rate j z.re := (H.positive j z.re hz_re).2
    have hz_im : |z.im| < width / P.rate j z.re := hz.2
    rw [lt_div_iff₀ hrate_pos] at hz_im
    have h_nonneg : 0 ≤ |z.im| * P.rate j z.re := mul_nonneg (abs_nonneg _) hrate_pos.le
    have : 0 < width := h_nonneg.trans_lt hz_im
    linarith

end Hilbert16.PackageProofs.BackgroundMarginOrder
