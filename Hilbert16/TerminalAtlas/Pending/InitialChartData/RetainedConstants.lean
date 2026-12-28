import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.TerminalAtlas.Pending.InitialChartData.SeedPaths
/-! # Retained angular collars on a fixed path -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData.Retained

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

theorem enteringExceptional_nonneg_local (P : FreePath F) (j : Fin m) :
    0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs with h
  · unfold FreePath.exceptional
    split
    · norm_num
    · rename_i x hx
      exact Real.log_nonneg (by have hp := P.uncapped_positive _ x hx; linarith)
  · exact le_rfl

def enlargeConstant {P : FreePath F}
    (G : AngularGeometry P) (M : ℝ) (hM : G.constant ≤ M) : AngularGeometry P := by
  have hMpos : 0 < M := lt_of_lt_of_le G.constant_positive hM
  have hgapFactor : ∀ sign j i l u, i < l → (G.room sign j).start < u →
      0 < (P.referenceLog i u - P.referenceLog l u) *
        (1 + Real.log (P.referenceLog i u - P.referenceLog l u)) ^ G.polylogPower := by
    intro sign j i l u hil hu
    have hd := G.real_rate_order sign j i l u hu hil
    have hg := G.real_gap_bounds sign j i l u hu hil
    have hprod : 0 < G.constant *
        ((P.referenceLog i u - P.referenceLog l u) *
          (1 + Real.log (P.referenceLog i u - P.referenceLog l u)) ^ G.polylogPower) := by
      have hleft : 0 < P.rate i u - P.rate l u := sub_pos.mpr hd
      nlinarith [hg.2]
    exact (mul_pos_iff_of_pos_left G.constant_positive).mp hprod
  refine {
    G with
    constant := M
    constant_positive := hMpos
    real_rate_bounds := ?_
    real_gap_bounds := ?_
    relative_gap_speed := ?_
    reference_jet_bounds := ?_
    gap_jet_bounds := ?_
    angular_width := ?_
    free_path_jets := ?_
    collar_width_lower := ?_
    collar_width_upper := ?_
    side_width_lower := ?_
    good_cost := ?_
    side_buffer := ?_
    exceptional_speed_bound := ?_
    exceptional_large_speed := ?_
    inward_buffer := ?_
  }
  · intro sign j i u hu
    obtain ⟨hlo, hhi⟩ := G.real_rate_bounds sign j i u hu
    have href := G.reference_positive sign j i u hu
    have hlog : 0 ≤ Real.log (P.referenceLog i u) := Real.log_nonneg (by linarith [href])
    have hfactor : 0 ≤ P.referenceLog i u *
        (1 + Real.log (P.referenceLog i u)) ^ G.polylogPower := by
      have hbase : 0 ≤ 1 + Real.log (P.referenceLog i u) := by linarith
      exact mul_nonneg (by linarith [href]) (pow_nonneg hbase _)
    refine ⟨?_, ?_⟩
    · exact (div_le_div_of_nonneg_left (by linarith [href]) G.constant_positive hM).trans hlo
    · calc
        P.rate i u ≤ G.constant * (P.referenceLog i u *
            (1 + Real.log (P.referenceLog i u)) ^ G.polylogPower) := by nlinarith [hhi]
        _ ≤ M * (P.referenceLog i u *
            (1 + Real.log (P.referenceLog i u)) ^ G.polylogPower) :=
          mul_le_mul_of_nonneg_right hM hfactor
        _ = M * P.referenceLog i u *
            (1 + Real.log (P.referenceLog i u)) ^ G.polylogPower := by ring
  · intro sign j i l u hu hil
    obtain ⟨hlo, hhi⟩ := G.real_gap_bounds sign j i l u hu hil
    have hdiff := sub_pos.mpr (G.real_rate_order sign j i l u hu hil)
    let gap := P.referenceLog i u - P.referenceLog l u
    by_cases hgap_nonneg : 0 ≤ gap
    · refine ⟨(div_le_div_of_nonneg_left hgap_nonneg G.constant_positive hM).trans hlo, ?_⟩
      have hhi' : P.rate i u - P.rate l u ≤
          G.constant * (gap * (1 + Real.log gap) ^ G.polylogPower) := by
        simpa [gap, mul_assoc] using hhi
      calc
        P.rate i u - P.rate l u ≤ G.constant *
            (gap * (1 + Real.log gap) ^ G.polylogPower) := hhi'
        _ ≤ M * (gap * (1 + Real.log gap) ^ G.polylogPower) :=
          mul_le_mul_of_nonneg_right hM (hgapFactor sign j i l u hil hu).le
        _ = M * gap * (1 + Real.log gap) ^ G.polylogPower := by ring
    · have hdiv : gap / M ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hgap_nonneg) hMpos.le
      have hdiv' : (P.referenceLog i u - P.referenceLog l u) / M ≤ 0 := by
        simpa [gap] using hdiv
      refine ⟨hdiv'.trans hdiff.le, ?_⟩
      have hhi' : P.rate i u - P.rate l u ≤
          G.constant * (gap * (1 + Real.log gap) ^ G.polylogPower) := by
        simpa [gap, mul_assoc] using hhi
      calc
        P.rate i u - P.rate l u ≤ G.constant *
            (gap * (1 + Real.log gap) ^ G.polylogPower) := hhi'
        _ ≤ M * (gap * (1 + Real.log gap) ^ G.polylogPower) :=
          mul_le_mul_of_nonneg_right hM (hgapFactor sign j i l u hil hu).le
        _ = M * gap * (1 + Real.log gap) ^ G.polylogPower := by ring
  · intro sign j i h u hu
    have hspeed := G.relative_gap_speed sign j i h u hu
    have href := G.reference_positive sign j ⟨i.val + 1, h⟩ u hu
    have hrate := G.real_rate_bounds sign j ⟨i.val + 1, h⟩ u hu
    have hratepos : 0 < P.rate ⟨i.val + 1, h⟩ u :=
      lt_of_lt_of_le (div_pos (by linarith [href]) G.constant_positive) hrate.1
    exact hspeed.trans (mul_le_mul_of_nonneg_right hM hratepos.le)
  · intro sign j i r u hr hrle hu
    have h := G.reference_jet_bounds sign j i r u hr hrle hu
    have href := G.reference_positive sign j i u hu
    have hlog : 0 ≤ Real.log (P.referenceLog i u) := Real.log_nonneg (by linarith [href])
    have hfactor : 0 ≤ P.referenceLog i u *
        (1 + Real.log (P.referenceLog i u)) ^ G.polylogPower := by
      have hbase : 0 ≤ 1 + Real.log (P.referenceLog i u) := by linarith
      exact mul_nonneg (by linarith [href]) (pow_nonneg hbase _)
    calc
      ‖realJet r (fun v => (P.referenceLog i v : ℂ)) u‖ ≤ G.constant *
          (P.referenceLog i u * (1 + Real.log (P.referenceLog i u)) ^ G.polylogPower) := by
        nlinarith [h]
      _ ≤ M * (P.referenceLog i u *
          (1 + Real.log (P.referenceLog i u)) ^ G.polylogPower) :=
        mul_le_mul_of_nonneg_right hM hfactor
      _ = M * P.referenceLog i u *
          (1 + Real.log (P.referenceLog i u)) ^ G.polylogPower := by ring
  · intro sign j i l r u hil hr hrle hu
    have h := G.gap_jet_bounds sign j i l r u hil hr hrle hu
    have hfactor := (hgapFactor sign j i l u hil hu).le
    calc
      ‖realJet r (fun v => ((P.referenceLog i v - P.referenceLog l v : ℝ) : ℂ)) u‖ ≤
          G.constant * ((P.referenceLog i u - P.referenceLog l u) *
            (1 + Real.log (P.referenceLog i u - P.referenceLog l u)) ^ G.polylogPower) := by
        nlinarith [h]
      _ ≤ M * ((P.referenceLog i u - P.referenceLog l u) *
          (1 + Real.log (P.referenceLog i u - P.referenceLog l u)) ^ G.polylogPower) :=
        mul_le_mul_of_nonneg_right hM hfactor
      _ = M * (P.referenceLog i u - P.referenceLog l u) *
          (1 + Real.log (P.referenceLog i u - P.referenceLog l u)) ^ G.polylogPower := by ring
  · intro sign j z hz
    have h := G.angular_width sign j z hz
    have hr := G.rates_positive sign j z.re hz.1
    exact h.trans (div_le_div_of_nonneg_right hM hr.le)
  · intro sign j l r z hjl hr hz
    have h := G.free_path_jets sign j l r z hjl hr hz
    have href := G.reference_positive sign j (F.freeNode l) z.re hz.1
    exact h.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hM (by linarith [href])))
  · intro sign j u hu
    have h := G.collar_width_lower sign j u hu
    have hr := G.rates_positive sign j u hu
    have hden := mul_pos G.constant_positive (pow_pos hr 2)
    have hdenle : G.constant * (P.rate j u) ^ 2 ≤ M * (P.rate j u) ^ 2 :=
      mul_le_mul_of_nonneg_right hM (sq_nonneg _)
    exact (div_le_div_of_nonneg_left (G.epsilon_positive j).le hden hdenle).trans h
  · intro sign j u hu
    have h := G.collar_width_upper sign j u hu
    have hnum := mul_le_mul_of_nonneg_right hM (G.epsilon_positive j).le
    have hquot : (G.constant * G.epsilon j) / (P.rate j u) ^ 2 ≤
        (M * G.epsilon j) / (P.rate j u) ^ 2 :=
      div_le_div_of_nonneg_right hnum (sq_nonneg _)
    exact h.trans hquot
  · intro sign j u hu
    have h := G.side_width_lower sign j u hu
    have href := G.reference_positive sign j j u hu
    have hr := G.rates_positive sign j u hu
    have hbase : 0 < 1 + P.referenceLog j u := by linarith
    have hpow : 0 < (1 + P.referenceLog j u) ^ G.bufferPower := pow_pos hbase _
    have hden : 0 < G.constant * P.rate j u *
        (1 + P.referenceLog j u) ^ G.bufferPower :=
      mul_pos (mul_pos G.constant_positive hr) hpow
    have hdenle : G.constant * P.rate j u *
        (1 + P.referenceLog j u) ^ G.bufferPower ≤ M * P.rate j u *
          (1 + P.referenceLog j u) ^ G.bufferPower := by
      have hp : 0 ≤ P.rate j u * (1 + P.referenceLog j u) ^ G.bufferPower :=
        mul_nonneg hr.le (pow_nonneg (by linarith) _)
      nlinarith
    exact (one_div_le_one_div_of_le hden hdenle).trans h
  · intro sign j z hz
    have h := G.good_cost sign j z hz
    have hr := G.rates_positive sign j z.re hz.1.1
    have hjoin : 0 ≤ G.epsilon j * P.joinCost j z.re := by
      have hpositive : 0 < P.joinCost j z.re := by
        unfold FreePath.joinCost FreePath.scale
        exact div_pos (Real.exp_pos _) hr
      exact mul_nonneg (G.epsilon_positive j).le hpositive.le
    calc
      ((G.determination sign j).scale j z).re ≤ G.constant *
          (G.epsilon j * P.joinCost j z.re) := by simpa [mul_assoc] using h
      _ ≤ M * (G.epsilon j * P.joinCost j z.re) :=
        mul_le_mul_of_nonneg_right hM hjoin
      _ = M * G.epsilon j * P.joinCost j z.re := by ring
  · intro sign j z hz
    have h := G.side_buffer sign j z hz
    have href := G.reference_positive sign j j z.re hz.1.1
    have hpow : 0 < Real.rpow (P.referenceLog j z.re) (G.sidePower + 1) :=
      Real.rpow_pos_of_pos (by linarith [href]) _
    have hden : 0 < G.constant * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1) :=
      mul_pos G.constant_positive hpow
    have hdenle : G.constant * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1) ≤
        M * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1) :=
      mul_le_mul_of_nonneg_right hM hpow.le
    have hscale : 0 ≤ P.scale j z.re := by
      unfold FreePath.scale
      exact (Real.exp_pos _).le
    have hdiv := div_le_div_of_nonneg_left hscale hden hdenle
    calc
      G.sideWeight * (∑ i ∈ Finset.univ.filter (j < ·),
          ((G.determination sign j).scale i z).re) +
          P.scale j z.re / (M * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1))
        ≤ G.sideWeight * (∑ i ∈ Finset.univ.filter (j < ·),
          ((G.determination sign j).scale i z).re) +
          P.scale j z.re / (G.constant * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1)) :=
            add_le_add le_rfl hdiv
      _ ≤ ((G.determination sign j).scale j z).re := h
  · intro sign j hj z hz
    have h := G.exceptional_speed_bound sign j hj z hz
    have he := enteringExceptional_nonneg_local P j
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hM he) le_rfl)
  · intro sign j hj u hu hlarge
    have hOld : G.constant < P.enteringExceptional j := lt_of_le_of_lt hM hlarge
    have h := G.exceptional_large_speed sign j hj u hu hOld
    exact (div_le_div_of_nonneg_left (by positivity) G.constant_positive hM).trans h
  · intro sign j z hz hbelow
    have h := G.inward_buffer sign j z hz hbelow
    have href := G.reference_positive sign j j z.re hz.1
    have hpow : 0 < Real.rpow (P.referenceLog j z.re) (G.sidePower + 1) :=
      Real.rpow_pos_of_pos (by linarith [href]) _
    have hden : 0 < G.constant * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1) :=
      mul_pos G.constant_positive hpow
    have hdenle : G.constant * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1) ≤
        M * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1) :=
      mul_le_mul_of_nonneg_right hM hpow.le
    have hscale : 0 ≤ P.scale j z.re := by
      unfold FreePath.scale
      exact (Real.exp_pos _).le
    have hdiv := div_le_div_of_nonneg_left hscale hden hdenle
    calc
      G.sideWeight * (∑ i ∈ Finset.univ.filter (j < ·),
          ((G.determination sign j).scale i z).re) +
          P.scale j z.re / (M * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1))
        ≤ G.sideWeight * (∑ i ∈ Finset.univ.filter (j < ·),
          ((G.determination sign j).scale i z).re) +
          P.scale j z.re / (G.constant * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1)) :=
            add_le_add le_rfl hdiv
      _ ≤ ((G.determination sign j).scale j z).re := h


end Hilbert16.TerminalAtlas.InitialChartData.Retained
