import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagContours.PhaseRoot
import Hilbert16.OneRateLayers.PathSupply.Pending.BandRoomCut
import Hilbert16.OneRateLayers.PathSupply.Pending.GeometryWithRooms
/-! # Quantitative parameters of smaller chart rooms -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.InversePackets.DatumEstimates.ControlledResponse
open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply

/-- Positive continuous widths and lower cuts for the fixed angular rooms.
Source: 02-flags.tex:581–634; 04-calculus.tex:46–77. -/
theorem chartCut_parameters {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) :
    ∃ (lam w : Fin m → ℝ → ℝ) (lo : Bool → Fin m → ℝ → ℝ),
      (∀ j, Continuous (w j)) ∧ (∀ sign j, Continuous (lo sign j)) ∧
      (∀ j u, 0 < lam j u) ∧ (∀ j u, 0 < w j u) ∧
      (∀ sign j u, G.commonStart < u → w j u ≤ (G.room sign j).sideWidth u) ∧
      (∀ sign j u, G.commonStart < u →
        lo sign j u < (G.room sign j).good u - (G.room sign j).collarWidth u) ∧
      (∀ (sign : Bool) j u, G.commonStart < u → lam j u = P.rate j u) ∧
      (∀ (sign : Bool) j u, G.commonStart < u →
        w j u = 1 / (G.constant * P.rate j u *
          (1 + P.referenceLog j u) ^ max G.bufferPower 6)) ∧
      (∀ sign j u, G.commonStart < u → lo sign j u =
        if j.val = 0 then -(1 / P.rate j u) else (G.room sign j).lower u) := by
  let bp : ℕ := max G.bufferPower 6
  let lam : Fin m → ℝ → ℝ := fun j u => max (P.rate j u) (1 / G.constant)
  let w : Fin m → ℝ → ℝ := fun j u =>
    1 / (G.constant * lam j u * (max (1 + P.referenceLog j u) 1) ^ bp)
  let lo : Bool → Fin m → ℝ → ℝ := fun sign j u =>
    if j.val = 0 then -(1 / lam j u) else (G.room sign j).lower u
  have hbp : G.bufferPower ≤ bp := by
    dsimp [bp]
    exact le_max_left _ _
  have hlamcont (j : Fin m) : Continuous (lam j) := by
    dsimp [lam]
    exact (Hilbert16.FlagContours.rate_continuous P j).max continuous_const
  have hlampos (j : Fin m) (u : ℝ) : 0 < lam j u := by
    dsimp [lam]
    exact lt_of_lt_of_le (div_pos one_pos G.constant_positive) (le_max_right _ _)
  have hbasecont (j : Fin m) : Continuous (fun u => max (1 + P.referenceLog j u) 1) := by
    exact (continuous_const.add (P.referenceLog_smooth j).continuous).max continuous_const
  have hdencont (j : Fin m) :
      Continuous (fun u => G.constant * lam j u * (max (1 + P.referenceLog j u) 1) ^ bp) := by
    exact (continuous_const.mul (hlamcont j)).mul ((hbasecont j).pow bp)
  have hdenpos (j : Fin m) (u : ℝ) :
      0 < G.constant * lam j u * (max (1 + P.referenceLog j u) 1) ^ bp := by
    have hbase : 0 < max (1 + P.referenceLog j u) 1 :=
      lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    exact mul_pos (mul_pos G.constant_positive (hlampos j u)) (pow_pos hbase bp)
  have hwcont (j : Fin m) : Continuous (w j) := by
    dsimp [w]
    exact continuous_const.div (hdencont j) (fun u => (hdenpos j u).ne')
  have hloCont (sign : Bool) (j : Fin m) : Continuous (lo sign j) := by
    by_cases hj : j.val = 0
    · simp only [lo, hj, ↓reduceIte]
      exact (continuous_const.div (hlamcont j) (fun u => (hlampos j u).ne')).neg
    · simp only [lo, hj, ↓reduceIte]
      exact (G.room sign j).continuous_lower
  have hbaseEq (sign : Bool) (j : Fin m) (u : ℝ)
      (hu : G.commonStart < u) : max (1 + P.referenceLog j u) 1 = 1 + P.referenceLog j u := by
    apply max_eq_left
    have hroom : (G.room sign j).start < u := by rw [G.common_start]; exact hu
    have hlog := G.reference_positive sign j j u hroom
    linarith
  have hlamEq (sign : Bool) (j : Fin m) (u : ℝ)
      (hu : G.commonStart < u) : lam j u = P.rate j u := by
    have hroom : (G.room sign j).start < u := by rw [G.common_start]; exact hu
    have hlog := G.reference_positive sign j j u hroom
    have hrate := (G.real_rate_bounds sign j j u hroom).1
    have hdiv : 1 / G.constant < P.referenceLog j u / G.constant :=
      div_lt_div_of_pos_right hlog G.constant_positive
    dsimp [lam]
    exact max_eq_left (hdiv.le.trans hrate)
  have hwpos (j : Fin m) (u : ℝ) : 0 < w j u := by
    dsimp [w]
    exact div_pos one_pos (hdenpos j u)
  have hwle (sign : Bool) (j : Fin m) (u : ℝ) (hu : G.commonStart < u) :
      w j u ≤ (G.room sign j).sideWidth u := by
    have hroom : (G.room sign j).start < u := by rw [G.common_start]; exact hu
    have hlog := G.reference_positive sign j j u hroom
    have hrate := (G.real_rate_bounds sign j j u hroom).1
    have hratePos := G.rates_positive sign j u hroom
    have hpow : (1 + P.referenceLog j u) ^ G.bufferPower ≤
        (1 + P.referenceLog j u) ^ bp :=
      pow_le_pow_right₀ (by linarith) hbp
    have hden : G.constant * P.rate j u * (1 + P.referenceLog j u) ^ G.bufferPower ≤
        G.constant * P.rate j u * (1 + P.referenceLog j u) ^ bp :=
      mul_le_mul_of_nonneg_left hpow (mul_nonneg G.constant_positive.le hratePos.le)
    have hrecip :
        1 / (G.constant * P.rate j u * (1 + P.referenceLog j u) ^ bp) ≤
          1 / (G.constant * P.rate j u * (1 + P.referenceLog j u) ^ G.bufferPower) :=
      one_div_le_one_div_of_le
        (mul_pos (mul_pos G.constant_positive hratePos) (pow_pos (by linarith) _)) hden
    dsimp [w]
    rw [hlamEq sign j u hu, hbaseEq sign j u hu]
    exact hrecip.trans (G.side_width_lower sign j u hroom)
  have hlolt (sign : Bool) (j : Fin m) (u : ℝ) (hu : G.commonStart < u) :
      lo sign j u < (G.room sign j).good u - (G.room sign j).collarWidth u := by
    have hroom : (G.room sign j).start < u := by rw [G.common_start]; exact hu
    by_cases hj : j.val = 0
    · have hc := (G.room sign j).collar_small u hroom
      have hgood : 0 < (G.room sign j).good u - (G.room sign j).collarWidth u := by
        linarith
      have hnegative : -(1 / lam j u) < 0 := neg_lt_zero.mpr (one_div_pos.mpr (hlampos j u))
      simpa [lo, hj] using hnegative.trans hgood
    · have hord := (G.room sign j).ordered u hroom
      simpa [lo, hj] using hord.1
  refine ⟨lam, w, lo, hwcont, hloCont, hlampos, hwpos, hwle, hlolt, hlamEq, ?_, ?_⟩
  · intro sign j u hu
    dsimp [w, bp]
    rw [hlamEq sign j u hu, hbaseEq sign j u hu]
  · intro sign j u hu
    dsimp [lo]
    rw [hlamEq sign j u hu]

end Hilbert16.InversePackets.DatumEstimates.ControlledResponse
