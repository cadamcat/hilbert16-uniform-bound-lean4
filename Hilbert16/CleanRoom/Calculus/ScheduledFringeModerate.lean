import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledFringeMass
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialLogPerturbation
import Hilbert16.Separation.SmallReferenceTaylor
/-! # Cutoff logarithms of moderate size

When the earlier reference is at most the fourth power of the
present one, the polylogarithmic factor in the gap speed is
absorbed by the present speed.
Source: `02-flags.tex:305–336`, `03-separation.tex:959–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

private theorem moderateSpeed {K D : ℝ} (pos : 0 < K) (bound : 0 < D) (N : ℕ) :
    ∃ t : ℝ, 1 ≤ t ∧ ∀ f g r a : ℝ, t ≤ f → 1 ≤ g → g ≤ f ^ 4 → 0 < r → f / D ≤ r →
      a ≤ D * g * (1 + Real.log g) ^ N → K / r * a ≤ g := by
  obtain ⟨t, high, pay⟩ := exists_polylog_linear_threshold
    (by positivity : 0 < K * D * 4 ^ N) (one_div_pos.mpr bound) N
  refine ⟨t, high, ?_⟩
  intro f g r a hf hg small speed low gap
  have f0 := zero_lt_one.trans_le (high.trans hf)
  have g0 := zero_lt_one.trans_le hg
  have le := Real.log_le_log g0 small
  rw [Real.log_pow, Nat.cast_ofNat] at le
  have lg := Real.log_nonneg hg
  have poly := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + Real.log g)
    (by linarith : 1 + Real.log g ≤ 4 * (1 + Real.log f)) N
  rw [mul_pow] at poly
  have price := pay f hf
  rw [one_div, inv_mul_eq_div] at price
  rw [div_mul_eq_mul_div, div_le_iff₀ speed]
  calc
    _ ≤ K * (D * g * (4 ^ N * (1 + Real.log f) ^ N)) :=
      mul_le_mul_of_nonneg_left (gap.trans (mul_le_mul_of_nonneg_left poly (by positivity))) pos.le
    _ = g * (K * D * 4 ^ N * (1 + Real.log f) ^ N) := by ring
    _ ≤ g * r := mul_le_mul_of_nonneg_left (price.trans low) g0.le

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {K : ℝ}

set_option maxHeartbeats 1300000 in
theorem fringeModerate (A : ControlledPacketTests F b R ι) (pos : 0 < K) :
    ∃ H, CommonFar A H ∧ ∀ i u, (A.test i).geometry.commonStart < u → H.Ready (A.test i).path u →
      let P := (A.test i).path
      ∀ j r : Fin m, r ≤ j → P.referenceLog r u ≤ P.referenceLog j u ^ 4 →
        P.referenceLog j u - K ≤ P.referenceLog r u - K / P.rate j u * P.rate r u := by
  obtain ⟨t, high, pay⟩ := moderateSpeed pos A.commonBound_positive A.polylogBound
  obtain ⟨H, common, late⟩ := controlledFamily_lateFloors A t zero_lt_one
  refine ⟨H, common, ?_⟩
  intro i u past ready P j r before small
  let G := (A.test i).geometry
  have start : (G.room true j).start < u := by rw [G.common_start]; exact past
  have speed := G.rates_positive true j u start
  rcases before.eq_or_lt with rfl | lt
  · rw [div_mul_cancel₀ _ speed.ne']
  obtain ⟨_, large, gaps⟩ := late i u (G.path_start.trans_lt past) ready
  have hj := (large j).1
  have f := zero_le_one.trans (high.trans hj)
  let g := P.referenceLog r u - P.referenceLog j u
  have ge : 1 ≤ g := high.trans (gaps r j lt)
  have g0 := zero_le_one.trans ge
  have lg : 1 ≤ 1 + Real.log g := le_add_of_nonneg_right (Real.log_nonneg ge)
  have upper : P.rate r u - P.rate j u ≤ A.commonBound * g * (1 + Real.log g) ^ A.polylogBound :=
    (G.real_gap_bounds true j r j u start lt).2.trans
      (mul_le_mul (mul_le_mul_of_nonneg_right (A.geometry_bound i) g0)
        (pow_le_pow_right₀ lg (A.polylog_bound i)) (pow_nonneg (zero_le_one.trans lg) _)
        (mul_nonneg A.commonBound_positive.le g0))
  have lower := (div_le_div_of_nonneg_left f G.constant_positive (A.geometry_bound i)).trans
    (G.real_rate_bounds true j j u start).1
  have bd := pay _ g _ _ hj ge ((sub_le_self _ f).trans small) speed lower upper
  change K / P.rate j u * (P.rate r u - P.rate j u) ≤ P.referenceLog r u - P.referenceLog j u at bd
  rw [mul_sub, div_mul_cancel₀ _ speed.ne'] at bd
  linarith

#print axioms fringeModerate

end Hilbert16.CleanRoom.Route
