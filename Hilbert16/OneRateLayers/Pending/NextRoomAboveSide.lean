import Hilbert16.Blueprint.FlagGeometry
/-!
# The short room above a side lies in the next band room
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/- Proof sketch. Let `u := z.re` (`commonStart < u` from `hz.1`, `common_start`), `j' := ⟨j+1, hj⟩`, `h := signedHeight sign z`. Side widths: `sideWidth_j ≤ 2/(C Λ_j (1+L_j)^bp) ≤ 2/(C Λ_j' (1+L_j')^bp) ≤ 2 sideWidth_j'` (`hsw`, `Λ_j' < Λ_j` by `real_rate_order`, `rates_positive`, `hL`, `1 ≤ 1 + L` by `reference_positive`, `side_width_lower` for `j'`, `constant_positive`; `div_le_div_of_nonneg_left`, `pow_le_pow_left`). Upper: `h < upper_j ≤ side_j + 2 sideWidth_j < (good_j' - collar_j') + 2 sideWidth_j'` (`contours_nested sign j hj u`) `< side_j' + sideWidth_j' < upper_j'` (`ordered` for `j'`). Lower: `entering_boundary sign j' (by simp) u` gives `lower_j' = good_j - collar_j` (the index `⟨j'.val - 1, _⟩ = j` by `Fin.ext`), and `good_j - collar_j < side_j < h` (`ordered`, `side_positive`, `collar_positive`, `hside`). Start: `common_start`. -/
/-- A point of a band room above its side, in a room ending within twice the side width, lies in the next band room when the next side width is at least half of the current one's maximal size. -/
theorem mem_nextRoom_of_aboveSide (G : AngularGeometry P) {sign : Bool} {j : Fin m}
    (hj : j.val + 1 < m) {z : ℂ} (hz : z ∈ (G.room sign j).domain)
    (hside : (G.room sign j).side z.re < signedHeight sign z)
    (hup : (G.room sign j).upper z.re ≤
      (G.room sign j).side z.re + 2 * (G.room sign j).sideWidth z.re)
    (hsw : (G.room sign j).sideWidth z.re ≤
      2 / (G.constant * P.rate j z.re * (1 + P.referenceLog j z.re) ^ G.bufferPower))
    (hL : P.referenceLog ⟨j.val + 1, hj⟩ z.re ≤ P.referenceLog j z.re) :
    z ∈ (G.room sign ⟨j.val + 1, hj⟩).domain := by
  have hstart : (G.room sign j).start < z.re := hz.1
  have hcs : (G.room sign ⟨j.val + 1, hj⟩).start = (G.room sign j).start := by
    rw [G.common_start sign ⟨j.val + 1, hj⟩, G.common_start sign j]
  have hstart' : (G.room sign ⟨j.val + 1, hj⟩).start < z.re := by
    rw [hcs]; exact hstart
  have hcommon : G.commonStart < z.re := by
    rw [← G.common_start sign j]; exact hstart
  have hjj' : j < (⟨j.val + 1, hj⟩ : Fin m) := by
    show j.val < j.val + 1
    omega
  -- Side widths: the next room's side width is at least half the current one's bound.
  have hrate : 0 < P.rate j z.re := G.rates_positive sign j z.re hstart
  have hrate' : 0 < P.rate ⟨j.val + 1, hj⟩ z.re :=
    G.rates_positive sign ⟨j.val + 1, hj⟩ z.re hstart'
  have hrate_lt : P.rate ⟨j.val + 1, hj⟩ z.re < P.rate j z.re :=
    G.real_rate_order sign j j ⟨j.val + 1, hj⟩ z.re hstart hjj'
  have hbase' : 0 < 1 + P.referenceLog ⟨j.val + 1, hj⟩ z.re := by
    have := G.reference_positive sign j ⟨j.val + 1, hj⟩ z.re hstart
    linarith
  have hpow : (1 + P.referenceLog ⟨j.val + 1, hj⟩ z.re) ^ G.bufferPower ≤
      (1 + P.referenceLog j z.re) ^ G.bufferPower :=
    pow_le_pow_left₀ hbase'.le (by linarith) _
  have hD : G.constant * P.rate ⟨j.val + 1, hj⟩ z.re *
      (1 + P.referenceLog ⟨j.val + 1, hj⟩ z.re) ^ G.bufferPower ≤
      G.constant * P.rate j z.re * (1 + P.referenceLog j z.re) ^ G.bufferPower :=
    mul_le_mul (mul_le_mul_of_nonneg_left hrate_lt.le G.constant_positive.le) hpow
      (pow_nonneg hbase'.le _) (mul_pos G.constant_positive hrate).le
  have hDpos : 0 < G.constant * P.rate ⟨j.val + 1, hj⟩ z.re *
      (1 + P.referenceLog ⟨j.val + 1, hj⟩ z.re) ^ G.bufferPower :=
    mul_pos (mul_pos G.constant_positive hrate') (pow_pos hbase' _)
  have hdiv : 2 / (G.constant * P.rate j z.re * (1 + P.referenceLog j z.re) ^ G.bufferPower) ≤
      2 / (G.constant * P.rate ⟨j.val + 1, hj⟩ z.re *
        (1 + P.referenceLog ⟨j.val + 1, hj⟩ z.re) ^ G.bufferPower) :=
    div_le_div_of_nonneg_left (by norm_num) hDpos hD
  have hlow_w := G.side_width_lower sign ⟨j.val + 1, hj⟩ z.re hstart'
  have hsw' : (G.room sign j).sideWidth z.re ≤
      2 * (G.room sign ⟨j.val + 1, hj⟩).sideWidth z.re := by
    have h2 : 2 / (G.constant * P.rate ⟨j.val + 1, hj⟩ z.re *
        (1 + P.referenceLog ⟨j.val + 1, hj⟩ z.re) ^ G.bufferPower) =
        2 * (1 / (G.constant * P.rate ⟨j.val + 1, hj⟩ z.re *
          (1 + P.referenceLog ⟨j.val + 1, hj⟩ z.re) ^ G.bufferPower)) := by
      ring
    linarith
  -- Interval facts of the two rooms at the point.
  have hlow_eq : (G.room sign ⟨j.val + 1, hj⟩).lower z.re =
      (G.room sign j).good z.re - (G.room sign j).collarWidth z.re :=
    G.entering_boundary sign ⟨j.val + 1, hj⟩ (Nat.succ_pos _) z.re hcommon
  have hnest := G.contours_nested sign j hj z.re hcommon
  have hord := (G.room sign j).ordered z.re hstart
  have hord' := (G.room sign ⟨j.val + 1, hj⟩).ordered z.re hstart'
  have hcolj : 0 < (G.room sign j).collarWidth z.re :=
    (G.room sign j).collar_positive z.re hstart
  have hswj : 0 < (G.room sign j).sideWidth z.re :=
    (G.room sign j).side_positive z.re hstart
  have hcol' : 0 < (G.room sign ⟨j.val + 1, hj⟩).collarWidth z.re :=
    (G.room sign ⟨j.val + 1, hj⟩).collar_positive z.re hstart'
  have hz2 : signedHeight sign z < (G.room sign j).upper z.re := hz.2.2
  show (G.room sign ⟨j.val + 1, hj⟩).start < z.re ∧
    (G.room sign ⟨j.val + 1, hj⟩).lower z.re < signedHeight sign z ∧
    signedHeight sign z < (G.room sign ⟨j.val + 1, hj⟩).upper z.re
  refine ⟨hstart', ?_, ?_⟩
  · linarith [hord.2.1]
  · linarith [hord'.2.1, hord'.2.2]

end Hilbert16.OneRateLayers
