import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.AuxiliaryBandNesting
import Hilbert16.ChartRoomContinuation.AuxiliaryGoodSmooth
import Hilbert16.FlagContours.Band
import Hilbert16.FlagContours.Nesting
import Hilbert16.FlagContours.PhaseRoot
import Hilbert16.FlagContours.Regime
import Hilbert16.FlagContours.Room
import Hilbert16.FlagContours.RoomEst
import Hilbert16.FlagContours.Rooms
import Hilbert16.FlagContours.Slice
import Hilbert16.FlagContours.Trig
/-! # Signed rooms with increased good-contour cosine levels -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FlagContours.Setup

open Hilbert16.Blueprint Set
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start} (T : Setup H)

private theorem auxiliary_level_range (j : Fin m) {u : ℝ} (hu : T.S0 < u) :
    0 < 2 * T.ε j / P.rate j u ∧ 2 * T.ε j / P.rate j u < 1 := by
  have rate := (T.reg hu).rate_pos' j
  refine ⟨div_pos (mul_pos two_pos (T.ε_pos j)) rate, (div_lt_one rate).2 ?_⟩
  linarith [(T.hε j).2, T.rate_ge_50 hu j]

private theorem exists_auxiliaryGood (sign : Bool) (j : Fin m) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Ioi T.S0) ∧ ∀ u, T.S0 < u →
      0 < g u ∧ g u < 2 / P.rate j u ∧
        th (D sign j) sign j u (g u) = Real.arccos (2 * T.ε j / P.rate j u) := by
  refine phase_root H T.hw sign j T.hS0 (fun u hu => (T.err_le hu).trans (by norm_num))
    (Real.continuous_arccos.comp_continuousOn ?_) ?_
  · exact continuousOn_const.div (rate_continuous P j).continuousOn
      (fun u hu => ((T.reg hu).rate_pos' j).ne')
  · intro u hu
    obtain ⟨pos, ltOne⟩ := T.auxiliary_level_range j hu
    exact ⟨Real.arccos_pos.2 ltOne, Real.arccos_le_pi_div_two.2 pos.le⟩

/-- The good contour with twice the base cosine level. -/
def auxiliaryGood (sign : Bool) (j : Fin m) : ℝ → ℝ := (T.exists_auxiliaryGood sign j).choose

theorem auxiliaryGood_spec (sign : Bool) (j : Fin m) {u : ℝ} (hu : T.S0 < u) :
    0 < T.auxiliaryGood sign j u ∧ T.auxiliaryGood sign j u < 2 / P.rate j u ∧
      th (D sign j) sign j u (T.auxiliaryGood sign j u) =
        Real.arccos (2 * T.ε j / P.rate j u) :=
  (T.exists_auxiliaryGood sign j).choose_spec.2 u hu

theorem auxiliaryGood_continuousOn (sign : Bool) (j : Fin m) :
    ContinuousOn (T.auxiliaryGood sign j) (Ioi T.S0) :=
  (T.exists_auxiliaryGood sign j).choose_spec.1

theorem auxiliaryGood_smooth (sign : Bool) (j : Fin m) :
    ContDiffOn ℝ (⊤ : ℕ∞) (T.auxiliaryGood sign j) (Ioi T.S0) := by
  apply OneRateLayers.PathSupply.cosineLevel_contDiffOn H sign j (c := 2 * T.ε j) T.hS0
    (T.auxiliaryGood_continuousOn sign j)
  intro u hu
  obtain ⟨pos, top, phase⟩ := T.auxiliaryGood_spec sign j hu
  obtain ⟨levelPos, levelLt⟩ := T.auxiliary_level_range j hu
  refine ⟨in_range (T.reg hu) T.hw ?_, (T.err_le hu).trans_lt (by norm_num),
    levelPos, levelLt, ?_⟩
  · rw [abs_of_pos pos]
    exact top.le
  · rw [phase]
    exact cos_arccos_of levelPos.le levelLt.le

/-- The two contours are separated by more than twice the common collar width. -/
theorem auxiliaryGood_clearance (sign : Bool) (j : Fin m) {u : ℝ} (hu : T.S0 < u) :
    T.auxiliaryGood sign j u + 2 * T.cw j u < T.good sign j u := by
  let L := P.rate j u
  let e := T.ε j
  let g := T.auxiliaryGood sign j u
  let b := T.good sign j u
  have rate : 0 < L := (T.reg hu).rate_pos' j
  have epsilon : 0 < e := T.ε_pos j
  obtain ⟨gPos, gTop, gPhase⟩ := T.auxiliaryGood_spec sign j hu
  obtain ⟨_, levelLt⟩ := T.auxiliary_level_range j hu
  have gAbs : |g| ≤ 2 / L := by
    change 0 < g at gPos
    rw [abs_of_pos gPos]
    exact gTop.le
  have bAbs : |b| ≤ 2 / L := T.abs_lroot_le sign j 0 hu
  have bPhase : th (D sign j) sign j u b = Real.arccos (e / L) :=
    (T.lroot_spec sign j 0 hu).2.2
  have hlt : e / L < 2 * e / L := by
    rw [div_lt_div_iff_of_pos_right rate]
    linarith
  have margin := arccos_sub_arccos (div_pos epsilon rate).le hlt.le levelLt.le
  have phaseAdvance : e / L ≤ th (D sign j) sign j u b - th (D sign j) sign j u g := by
    rw [bPhase, show th (D sign j) sign j u g = Real.arccos (2 * e / L) from gPhase]
    rwa [show 2 * e / L - e / L = e / L by ring] at margin
  have order : g < b := (T.th_lt_iff hu sign (le_refl j) gAbs bAbs).mp
    (sub_pos.mp ((div_pos epsilon rate).trans_le phaseAdvance))
  have slope := (th_diff_bounds (T.reg hu) T.hw sign (le_refl j) order.le gAbs bAbs).2
  have err : 1 + H.error.value u ≤ 101 / 100 := by linarith [T.err_le hu]
  have upper : th (D sign j) sign j u b - th (D sign j) sign j u g ≤ (101 / 100) * L * (b - g) :=
    slope.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right err rate.le)
      (sub_nonneg.mpr order.le))
  by_contra! h
  change b ≤ g + 2 * T.cw j u at h
  have height : b - g ≤ 2 * T.cw j u := by linarith only [h]
  have phaseSmall : (101 / 100) * L * (b - g) ≤ (101 / 200) * (e / L) := by
    calc
      _ ≤ (101 / 100) * L * (2 * T.cw j u) := mul_le_mul_of_nonneg_left height (by positivity)
      _ = _ := by
        change (101 / 100 : ℝ) * L * (2 * (e / (4 * L ^ 2))) = (101 / 200) * (e / L)
        field_simp
        norm_num
  linarith only [phaseAdvance, upper, phaseSmall, div_pos epsilon rate]

theorem auxiliaryGood_edge (sign : Bool) (j : Fin m) {u : ℝ} (hu : T.S0 < u) :
    (98 / 100) / P.rate j u ≤ T.auxiliaryGood sign j u - T.cw j u := by
  obtain ⟨pos, top, phase⟩ := T.auxiliaryGood_spec sign j hu
  exact (T.auxiliary_collar_lower sign j hu pos top.le phase).1

theorem auxiliaryUpr_lt_next (hc : BandCompatible H T.S0) (sign : Bool) (j : Fin m)
    (hj : j.val + 1 < m) {u : ℝ} (hu : T.S0 < u) :
    T.upr sign j u < T.auxiliaryGood sign ⟨j.val + 1, hj⟩ u - T.cw ⟨j.val + 1, hj⟩ u := by
  obtain ⟨pos, top, phase⟩ := T.auxiliaryGood_spec sign ⟨j.val + 1, hj⟩ hu
  exact T.upr_lt_auxiliary_next hc sign j hj hu pos top.le phase

/-- The root lower edge is fixed. Each later edge starts at the preceding auxiliary collar. -/
def auxiliaryLower (sign : Bool) (j : Fin m) (u : ℝ) : ℝ :=
  if h : j.val = 0 then -(T.good sign j u / 4)
  else T.auxiliaryGood sign ⟨j.val - 1, by omega⟩ u - T.cw ⟨j.val - 1, by omega⟩ u

private theorem auxiliaryLower_continuousOn (sign : Bool) (j : Fin m) :
    ContinuousOn (T.auxiliaryLower sign j) (Ioi T.S0) := by
  unfold auxiliaryLower
  by_cases h : j.val = 0
  · simp only [h, dite_true]
    exact ((T.good_cont sign j).div_const 4).neg
  · simp only [h, dite_false]
    exact (T.auxiliaryGood_continuousOn sign _).sub (T.cw_cont _)

private theorem auxiliaryLower_lt_edge (hc : BandCompatible H T.S0) (sign : Bool)
    (j : Fin m) {u : ℝ} (hu : T.S0 < u) :
    T.auxiliaryLower sign j u < T.auxiliaryGood sign j u - T.cw j u := by
  unfold auxiliaryLower
  by_cases h : j.val = 0
  · rw [dite_eq_left h]
    have rate := (T.reg hu).rate_pos' j
    have edge := T.auxiliaryGood_edge sign j hu
    have edgePos : 0 < T.auxiliaryGood sign j u - T.cw j u :=
      (div_pos (by norm_num) rate).trans_le edge
    linarith [T.good_pos sign j hu]
  · rw [dite_eq_right h]
    let i : Fin m := ⟨j.val - 1, by omega⟩
    change T.auxiliaryGood sign i u - T.cw i u < _
    have hi : i.val + 1 < m := by dsimp [i]; omega
    have eq : (⟨i.val + 1, hi⟩ : Fin m) = j := by apply Fin.ext; dsimp [i]; omega
    have nest := T.auxiliaryUpr_lt_next hc sign i hi hu
    rw [eq] at nest
    have g := T.auxiliaryGood_clearance sign i hu
    have gSide := T.v1_sub_good sign i hu
    have side := (T.side_spec sign i hu).1
    have room := T.side_lt_v2 sign i hu
    linarith [T.cw_pos i hu, T.sw_pos i hu]

/-- A signed room with a doubled good-contour level and the original side and widths. -/
def auxiliaryRoom (hc : BandCompatible H T.S0) {S : ℝ} (hS : T.S0 < S)
    (sign : Bool) (j : Fin m) : BandRoom sign where
  start := S
  lower := frz (T.auxiliaryLower sign j) S
  good := frz (T.auxiliaryGood sign j) S
  side := frz (T.side sign j) S
  upper := frz (T.upr sign j) S
  collarWidth := T.cw j
  sideWidth := T.sw j
  continuous_lower := frz_continuous (T.auxiliaryLower_continuousOn sign j) hS
  continuous_good := frz_continuous (T.auxiliaryGood_continuousOn sign j) hS
  continuous_side := frz_continuous (T.side_cont sign j) hS
  continuous_upper := frz_continuous (T.upr_cont sign j) hS
  smooth_good := ((T.auxiliaryGood_smooth sign j).mono (Ioi_subset_Ioi hS.le)).congr
    (fun _ hu => frz_of_le (le_of_lt hu))
  collar_positive := fun _ hu => T.cw_pos j (hS.trans hu)
  side_positive := fun _ hu => T.sw_pos j (hS.trans hu)
  collar_small := fun u hu => by
    rw [frz_of_le hu.le]
    have late := hS.trans hu
    let L := P.rate j u
    have base := (T.good_bounds sign j late).2
    have edge := T.auxiliaryGood_edge sign j late
    change T.good sign j u < 2 / L at base
    change (98 / 100) / L ≤ _ at edge
    rw [show 2 / L = 2 * (1 / L) by ring] at base
    rw [show (98 / 100) / L = (98 / 100) * (1 / L) by ring] at edge
    have invPos : 0 < 1 / L := one_div_pos.mpr ((T.reg late).rate_pos' j)
    exact ⟨(T.auxiliaryGood_spec sign j late).1,
      by linarith only [base, edge, invPos, T.cw_small sign j late]⟩
  ordered := fun _ hu => by
    simp only [frz_of_le hu.le]
    have late := hS.trans hu
    refine ⟨T.auxiliaryLower_lt_edge hc sign j late, ?_, ?_⟩
    · linarith [T.auxiliaryGood_clearance sign j late, T.v1_sub_good sign j late,
        (T.side_spec sign j late).1, T.cw_pos j late]
    · linarith [(T.side_spec sign j late).2.1, T.v2_add_sw sign j late]

/-- Points in an auxiliary room lie in the same interval on which the base
barrier and its buffer were established. -/
theorem mem_auxiliaryRoom (hc : BandCompatible H T.S0) {S : ℝ} (hS : T.S0 < S)
    {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (T.auxiliaryRoom hc hS sign j).domain) :
    S < z.re ∧ T.S0 < z.re ∧ T.auxiliaryLower sign j z.re < signedHeight sign z ∧
      T.InRoom sign j z.re (signedHeight sign z) := by
  obtain ⟨hr, hlo, hup⟩ := hz
  have after : S < z.re := hr
  have late := hS.trans after
  simp only [auxiliaryRoom, frz_of_le after.le] at hlo hup
  refine ⟨after, late, hlo, ⟨?_, hup⟩⟩
  suffices -(T.good sign j z.re / 4) ≤ T.auxiliaryLower sign j z.re from this.trans hlo.le
  unfold auxiliaryLower
  split
  · rfl
  · have edge := T.auxiliaryGood_edge sign ⟨j.val - 1, by omega⟩ late
    have rate := (T.reg late).rate_pos' ⟨j.val - 1, by omega⟩
    have edgePos := (div_pos (show (0 : ℝ) < 98 / 100 by norm_num) rate).trans_le edge
    linarith [T.good_pos sign j late]

/-- Inside the preceding auxiliary room, the next room begins exactly at the
preceding lower collar edge. -/
theorem mem_auxiliaryRoom_next_iff (hc : BandCompatible H T.S0) {S : ℝ} (hS : T.S0 < S)
    {sign : Bool} {i : Fin m} (hi : i.val + 1 < m) {z : ℂ}
    (hz : z ∈ (T.auxiliaryRoom hc hS sign i).domain) :
    z ∈ (T.auxiliaryRoom hc hS sign ⟨i.val + 1, hi⟩).domain ↔
      T.auxiliaryGood sign i z.re - T.cw i z.re < signedHeight sign z := by
  let j : Fin m := ⟨i.val + 1, hi⟩
  obtain ⟨after, late, _, _, top⟩ := T.mem_auxiliaryRoom hc hS hz
  have nonzero : j.val ≠ 0 := by dsimp [j]; omega
  have pred : (⟨j.val - 1, by omega⟩ : Fin m) = i := by
    apply Fin.ext
    dsimp [j]
  have lower : T.auxiliaryLower sign j z.re = T.auxiliaryGood sign i z.re - T.cw i z.re := by
    rw [auxiliaryLower, dite_eq_right nonzero, pred]
  change (S < z.re ∧ frz (T.auxiliaryLower sign j) S z.re < signedHeight sign z ∧
    signedHeight sign z < frz (T.upr sign j) S z.re) ↔ _
  rw [frz_of_le after.le, frz_of_le after.le, lower]
  refine ⟨fun h => h.2.1, fun h => ⟨after, h, ?_⟩⟩
  have ordered := (T.auxiliaryRoom hc hS sign j).ordered z.re after
  simp only [auxiliaryRoom, frz_of_le after.le] at ordered
  have nest : T.upr sign i z.re < T.auxiliaryGood sign j z.re - T.cw j z.re :=
    T.auxiliaryUpr_lt_next hc sign i hi late
  linarith [ordered.2.1, ordered.2.2, T.cw_pos j late, T.sw_pos j late]

#print axioms auxiliaryGood_smooth
#print axioms auxiliaryGood_clearance
#print axioms mem_auxiliaryRoom
#print axioms mem_auxiliaryRoom_next_iff

end Hilbert16.FlagContours.Setup
