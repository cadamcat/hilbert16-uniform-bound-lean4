import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ChartRoomContinuation.AuxiliaryBandRooms
import Hilbert16.FlagContours.Band
import Hilbert16.FlagContours.Pointwise
import Hilbert16.FlagContours.Regime
import Hilbert16.FlagContours.Room
import Hilbert16.FlagContours.RoomEst
import Hilbert16.FlagContours.Rooms
import Hilbert16.FlagContours.Slice
import Hilbert16.FlagContours.Trig
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart4
/-! # Real-part estimates on the doubled-angle collars and fringes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FlagContours.Setup

open Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start} (T : Setup H)

private theorem exp_rl_upper (sign : Bool) {j i : Fin m} (hji : j ≤ i) {u t : ℝ}
    (hu : T.S0 < u) (ht : |t| ≤ 2 / P.rate j u) :
    Real.exp (rl (D sign j) sign i u t) ≤ Real.exp (P.referenceLog i u) * (51 / 50) := by
  calc
    _ ≤ Real.exp (P.referenceLog i u + H.error.value u) :=
      Real.exp_le_exp.mpr (rl_bounds (T.reg hu) T.hw sign hji ht).2
    _ ≤ _ := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_left (exp_err_le (T.reg hu)) (Real.exp_pos _).le

private theorem room_cos_nonneg {sign : Bool} {j : Fin m} {u t : ℝ} (hu : T.S0 < u)
    (room : T.InRoom sign j u t) : 0 ≤ Real.cos (th (D sign j) sign j u t) := by
  obtain ⟨lo, hi⟩ := abs_le.mp (room.abs_th_le T hu)
  exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith only [lo]) hi

private theorem auxiliary_collar_props (sign : Bool) (j : Fin m) {u t : ℝ}
    (hu : T.S0 < u) (ht : |t - T.auxiliaryGood sign j u| < T.cw j u) :
    0 ≤ t ∧ T.InRoom sign j u t ∧
      Real.cos (th (D sign j) sign j u t) ≤ (23 / 10) * T.ε j / P.rate j u := by
  let L := P.rate j u
  let g := T.auxiliaryGood sign j u
  let θ := th (D sign j) sign j u
  have rate : 0 < L := (T.reg hu).rate_pos' j
  have eps := T.ε_pos j
  have ⟨hl, hh⟩ := abs_lt.mp ht
  have floor := T.auxiliaryGood_edge sign j hu
  have ht0 : 0 ≤ t := by
    have pos : 0 < (98 / 100) / L := by positivity
    linarith only [pos, hl, floor]
  have room : T.InRoom sign j u t := by
    constructor
    · linarith only [T.good_pos sign j hu, ht0]
    · linarith only [hh, T.auxiliaryGood_clearance sign j hu, T.cw_pos j hu,
        T.v1_sub_good sign j hu, T.sw_pos j hu, (T.side_spec sign j hu).1, T.side_lt_v2 sign j hu]
  refine ⟨ht0, room, ?_⟩
  have tAbs := room.habs T hu
  obtain ⟨gPos, gTop, gPhase⟩ := T.auxiliaryGood_spec sign j hu
  have gAbs : |g| ≤ 2 / L := by
    change 0 < g at gPos
    rw [abs_of_pos gPos]
    exact gTop.le
  have speed {a b : ℝ} (hab : a ≤ b) (ha : |a| ≤ 2 / L) (hb : |b| ≤ 2 / L)
      (dist : b - a ≤ T.cw j u) :
      θ b - θ a ≤ (101 / 100) * L * T.cw j u := by
    have err : 1 + H.error.value u ≤ 101 / 100 := by linarith [T.err_le hu]
    calc
      _ ≤ (1 + H.error.value u) * L * (b - a) :=
        (th_diff_bounds (T.reg hu) T.hw sign (le_refl j) hab ha hb).2
      _ ≤ (101 / 100) * L * (b - a) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right err rate.le) (sub_nonneg.mpr hab)
      _ ≤ _ := mul_le_mul_of_nonneg_left dist (by positivity)
  have diff : |θ g - θ t| ≤ (101 / 100) * L * T.cw j u := by
    rcases le_total t g with order | order
    · have hθ : θ t ≤ θ g := (T.th_le_iff hu sign (le_refl j) tAbs gAbs).mpr order
      rw [abs_of_nonneg (sub_nonneg.mpr hθ)]
      exact speed order tAbs gAbs (by linarith only [hl])
    · have hθ : θ g ≤ θ t := (T.th_le_iff hu sign (le_refl j) gAbs tAbs).mpr order
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hθ)]
      exact speed order gAbs tAbs hh.le
  have widthEq : (101 / 100) * L * T.cw j u = (101 / 400) * T.ε j / L := by
    change (101 / 100 : ℝ) * L * (T.ε j / (4 * L ^ 2)) = (101 / 400) * T.ε j / L
    field_simp
    norm_num
  have levelPos : 0 ≤ 2 * T.ε j / L := by positivity
  have levelLe : 2 * T.ε j / L ≤ 1 := by
    rw [div_le_one rate]
    change 2 * T.ε j ≤ P.rate j u
    linarith [(T.hε j).2, T.rate_ge_50 hu j]
  have cosG : Real.cos (θ g) = 2 * T.ε j / L := by
    change θ g = Real.arccos (2 * T.ε j / L) at gPhase
    rw [gPhase, cos_arccos_of levelPos levelLe]
  have cosLe := cos_le_cos_add (θ g) (θ t)
  rw [cosG] at cosLe
  rw [widthEq] at diff
  have budget : 2 * T.ε j / L + (101 / 400) * T.ε j / L ≤ (23 / 10) * T.ε j / L := by
    rw [← add_div, div_le_div_iff_of_pos_right rate]
    linarith
  change Real.cos (θ t) ≤ (23 / 10) * T.ε j / L
  linarith only [cosLe, diff, budget]

/-- The owning scale costs at most a fixed multiple of its auxiliary cosine margin. -/
theorem auxiliary_good_cost (sign : Bool) (j : Fin m) {u t : ℝ} (hu : T.S0 < u)
    (ht : |t - T.auxiliaryGood sign j u| < T.cw j u) :
    ((D sign j).scale j (atHeight sign u t)).re ≤ T.Cg * (2 * T.ε j) * P.joinCost j u := by
  obtain ⟨_, room, cosLe⟩ := T.auxiliary_collar_props sign j hu ht
  have cosPos := T.room_cos_nonneg hu room
  have rate := (T.reg hu).rate_pos' j
  have coeff : (51 / 50 : ℝ) * (23 / 10) ≤ 2 * T.Cg := by linarith [T.Cg_ge.1]
  rw [scale_re_eq, FreePath.joinCost, FreePath.scale]
  calc
    _ ≤ Real.exp (P.referenceLog j u) * (51 / 50) * ((23 / 10) * T.ε j / P.rate j u) :=
      mul_le_mul (T.exp_rl_upper sign (le_refl j) hu (room.habs T hu)) cosLe cosPos (by positivity)
    _ = (51 / 50 * (23 / 10)) * T.ε j * (Real.exp (P.referenceLog j u) / P.rate j u) := by ring
    _ ≤ (2 * T.Cg) * T.ε j * (Real.exp (P.referenceLog j u) / P.rate j u) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right coeff (T.ε_pos j).le) (by positivity)
    _ = _ := by ring

/-- All later scales on the new collar obey the original vanishing join-cost estimate. -/
theorem auxiliary_join_cost (sign : Bool) {j i : Fin m} (hji : j < i) {u t : ℝ}
    (hu : T.S0 < u) (ht : |t - T.auxiliaryGood sign j u| < T.cw j u) :
    |((D sign j).scale i (atHeight sign u t)).re| ≤
      gapRatio T.C T.Pw (P.referenceLog j u - P.referenceLog i u) * P.joinCost j u := by
  obtain ⟨pos, room, cosLe⟩ := T.auxiliary_collar_props sign j hu ht
  let L := P.rate j u
  let G := P.referenceLog j u - P.referenceLog i u
  let K := T.C * G * plg T.Pw G
  let Δ := P.rate j u - P.rate i u
  let c := Real.cos (th (D sign j) sign j u t)
  let X := Real.exp (P.referenceLog j u) * Real.exp (-G)
  have reg := T.reg hu
  have rate : 0 < L := reg.rate_pos' j
  have cosPos : 0 ≤ c := T.room_cos_nonneg hu room
  have phase := (room.th_lt T hu).trans (T.arccos_level_le_pi_div_two hu j 3)
  have absHeight := room.habs T hu
  have realPos := later_re_nonneg reg T.hw sign hji.le absHeight pos phase.le
  have realLe := later_re_upper reg T.hw sign hji absHeight cosPos
  have gap : Δ ≤ K := reg.gap_rate_upper T.hC T.hP hji
  have Δ0 : 0 ≤ Δ := sub_nonneg.mpr (reg.rate_le hji.le)
  have expLe : Real.exp (P.referenceLog i u + H.error.value u) ≤ X * (51 / 50) := by
    have expEq : Real.exp (P.referenceLog i u) = X := by
      dsimp [X, G]
      rw [← Real.exp_add]
      congr 1
      ring
    rw [Real.exp_add, expEq]
    exact mul_le_mul_of_nonneg_left (exp_err_le reg) (by positivity)
  have budget : c + 4 * Δ / L ≤ ((23 / 20) + 4 * K) / L := by
    have cosBudget : c ≤ (23 / 20) / L := by
      refine cosLe.trans ?_
      rw [div_le_div_iff_of_pos_right rate]
      linarith [(T.hε j).2]
    rw [add_div]
    exact add_le_add cosBudget (div_le_div_of_nonneg_right (by linarith only [gap]) rate.le)
  have coefficients : (51 / 50 : ℝ) * ((23 / 20) + 4 * K) ≤ 2 * (1 + 4 * K) := by
    have : 0 ≤ K := Δ0.trans gap
    linarith
  rw [abs_of_nonneg realPos]
  change ((D sign j).scale i (atHeight sign u t)).re ≤
    gapRatio T.C T.Pw G * (Real.exp (P.referenceLog j u) / L)
  calc
    _ ≤ X * (51 / 50) * (c + 4 * Δ / L) :=
      realLe.trans (mul_le_mul_of_nonneg_right expLe (by positivity))
    _ ≤ X * (51 / 50) * (((23 / 20) + 4 * K) / L) :=
      mul_le_mul_of_nonneg_left budget (by positivity)
    _ = X / L * ((51 / 50) * ((23 / 20) + 4 * K)) := by ring
    _ ≤ X / L * (2 * (1 + 4 * K)) :=
      mul_le_mul_of_nonneg_left coefficients (by positivity)
    _ = _ := by unfold gapRatio; dsimp [X, K]; ring

/-- Height on the new owning fringe is sufficient for the original ratio of later scales. -/
theorem auxiliary_fringe_ratio (sign : Bool) {j i l : Fin m} (hji : j < i) (hil : i < l)
    {u t : ℝ} (hu : T.S0 < u)
    (edge : T.auxiliaryGood sign j u - T.cw j u < t) (side : t ≤ T.side sign j u) :
    ((D sign j).scale l (atHeight sign u t)).re ≤
      gapRatio T.C T.Pw (P.referenceLog i u - P.referenceLog l u) *
        ((D sign j).scale i (atHeight sign u t)).re := by
  have floor := (T.auxiliaryGood_edge sign j hu).trans edge.le
  have reg := T.reg hu
  have rate := reg.rate_pos' j
  have tPos : 0 < t := (div_pos (by norm_num) rate).trans_le floor
  have room : T.InRoom sign j u t :=
    ⟨by linarith [T.good_pos sign j hu], side.trans_lt (T.side_lt_v2 sign j hu)⟩
  have tAbs := room.habs T hu
  have range := in_range reg T.hw tAbs
  have phase := (room.th_lt T hu).trans (T.arccos_level_le_pi_div_two hu j 3)
  have cLower := later_cos_lower (c := 98 / 100) (T.err_le hu) tPos.le floor
    (reg.rate_pos' i).le (reg.rate_le hji.le) phase.le (th_close H sign hji.le reg.start_lt range)
    (th_gap_close H sign (le_refl j) hji reg.start_lt range)
  let a := Real.cos (th (D sign j) sign i u t)
  let b := Real.cos (th (D sign j) sign l u t)
  let G := P.referenceLog i u - P.referenceLog l u
  have cLower' : (61 / 100) * ((P.rate j u - P.rate i u) / P.rate j u) ≤ a := by
    refine le_trans ?_ cLower
    have coefficient : (61 / 100 : ℝ) ≤ 2 / Real.pi * (98 / 100 * (99 / 100)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
      linarith [Real.pi_lt_d2]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right coefficient
      (div_nonneg (sub_nonneg.mpr (reg.rate_le hji.le)) rate.le)
  have cUpper := later_cos_upper (H.error.nonnegative u) (by linarith [T.err_le hu]) rate
    (reg.rate_le hil.le) tAbs (th_gap_close H sign hji.le hil reg.start_lt range)
  have bPos : 0 ≤ b := by
    obtain ⟨lo, hi⟩ := later_phase reg T.hw sign (hji.trans hil).le tAbs tPos.le
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (hi.trans phase.le)
  have aPos : 0 ≤ a := (mul_nonneg (by norm_num)
    (div_nonneg (sub_nonneg.mpr (reg.rate_le hji.le)) rate.le)).trans cLower'
  have expEq : Real.exp (P.referenceLog l u) = Real.exp (P.referenceLog i u) * Real.exp (-G) := by
    dsimp [G]
    rw [← Real.exp_add]
    congr 1
    ring
  have upper : ((D sign j).scale l (atHeight sign u t)).re ≤
      Real.exp (P.referenceLog i u) * Real.exp (-G) * (51 / 50) * b := by
    rw [scale_re_eq, ← expEq]
    exact mul_le_mul_of_nonneg_right (T.exp_rl_upper sign (hji.trans hil).le hu tAbs) bPos
  have lower : Real.exp (P.referenceLog i u) * (49 / 50) * a ≤
      ((D sign j).scale i (atHeight sign u t)).re := by
    rw [scale_re_eq]
    refine mul_le_mul_of_nonneg_right ?_ aPos
    calc
      _ ≤ Real.exp (P.referenceLog i u) * Real.exp (-H.error.value u) :=
        mul_le_mul_of_nonneg_left (exp_neg_err_ge reg) (Real.exp_pos _).le
      _ = Real.exp (P.referenceLog i u - H.error.value u) := by
        rw [← Real.exp_add, sub_eq_add_neg]
      _ ≤ _ := Real.exp_le_exp.mpr (rl_bounds reg T.hw sign hji.le tAbs).1
  have gap : 5 ≤ P.rate j u - P.rate i u := by linarith [reg.gap_rate_lower hji, reg.gap_ge hji]
  have result := ratio_arith (Real.exp_pos _) (Real.exp_pos _).le rate gap cLower' cUpper
    (reg.gap_rate_upper T.hC T.hP hil) (sub_nonneg.mpr (reg.rate_le hil.le)) upper lower
  unfold gapRatio
  dsimp [G] at result
  calc
    _ ≤ _ := result
    _ = _ := by ring

#print axioms auxiliary_good_cost
#print axioms auxiliary_join_cost
#print axioms auxiliary_fringe_ratio

end Hilbert16.FlagContours.Setup
