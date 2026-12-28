import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.AuxiliaryBandEstimates
import Hilbert16.ChartRoomContinuation.AuxiliaryBandRooms
import Hilbert16.FlagContours.Band
import Hilbert16.FlagContours.Geometry
import Hilbert16.FlagContours.Nesting
import Hilbert16.FlagContours.Regime
import Hilbert16.FlagContours.Room
import Hilbert16.FlagContours.RoomEst
import Hilbert16.FlagContours.Rooms
import Hilbert16.FlagContours.Slice
import Hilbert16.FlagContours.Trig
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # Angular geometry with doubled good-contour levels -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FlagContours.Setup

open Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start} (T : Setup H)

theorem auxiliaryRoom_angularRange (hc : BandCompatible H T.S0) {S : ℝ} (hS : T.S0 < S)
    {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (T.auxiliaryRoom hc hS sign j).domain) :
    z ∈ angularRange P j width start := by
  obtain ⟨_, late, _, room⟩ := T.mem_auxiliaryRoom hc hS hz
  rw [← atHeight_signedHeight sign z, mem_angularRange_atHeight]
  exact ⟨T.start_lt late, in_range (T.reg late) T.hw (room.habs T late)⟩

private theorem auxiliary_collar_height (hc : BandCompatible H T.S0) {S : ℝ} (hS : T.S0 < S)
    {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (T.auxiliaryRoom hc hS sign j).collar) :
    |signedHeight sign z - T.auxiliaryGood sign j z.re| < T.cw j z.re := by
  have after : S < z.re := hz.1.1
  have close := hz.2
  simpa only [auxiliaryRoom, frz_of_le after.le] using close

private theorem auxiliary_below_side (hc : BandCompatible H T.S0) {S : ℝ} (hS : T.S0 < S)
    {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (T.auxiliaryRoom hc hS sign j).belowSide) :
    T.w * (∑ i ∈ Finset.univ.filter (j < ·), ((D sign j).scale i z).re) +
        P.scale j z.re / (T.Cg * Real.rpow (P.referenceLog j z.re) (T.K + 1)) ≤
      ((D sign j).scale j z).re := by
  obtain ⟨after, late, _, room⟩ := T.mem_auxiliaryRoom hc hS hz.1
  have side : signedHeight sign z ≤ T.side sign j z.re := by
    simpa only [auxiliaryRoom, frz_of_le after.le] using hz.2
  have bound := T.below_side_buffer sign j late room side
  rw [atHeight_signedHeight] at bound
  refine le_trans (add_le_add le_rfl ?_) bound
  unfold FreePath.scale
  have power := T.fpow_pos late j
  apply div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
  exact mul_le_mul_of_nonneg_right (by linarith [T.Cg_ge.1]) power.le

private theorem auxiliary_good_phase (sign : Bool) (j : Fin m) {u : ℝ} (hu : T.S0 < u) :
    Real.cos (((D sign j).logarithm j (atHeight sign u (T.auxiliaryGood sign j u))).im) =
      2 * T.ε j / P.rate j u ∧
    0 < th (D sign j) sign j u (T.auxiliaryGood sign j u) ∧
      th (D sign j) sign j u (T.auxiliaryGood sign j u) < Real.pi / 2 := by
  have phase := (T.auxiliaryGood_spec sign j hu).2.2
  have rate := (T.reg hu).rate_pos' j
  have levelPos := div_pos (mul_pos two_pos (T.ε_pos j)) rate
  have levelLt : 2 * T.ε j / P.rate j u < 1 :=
    (div_lt_one rate).mpr (by linarith [(T.hε j).2, T.rate_ge_50 hu j])
  have cosEq : Real.cos (th (D sign j) sign j u (T.auxiliaryGood sign j u)) =
      2 * T.ε j / P.rate j u := by
    rw [phase, cos_arccos_of levelPos.le levelLt.le]
  refine ⟨?_, ?_, ?_⟩
  · cases sign <;> simpa [th, lg, lateralSign] using cosEq
  · rw [phase]
    exact Real.arccos_pos.mpr levelLt
  · rw [phase]
    exact Real.arccos_lt_pi_div_two.mpr levelPos

/-- Doubling the good-contour levels admits the same outer sides, numerical
controls, and band determinations. The collars begin farther inward and
retain the original estimates at the doubled angle. -/
def auxiliaryGeometry (hc : BandCompatible H T.S0) {S : ℝ} (hS : T.S0 < S)
    (hSP : P.start ≤ S)
    (hdom : ∀ r j, 0 < F.coefficient r j → (∀ l, l < j → F.coefficient r l = 0) →
      2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ T.w)
    (E : VanishingModulus) (hE : ErrorControl T E) : AngularGeometry P :=
  let base := T.geometry hc hS hSP hdom E hE
  { base with
    room := T.auxiliaryRoom hc hS
    common_start := fun _ _ => rfl
    domain_inside := fun sign j z hz => by
      obtain ⟨_, late, _, room⟩ := T.mem_auxiliaryRoom hc hS hz
      rw [← atHeight_signedHeight sign z]
      exact mem_det H sign j (T.start_lt late) (in_range (T.reg late) T.hw (room.habs T late))
    path_domain := fun _ j _ hz => H.path_domain j (T.auxiliaryRoom_angularRange hc hS hz)
    epsilon := fun j => 2 * T.ε j
    epsilon_positive := fun j => mul_pos two_pos (T.ε_pos j)
    angular_width := fun sign j z hz => by
      obtain ⟨_, late, _, room⟩ := T.mem_auxiliaryRoom hc hS hz
      have height : |signedHeight sign z| = |z.im| := by
        rw [signedHeight, abs_mul, abs_lateralSign, one_mul]
      rw [← height]
      exact (room.habs T late).trans (div_le_div_of_nonneg_right
        (by change 2 ≤ T.Cg; linarith [T.Cg_ge.1]) ((T.reg late).rate_pos' j).le)
    angular_real := fun sign j i z hji hz =>
      (H.angular_real sign j i z hji (T.auxiliaryRoom_angularRange hc hS hz)).trans
        (hE.angular z.re (hS.trans hz.1))
    angular_imaginary := fun sign j i z hji hz => by
      have late : T.S0 < z.re := hS.trans hz.1
      refine (H.angular_imaginary sign j i z hji (T.auxiliaryRoom_angularRange hc hS hz)).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hE.angular z.re late) (abs_nonneg _))
        ((T.reg late).rate_pos' i).le
    angular_gap := fun sign j i l z hji hil hz => by
      have late : T.S0 < z.re := hS.trans hz.1
      refine (H.angular_gap sign j i l z hji hil (T.auxiliaryRoom_angularRange hc hS hz)).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hE.angular z.re late) (abs_nonneg _))
        (sub_nonneg.mpr ((T.reg late).rate_le hil.le))
    angular_speed := fun sign j i z hji hz => by
      have late : T.S0 < z.re := hS.trans hz.1
      exact (H.angular_speed sign j i z hji (T.auxiliaryRoom_angularRange hc hS hz)).trans
        (mul_le_mul_of_nonneg_right (hE.angular z.re late) ((T.reg late).rate_pos' i).le)
    vertical_real_speed := fun sign j i z hji hz => by
      have late : T.S0 < z.re := hS.trans hz.1
      exact (H.vertical_real_speed sign j i z hji (T.auxiliaryRoom_angularRange hc hS hz)).trans
        (mul_le_mul_of_nonneg_right (hE.angular z.re late) ((T.reg late).rate_pos' i).le)
    horizontal_phase := fun sign j => (H.horizontal_phase sign j).imp fun _ =>
      Exists.imp fun _ bound z hz hfar => bound z (T.auxiliaryRoom_angularRange hc hS hz) hfar
    free_path_jets := fun sign j l r z hjl hr hz => by
      have late : T.S0 < z.re := hS.trans hz.1
      have positive := (H.positive (F.freeNode l) z.re (T.start_lt late)).1
      exact (H.free_jets j l r z hjl hr (T.auxiliaryRoom_angularRange hc hS hz)).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right T.HC_le_Cg (by linarith)))
    collar_width_lower := fun sign j u hu => by
      have rate := (T.reg (hS.trans hu)).rate_pos' j
      show 2 * T.ε j / (T.Cg * P.rate j u ^ 2) ≤ T.ε j / (4 * P.rate j u ^ 2)
      have constant : 0 < T.Cg := base.constant_positive
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ T.Cg by linarith [T.Cg_ge.1])
        (mul_nonneg (T.ε_pos j).le (sq_nonneg (P.rate j u)))
      nlinarith only [this]
    collar_width_upper := fun sign j u hu => by
      have angle : base.epsilon j ≤ 2 * T.ε j := by
        change T.ε j ≤ 2 * T.ε j
        linarith [T.ε_pos j]
      exact (base.collar_width_upper sign j u hu).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left angle base.constant_positive.le) (sq_nonneg _))
    collar_width_quarter := fun sign j u _ => by
      show T.ε j / (4 * P.rate j u ^ 2) ≤ 2 * T.ε j / (4 * P.rate j u ^ 2)
      exact div_le_div_of_nonneg_right (by linarith [T.ε_pos j]) (by positivity)
    good_equation := fun sign j u hu => by
      have after : S < u := hu
      show Real.cos (((D sign j).logarithm j (atHeight sign u
        (frz (T.auxiliaryGood sign j) S u))).im) = 2 * T.ε j / P.rate j u
      rw [frz_of_le after.le]
      exact (T.auxiliary_good_phase sign j (hS.trans after)).1
    good_phase := fun sign j u hu => by
      have after : S < u := hu
      change 0 < th (D sign j) sign j u (frz (T.auxiliaryGood sign j) S u) ∧
        th (D sign j) sign j u (frz (T.auxiliaryGood sign j) S u) < Real.pi / 2
      rw [frz_of_le after.le]
      exact (T.auxiliary_good_phase sign j (hS.trans after)).2
    side_approximation := fun sign j z _ => by
      change ‖(D sign j).barrier j T.w T.K z - (D sign j).barrier j T.w T.K z‖ ≤ E.value z.re
      simpa only [sub_self, norm_zero] using E.nonnegative z.re
    good_cost := fun sign j z hz => by
      have bound := T.auxiliary_good_cost sign j (hS.trans hz.1.1)
        (T.auxiliary_collar_height hc hS hz)
      rwa [atHeight_signedHeight] at bound
    retained_buffer := fun sign j i z hji hz => by
      obtain ⟨_, late, _, room⟩ := T.mem_auxiliaryRoom hc hS hz
      have bound := T.retained sign hji late room
      rwa [atHeight_signedHeight] at bound
    side_buffer := fun _ _ _ hz => T.auxiliary_below_side hc hS ⟨hz.1, hz.2.2⟩
    later_ratio := fun sign j i l z hji hil hz => by
      obtain ⟨after, late, _, room⟩ := T.mem_auxiliaryRoom hc hS hz.1
      have edge : T.auxiliaryGood sign j z.re - T.cw j z.re < signedHeight sign z := by
        simpa only [auxiliaryRoom, frz_of_le after.le] using hz.2.1
      have side : signedHeight sign z ≤ T.side sign j z.re := by
        simpa only [auxiliaryRoom, frz_of_le after.le] using hz.2.2
      have bound := T.auxiliary_fringe_ratio sign hji hil late edge side
      have nonneg : 0 ≤ ((D sign j).scale i (atHeight sign z.re (signedHeight sign z))).re :=
        le_trans (by positivity) (T.retained sign hji.le late room)
      have cost := bound.trans (mul_le_mul_of_nonneg_right (hE.ratio z.re late i l hil) nonneg)
      rwa [atHeight_signedHeight] at cost
    later_join_cost := fun sign j i z hji hz => by
      have late : T.S0 < z.re := hS.trans hz.1.1
      have bound := T.auxiliary_join_cost sign hji late (T.auxiliary_collar_height hc hS hz)
      have costNonneg : 0 ≤ P.joinCost j z.re := by
        unfold FreePath.joinCost FreePath.scale
        exact div_nonneg (Real.exp_pos _).le ((T.reg late).rate_pos' j).le
      have cost := bound.trans (mul_le_mul_of_nonneg_right (hE.ratio _ late j i hji) costNonneg)
      rwa [atHeight_signedHeight] at cost
    exceptional_speed_bound := fun sign j hj z hz => by
      obtain ⟨_, late, _, room⟩ := T.mem_auxiliaryRoom hc hS hz
      have bound := H.exceptional j hj 8 z.re (T.start_lt late)
      have retained := T.retained sign (le_refl j) late room
      rw [atHeight_signedHeight] at retained
      have costNonneg : 0 ≤ P.scale j z.re / (1 + P.referenceLog j z.re) ^ 8 := by
        unfold FreePath.scale
        have := (T.reg late).f_ge j
        positivity
      refine bound.trans (add_le_add
        (mul_le_mul_of_nonneg_right T.HC_le_Cg (enteringExceptional_nonneg P j)) ?_)
      rw [mul_div_assoc]
      exact mul_le_mul (hE.exceptional _ late) retained costNonneg (E.nonnegative _)
    entering_boundary := fun sign j hj u hu => by
      change S < u at hu
      show frz (T.auxiliaryLower sign j) S u = frz (T.auxiliaryGood sign ⟨j.val - 1, by omega⟩) S u -
        T.cw ⟨j.val - 1, by omega⟩ u
      rw [frz_of_le hu.le, frz_of_le hu.le, auxiliaryLower, dite_eq_right (by omega)]
    contours_nested := fun sign j hj u hu => by
      change S < u at hu
      show frz (T.side sign j) S u + T.sw j u <
        frz (T.auxiliaryGood sign ⟨j.val + 1, hj⟩) S u - T.cw ⟨j.val + 1, hj⟩ u
      rw [frz_of_le hu.le, frz_of_le hu.le]
      have late := hS.trans hu
      linarith [(T.side_spec sign j late).2.1, T.v2_add_sw sign j late,
        T.auxiliaryUpr_lt_next hc sign j hj late]
    inward_positive := fun sign j z hz hs => by
      obtain ⟨after, late, _, room⟩ := T.mem_auxiliaryRoom hc hS hz
      have side : signedHeight sign z < T.side sign j z.re := by
        simpa only [auxiliaryRoom, frz_of_le after.le] using hs
      have bound := T.inward_pos sign j late room side
      rwa [atHeight_signedHeight] at bound
    inward_buffer := fun _ _ _ hz hs => T.auxiliary_below_side hc hS ⟨hz, hs⟩
    entering_overlap := fun sign j hj z hz => by
      let i : Fin m := ⟨j.val - 1, by omega⟩
      have hi : i.val + 1 < m := by dsimp [i]; omega
      have eq : (⟨i.val + 1, hi⟩ : Fin m) = j := by apply Fin.ext; dsimp [i]; omega
      have close := T.auxiliary_collar_height hc hS hz
      have enter := (T.mem_auxiliaryRoom_next_iff hc hS hi hz.1).mpr
        (show T.auxiliaryGood sign i z.re - T.cw i z.re < signedHeight sign z by
          linarith only [(abs_lt.mp close).1])
      rwa [eq] at enter
    fringe_overlap := fun sign j hj z hz => by
      have after : S < z.re := hz.1.1
      apply (T.mem_auxiliaryRoom_next_iff hc hS hj hz.1).mpr
      simpa only [auxiliaryRoom, frz_of_le after.le] using hz.2.1
    root_ray := fun j hj sign u hu => by
      have after : S < u := hu
      have late := hS.trans after
      refine ⟨after, ?_, ?_⟩
      · simp only [auxiliaryRoom, Complex.ofReal_re, frz_of_le after.le, signedHeight,
          Complex.ofReal_im, mul_zero, auxiliaryLower, dite_eq_left hj]
        linarith [T.good_pos sign j late]
      · simp only [auxiliaryRoom, Complex.ofReal_re, frz_of_le after.le, signedHeight,
          Complex.ofReal_im, mul_zero]
        exact (T.lroot_spec sign j 3 late).1
    first_lower := fun j hj sign u hu => by
      change S < u at hu
      simp only [auxiliaryRoom, frz_of_le hu.le, auxiliaryLower, dite_eq_left hj, neg_neg]
      have late := hS.trans hu
      let L := P.rate j u
      have baseGood := (T.good_bounds sign j late).2
      have edge := T.auxiliaryGood_edge (!sign) j late
      change T.good sign j u < 2 / L at baseGood
      change (98 / 100) / L ≤ _ at edge
      rw [show 2 / L = 2 * (1 / L) by ring] at baseGood
      rw [show (98 / 100) / L = (98 / 100) * (1 / L) by ring] at edge
      have rate : 0 < 1 / L := one_div_pos.mpr ((T.reg late).rate_pos' j)
      linarith only [baseGood, edge, rate, T.cw_pos j late] }

#print axioms auxiliaryGeometry

end Hilbert16.FlagContours.Setup
