import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.PackageProofs.RetainedContours.Construction.GeometryPrelude
import Hilbert16.PackageProofs.RetainedContours.Construction.Nesting
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart2
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart3
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart4
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Rooms
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
noncomputable section

namespace Hilbert16.PackageProofs.RetainedContours

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start} {C : ℝ} {Pw : ℕ} {w εmin u : ℝ}

namespace Setup

theorem geometry_side_buffer (T : Setup H) (hc : BandCompatible H T.S0) {S : ℝ} (hS : T.S0 < S)
    (E : VanishingModulus) (hE : ErrorControl T E) :
    ∀ sign j z, z ∈ ((T.room hc hS) sign j).fringe →
    T.w * (∑ i ∈ Finset.univ.filter (j < ·),
      ((D sign j).scale i z).re) +
        P.scale j z.re / (T.Cg * Real.rpow (P.referenceLog j z.re) (T.K + 1)) ≤
      ((D sign j).scale j z).re := fun σ j z hz => by
    obtain ⟨hzd, hz1, hz2⟩ := hz
    obtain ⟨-, hu0, -, -⟩ := room_point hc hS hzd
    have hS1 : S ≤ z.re := (mem_room hc hS hzd).1.le
    have hIn := (mem_room hc hS hzd).2.2.2.2
    have hside : signedHeight σ z ≤ T.side σ j z.re := by
      have := hz2; simp only [room, frz_of_le hS1] at this; exact this
    have hb := T.below_side_buffer σ j hu0 hIn hside
    rw [atHeight_signedHeight] at hb
    refine le_trans ?_ hb
    apply add_le_add le_rfl
    have hf := (T.reg hu0).f_ge j
    have hp := T.fpow_pos hu0 j
    rw [FreePath.scale]
    show Real.exp (P.referenceLog j z.re) / (T.Cg * P.referenceLog j z.re ^ (T.K + 1)) ≤ _
    apply div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith [T.Cg_ge.1]) hp.le

theorem geometry_later_ratio (T : Setup H) (hc : BandCompatible H T.S0) {S : ℝ} (hS : T.S0 < S)
    (E : VanishingModulus) (hE : ErrorControl T E) :
    ∀ sign j i l z, j < i → i < l → z ∈ ((T.room hc hS) sign j).fringe →
    ((D sign j).scale l z).re ≤
      E.value z.re * ((D sign j).scale i z).re := fun σ j i l z hji hil hz => by
    obtain ⟨hzd, hz1, hz2⟩ := hz
    obtain ⟨hz', hu0, -, -⟩ := room_point hc hS hzd
    have hS1 : S ≤ z.re := (mem_room hc hS hzd).1.le
    have hIn := (mem_room hc hS hzd).2.2.2.2
    have h1 : T.good σ j z.re - T.cw j z.re < signedHeight σ z := by
      have := hz1; simp only [room, frz_of_le hS1] at this; exact this
    have h2 : signedHeight σ z ≤ T.side σ j z.re := by
      have := hz2; simp only [room, frz_of_le hS1] at this; exact this
    have hr := T.fringe_ratio σ hji hil hu0 h1 h2
    have hnn : 0 ≤ ((D σ j).scale i (atHeight σ z.re (signedHeight σ z))).re := by
      have := T.retained σ hji.le hu0 hIn
      exact le_trans (by positivity) this
    have key := hr.trans (mul_le_mul_of_nonneg_right (hE.ratio _ hu0 i l hil) hnn)
    rwa [atHeight_signedHeight] at key

theorem geometry_later_join_cost (T : Setup H) (hc : BandCompatible H T.S0) {S : ℝ} (hS : T.S0 < S)
    (E : VanishingModulus) (hE : ErrorControl T E) :
    ∀ sign j i z, j < i → z ∈ ((T.room hc hS) sign j).collar →
    |((D sign j).scale i z).re| ≤ E.value z.re * P.joinCost j z.re := fun σ j i z hji hz => by
    obtain ⟨hzd, hzc⟩ := hz
    obtain ⟨hz', hu0, -, -⟩ := room_point hc hS hzd
    have hS1 : S ≤ z.re := (mem_room hc hS hzd).1.le
    have hcol : |signedHeight σ z - T.good σ j z.re| < T.cw j z.re := by
      have := hzc; simp only [room, frz_of_le hS1] at this; exact this
    have hr := T.join_cost σ hji hu0 hcol
    have hJ : 0 ≤ P.joinCost j z.re := by
      unfold FreePath.joinCost FreePath.scale
      exact div_nonneg (Real.exp_pos _).le ((T.reg hu0).rate_pos' j).le
    have key := hr.trans (mul_le_mul_of_nonneg_right (hE.ratio _ hu0 j i hji) hJ)
    rwa [atHeight_signedHeight] at key

theorem geometry_exceptional_speed_bound (T : Setup H) (hc : BandCompatible H T.S0) {S : ℝ} (hS : T.S0 < S)
    (E : VanishingModulus) (hE : ErrorControl T E) :
    ∀ sign (j : Fin m) (h : 0 < j.val) z,
    z ∈ ((T.room hc hS) sign j).domain →
      Real.log (2 + P.rate ⟨j.val - 1, by omega⟩ z.re) ≤
        T.Cg * P.enteringExceptional j +
          E.value z.re * ((D sign j).scale j z).re := fun σ j h z hz => by
    obtain ⟨hz', hu0, -, -⟩ := room_point hc hS hz
    have hIn := (mem_room hc hS hz).2.2.2.2
    have hx := H.exceptional j h 8 z.re (T.start_lt hu0)
    have hret := T.retained σ (le_refl j) hu0 hIn
    have hEE := enteringExceptional_nonneg P j
    have hq : 0 ≤ P.scale j z.re / (1 + P.referenceLog j z.re) ^ 8 := by
      unfold FreePath.scale; have := (T.reg hu0).f_ge j; positivity
    refine hx.trans (add_le_add (mul_le_mul_of_nonneg_right T.HC_le_Cg hEE) ?_)
    rw [atHeight_signedHeight] at hret
    unfold FreePath.scale at hq ⊢
    rw [mul_div_assoc]
    exact mul_le_mul (hE.exceptional _ hu0) hret hq (E.nonnegative _)

theorem geometry_entering_overlap (T : Setup H) (hc : BandCompatible H T.S0) {S : ℝ} (hS : T.S0 < S)
    (E : VanishingModulus) (hE : ErrorControl T E) :
    ∀ (sign : Bool) (j : Fin m) (h : 0 < j.val),
    ((T.room hc hS) sign ⟨j.val - 1, by omega⟩).collar ⊆ ((T.room hc hS) sign j).domain := fun σ j h z hz => by
    obtain ⟨hzd, hzc⟩ := hz
    set i : Fin m := ⟨j.val - 1, by omega⟩ with hi
    obtain ⟨hS1, hu0, hlo, hup, -⟩ := mem_room hc hS hzd
    have hcol : |signedHeight σ z - T.good σ i z.re| < T.cw i z.re := by
      have := hzc; simp only [room, frz_of_le hS1.le] at this; exact this
    have hij : i.val + 1 < m := by simp [hi]; omega
    have hnext : (⟨i.val + 1, hij⟩ : Fin m) = j := by ext; simp [hi]; omega
    have hn := T.nested hc σ i hij hu0
    rw [hnext] at hn
    refine ⟨hS1, ?_, ?_⟩
    · simp only [room, frz_of_le hS1.le]
      unfold lowerF
      rw [dif_neg (by omega)]
      linarith [(abs_lt.1 hcol).1]
    · simp only [room, frz_of_le hS1.le]
      have h1 := T.v1_sub_good σ i hu0
      have h2 := (T.side_spec σ i hu0).1
      have h3 := T.v1_sub_good σ j hu0
      have h4 := T.lroot_lt σ j (show (1 : Fin 4) < 3 by decide) hu0
      have h5 := T.cw_pos j hu0
      have h6 := T.sw_pos i hu0
      have h7 := T.sw_pos j hu0
      unfold upr
      linarith [(abs_lt.1 hcol).2]

theorem geometry_fringe_overlap (T : Setup H) (hc : BandCompatible H T.S0) {S : ℝ} (hS : T.S0 < S)
    (E : VanishingModulus) (hE : ErrorControl T E) :
    ∀ (sign : Bool) (j : Fin m) (h : j.val + 1 < m),
    ((T.room hc hS) sign j).fringe ⊆ ((T.room hc hS) sign ⟨j.val + 1, h⟩).domain := fun σ j h z hz => by
    obtain ⟨hzd, hz1, hz2⟩ := hz
    set j' : Fin m := ⟨j.val + 1, h⟩ with hj'
    obtain ⟨hS1, hu0, hlo, hup, -⟩ := mem_room hc hS hzd
    have h1 : T.good σ j z.re - T.cw j z.re < signedHeight σ z := by
      have := hz1; simp only [room, frz_of_le hS1.le] at this; exact this
    have h2 : signedHeight σ z ≤ T.side σ j z.re := by
      have := hz2; simp only [room, frz_of_le hS1.le] at this; exact this
    have hn := T.nested hc σ j h hu0
    refine ⟨hS1, ?_, ?_⟩
    · simp only [room, frz_of_le hS1.le]
      unfold lowerF
      rw [dif_neg (by simp [hj'])]
      exact h1
    · simp only [room, frz_of_le hS1.le]
      have h3 := T.v1_sub_good σ j' hu0
      have h4 := T.lroot_lt σ j' (show (1 : Fin 4) < 3 by decide) hu0
      have h5 := T.sw_pos j hu0
      have h6 := T.sw_pos j' hu0
      have h7 := T.cw_pos j' hu0
      unfold upr
      linarith

theorem geometry_inward_buffer (T : Setup H) (hc : BandCompatible H T.S0) {S : ℝ} (hS : T.S0 < S)
    (E : VanishingModulus) (hE : ErrorControl T E) :
    ∀ sign j z, z ∈ ((T.room hc hS) sign j).domain →
    signedHeight sign z ≤ ((T.room hc hS) sign j).side z.re →
    T.w * (∑ i ∈ Finset.univ.filter (j < ·), ((D sign j).scale i z).re) +
      P.scale j z.re / (T.Cg * Real.rpow (P.referenceLog j z.re) (T.K + 1)) ≤
        ((D sign j).scale j z).re := fun σ j z hz hle => by
    obtain ⟨hz', hu0, -, -⟩ := room_point hc hS hz
    have hS1 : S ≤ z.re := (mem_room hc hS hz).1.le
    have hIn := (mem_room hc hS hz).2.2.2.2
    have hside : signedHeight σ z ≤ T.side σ j z.re := by
      have := hle; simp only [room, frz_of_le hS1] at this; exact this
    have hb := T.below_side_buffer σ j hu0 hIn hside
    rw [atHeight_signedHeight] at hb
    refine le_trans ?_ hb
    apply add_le_add le_rfl
    have hf := (T.reg hu0).f_ge j
    have hp := T.fpow_pos hu0 j
    rw [FreePath.scale]
    show Real.exp (P.referenceLog j z.re) / (T.Cg * P.referenceLog j z.re ^ (T.K + 1)) ≤ _
    apply div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith [T.Cg_ge.1]) hp.le

end Setup

end Hilbert16.PackageProofs.RetainedContours
