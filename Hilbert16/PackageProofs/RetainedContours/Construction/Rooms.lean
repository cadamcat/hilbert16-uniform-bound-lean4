import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.GoodSmooth
import Hilbert16.PackageProofs.RetainedContours.Construction.Nesting
import Hilbert16.PackageProofs.RetainedContours.Construction.PhaseRoot
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart2
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-!
# The working rooms

The curves of each band, frozen before the common start, form the angular
rooms. The lower boundary of a band is the inner edge of the previous band's
collar; the first band starts a quarter of its good height below the ray.
-/

noncomputable section

namespace Hilbert16.PackageProofs.RetainedContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

/-- A curve on `(S0, ∞)`, frozen before `S`. -/
def frz (g : ℝ → ℝ) (S : ℝ) (u : ℝ) : ℝ := g (max u S)

theorem frz_of_le {g : ℝ → ℝ} {S u : ℝ} (h : S ≤ u) : frz g S u = g u := by
  simp [frz, max_eq_left h]

theorem frz_continuous {g : ℝ → ℝ} {S0 S : ℝ} (hg : ContinuousOn g (Ioi S0)) (hS : S0 < S) :
    Continuous (frz g S) :=
  hg.comp_continuous (continuous_id.max continuous_const)
    (fun u => lt_of_lt_of_le hS (le_max_right _ _))

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start}

namespace Setup

variable (T : Setup H)

/-- The lower boundary of a room. -/
def lowerF (σ : Bool) (j : Fin m) (u : ℝ) : ℝ :=
  if h : j.val = 0 then -(T.good σ j u / 4)
  else T.good σ ⟨j.val - 1, by omega⟩ u - T.cw ⟨j.val - 1, by omega⟩ u

theorem cw_cont (j : Fin m) : ContinuousOn (T.cw j) (Ioi T.S0) := by
  unfold cw
  apply continuousOn_const.div
  · exact continuousOn_const.mul ((rate_continuous P j).continuousOn.pow 2)
  · intro u hu; have := (T.reg hu).rate_pos' j; positivity

theorem good_cont (σ : Bool) (j : Fin m) : ContinuousOn (T.good σ j) (Ioi T.S0) :=
  T.lroot_cont σ j 0

theorem upr_cont (σ : Bool) (j : Fin m) : ContinuousOn (T.upr σ j) (Ioi T.S0) :=
  T.lroot_cont σ j 3

theorem lowerF_cont (σ : Bool) (j : Fin m) : ContinuousOn (T.lowerF σ j) (Ioi T.S0) := by
  unfold lowerF
  by_cases h : j.val = 0
  · simp only [h, dite_true]
    exact ((T.good_cont σ j).div_const 4).neg
  · simp only [h, dite_false]
    exact (T.good_cont σ _).sub (T.cw_cont _)

theorem good_pos (σ : Bool) (j : Fin m) {u : ℝ} (hu : T.S0 < u) : 0 < T.good σ j u :=
  (T.lroot_spec σ j 0 hu).1

/-- The lower boundary lies at most a quarter of the good height below the ray. -/
theorem lowerF_ge (σ : Bool) (j : Fin m) {u : ℝ} (hu : T.S0 < u) :
    -(T.good σ j u / 4) ≤ T.lowerF σ j u := by
  unfold lowerF
  by_cases h : j.val = 0
  · simp [h]
  · simp only [h, dite_false]
    have hj' : (⟨j.val - 1, by omega⟩ : Fin m) = ⟨j.val - 1, by omega⟩ := rfl
    have h1 := T.cw_small σ ⟨j.val - 1, by omega⟩ hu
    have h2 := T.good_pos σ ⟨j.val - 1, by omega⟩ hu
    have h3 := T.good_pos σ j hu
    linarith

/-- The lower boundary lies below the collar. -/
theorem lowerF_lt (hc : BandCompatible H T.S0) (σ : Bool) (j : Fin m) {u : ℝ}
    (hu : T.S0 < u) : T.lowerF σ j u < T.good σ j u - T.cw j u := by
  unfold lowerF
  by_cases h : j.val = 0
  · simp only [h, dite_true]
    have h1 := T.cw_small σ j hu
    have h2 := T.good_pos σ j hu
    linarith
  · simp only [h, dite_false]
    set i : Fin m := ⟨j.val - 1, by omega⟩ with hi
    have hij : i.val + 1 < m := by simp [hi]; omega
    have hnext : (⟨i.val + 1, hij⟩ : Fin m) = j := by ext; simp [hi]; omega
    have hn := T.nested hc σ i hij hu
    rw [hnext] at hn
    have hv := T.v1_sub_good σ i hu
    have hs := (T.side_spec σ i hu).1
    have hc1 := T.cw_pos i hu
    have hsw := T.sw_pos i hu
    linarith

/-- The working room of a signed band. -/
def room (hc : BandCompatible H T.S0) {S : ℝ} (hS : T.S0 < S) (σ : Bool) (j : Fin m) :
    BandRoom σ where
  start := S
  lower := frz (T.lowerF σ j) S
  good := frz (T.good σ j) S
  side := frz (T.side σ j) S
  upper := frz (T.upr σ j) S
  collarWidth := T.cw j
  sideWidth := T.sw j
  continuous_lower := frz_continuous (T.lowerF_cont σ j) hS
  continuous_good := frz_continuous (T.good_cont σ j) hS
  continuous_side := frz_continuous (T.side_cont σ j) hS
  continuous_upper := frz_continuous (T.upr_cont σ j) hS
  smooth_good := ((T.good_contDiffOn σ j).mono (Set.Ioi_subset_Ioi hS.le)).congr
    (fun u hu => frz_of_le (le_of_lt hu))
  collar_positive := fun u hu => T.cw_pos j (hS.trans hu)
  side_positive := fun u hu => T.sw_pos j (hS.trans hu)
  collar_small := fun u hu => by
    have hu0 := hS.trans hu
    rw [frz_of_le hu.le]
    refine ⟨T.good_pos σ j hu0, ?_⟩
    have := T.cw_small σ j hu0; have := T.good_pos σ j hu0; linarith
  ordered := fun u hu => by
    have hu0 := hS.trans hu
    simp only [frz_of_le hu.le]
    refine ⟨T.lowerF_lt hc σ j hu0, ?_, ?_⟩
    · have h1 := T.v1_sub_good σ j hu0
      have h2 := (T.side_spec σ j hu0).1
      linarith
    · have h1 := (T.side_spec σ j hu0).2.1
      have h2 := T.v2_add_sw σ j hu0
      linarith

variable {T}

theorem room_start (hc : BandCompatible H T.S0) {S : ℝ} (hS : T.S0 < S) (σ : Bool) (j : Fin m) :
    (T.room hc hS σ j).start = S := rfl

/-- Membership in a room, in coordinates. -/
theorem mem_room (hc : BandCompatible H T.S0) {S : ℝ} (hS : T.S0 < S) {σ : Bool} {j : Fin m}
    {z : ℂ} (hz : z ∈ (T.room hc hS σ j).domain) :
    S < z.re ∧ T.S0 < z.re ∧ T.lowerF σ j z.re < signedHeight σ z ∧
      signedHeight σ z < T.upr σ j z.re ∧ T.InRoom σ j z.re (signedHeight σ z) := by
  obtain ⟨h1, h2, h3⟩ := hz
  have hS1 : S < z.re := h1
  have hu0 := hS.trans hS1
  simp only [room, frz_of_le hS1.le] at h2 h3
  exact ⟨hS1, hu0, h2, h3, ⟨le_trans (T.lowerF_ge σ j hu0) h2.le, h3⟩⟩

theorem room_eq (hc : BandCompatible H T.S0) {S : ℝ} (hS : T.S0 < S) {σ : Bool} {j : Fin m}
    {u : ℝ} (hu : S ≤ u) :
    (T.room hc hS σ j).lower u = T.lowerF σ j u ∧ (T.room hc hS σ j).good u = T.good σ j u ∧
      (T.room hc hS σ j).side u = T.side σ j u ∧ (T.room hc hS σ j).upper u = T.upr σ j u := by
  simp only [room, frz_of_le hu, and_self]

end Setup

end Hilbert16.PackageProofs.RetainedContours
