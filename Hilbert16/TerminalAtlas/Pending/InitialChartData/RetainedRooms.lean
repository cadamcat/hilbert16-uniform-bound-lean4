import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.TerminalAtlas.Pending.InitialChartData.RetainedConstants
/-! # Retained angular collars on a fixed path -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData.Retained

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

def retainedRoomLower {P : FreePath F} (G Old : AngularGeometry P)
    (joins : Finset (Fin m)) (sign : Bool) (j : Fin m) : ℝ → ℝ := fun u =>
  if hj : 0 < j.val then
    let p : Fin m := ⟨j.val - 1, by omega⟩
    if p ∈ joins then max ((G.room sign j).lower u) ((Old.room sign j).lower u)
    else (G.room sign j).lower u
  else (G.room sign j).lower u

def retainedRoomWidth {P : FreePath F} (G Old : AngularGeometry P)
    (joins : Finset (Fin m)) (sign : Bool) (j : Fin m) : ℝ → ℝ := fun u =>
  if j ∈ joins then min ((G.room sign j).collarWidth u) ((Old.room sign j).collarWidth u)
  else (G.room sign j).collarWidth u

theorem retainedRoomLower_continuous {P : FreePath F} (G Old : AngularGeometry P)
    (joins : Finset (Fin m)) (sign : Bool) (j : Fin m) :
    Continuous (retainedRoomLower G Old joins sign j) := by
  classical
  by_cases hj : 0 < j.val
  · let p : Fin m := ⟨j.val - 1, by omega⟩
    by_cases hp : p ∈ joins
    · have hfun : retainedRoomLower G Old joins sign j =
          fun u => max ((G.room sign j).lower u) ((Old.room sign j).lower u) := by
        funext u
        simp [retainedRoomLower, hj, p, hp]
      rw [hfun]
      exact (G.room sign j).continuous_lower.max (Old.room sign j).continuous_lower
    · have hfun : retainedRoomLower G Old joins sign j = (G.room sign j).lower := by
        funext u
        simp [retainedRoomLower, hj, p, hp]
      rw [hfun]
      exact (G.room sign j).continuous_lower
  · have hfun : retainedRoomLower G Old joins sign j = (G.room sign j).lower := by
      funext u
      simp [retainedRoomLower, hj]
    rw [hfun]
    exact (G.room sign j).continuous_lower

theorem retainedRoomWidth_le {P : FreePath F} (G Old : AngularGeometry P)
    (joins : Finset (Fin m)) (sign : Bool) (j : Fin m) (u : ℝ) :
    retainedRoomWidth G Old joins sign j u ≤ (G.room sign j).collarWidth u := by
  classical
  by_cases hj : j ∈ joins
  · simp [retainedRoomWidth, hj]
  · simp [retainedRoomWidth, hj]

def makeRetainedRoom {P : FreePath F} (G Old : AngularGeometry P)
    (joins : Finset (Fin m)) (start : ℝ) (sign : Bool) (j : Fin m)
    (hstart : (G.room sign j).start ≤ start)
    (hlower : Continuous (retainedRoomLower G Old joins sign j))
    (hwidthPositive : ∀ u, start < u → 0 < retainedRoomWidth G Old joins sign j u)
    (hsmall : ∀ u, start < u →
      0 < (G.room sign j).good u ∧
        retainedRoomWidth G Old joins sign j u < (G.room sign j).good u / 4)
    (hordered : ∀ u, start < u →
      retainedRoomLower G Old joins sign j u <
          (G.room sign j).good u - retainedRoomWidth G Old joins sign j u ∧
        (G.room sign j).good u + retainedRoomWidth G Old joins sign j u <
          (G.room sign j).side u - (G.room sign j).sideWidth u ∧
        (G.room sign j).side u + (G.room sign j).sideWidth u < (G.room sign j).upper u) :
    BandRoom sign where
  start := start
  lower := retainedRoomLower G Old joins sign j
  good := (G.room sign j).good
  side := (G.room sign j).side
  upper := (G.room sign j).upper
  collarWidth := retainedRoomWidth G Old joins sign j
  sideWidth := (G.room sign j).sideWidth
  continuous_lower := hlower
  continuous_good := (G.room sign j).continuous_good
  continuous_side := (G.room sign j).continuous_side
  continuous_upper := (G.room sign j).continuous_upper
  smooth_good := (G.room sign j).smooth_good.mono (Set.Ioi_subset_Ioi hstart)
  collar_positive := hwidthPositive
  side_positive := fun u hu => (G.room sign j).side_positive u (lt_of_le_of_lt hstart hu)
  collar_small := hsmall
  ordered := hordered


/-- Taking the smaller collar widths and the larger entering boundary
keeps each band room ordered. -/
theorem retainedRoom_preparation {P : FreePath F}
    (G Old : AngularGeometry P) (joins : Finset (Fin m)) (start : ℝ)
    (hGstart : G.commonStart ≤ start) (hOldstart : Old.commonStart ≤ start)
    (hgood : ∀ sign j, j ∈ joins → ∀ u, start < u →
      (G.room sign j).good u = (Old.room sign j).good u) :
    (∀ sign j u, start < u → 0 < retainedRoomWidth G Old joins sign j u) ∧
    (∀ sign j u, start < u → 0 < (G.room sign j).good u ∧
      retainedRoomWidth G Old joins sign j u < (G.room sign j).good u / 4) ∧
    (∀ sign j u, start < u →
      retainedRoomLower G Old joins sign j u <
        (G.room sign j).good u - retainedRoomWidth G Old joins sign j u ∧
      (G.room sign j).good u + retainedRoomWidth G Old joins sign j u <
        (G.room sign j).side u - (G.room sign j).sideWidth u ∧
      (G.room sign j).side u + (G.room sign j).sideWidth u <
        (G.room sign j).upper u) := by
  classical
  have hroomStartG : ∀ sign j, (G.room sign j).start ≤ start := by
    intro sign j
    rw [G.common_start]
    exact hGstart
  have hroomStartOld : ∀ sign j, (Old.room sign j).start ≤ start := by
    intro sign j
    rw [Old.common_start]
    exact hOldstart
  have hroomStartGlt : ∀ sign j u, start < u → (G.room sign j).start < u := by
    intro sign j u hu
    exact (hroomStartG sign j).trans_lt hu
  have hroomStartOldlt : ∀ sign j u, start < u → (Old.room sign j).start < u := by
    intro sign j u hu
    exact (hroomStartOld sign j).trans_lt hu
  have hcommonG : ∀ u, start < u → G.commonStart < u := fun u hu => hGstart.trans_lt hu
  have hcommonOld : ∀ u, start < u → Old.commonStart < u := fun u hu => hOldstart.trans_lt hu
  have hwidthle : ∀ sign j u, retainedRoomWidth G Old joins sign j u ≤
      (G.room sign j).collarWidth u := by
    intro sign j u
    exact retainedRoomWidth_le G Old joins sign j u
  have hwidthPositive : ∀ sign j u, start < u →
      0 < retainedRoomWidth G Old joins sign j u := by
    intro sign j u hu
    by_cases hj : j ∈ joins
    · simp only [retainedRoomWidth, hj]
      exact lt_min ((G.room sign j).collar_positive u (hroomStartGlt sign j u hu))
        ((Old.room sign j).collar_positive u (hroomStartOldlt sign j u hu))
    · simpa [retainedRoomWidth, hj] using
        (G.room sign j).collar_positive u (hroomStartGlt sign j u hu)
  have hsmall : ∀ sign j u, start < u →
      0 < (G.room sign j).good u ∧
        retainedRoomWidth G Old joins sign j u < (G.room sign j).good u / 4 := by
    intro sign j u hu
    obtain ⟨hgoodpos, hsmall⟩ :=
      (G.room sign j).collar_small u (hroomStartGlt sign j u hu)
    exact ⟨hgoodpos, lt_of_le_of_lt (hwidthle sign j u) hsmall⟩
  have hordered : ∀ sign j u, start < u →
      retainedRoomLower G Old joins sign j u <
          (G.room sign j).good u - retainedRoomWidth G Old joins sign j u ∧
        (G.room sign j).good u + retainedRoomWidth G Old joins sign j u <
          (G.room sign j).side u - (G.room sign j).sideWidth u ∧
        (G.room sign j).side u + (G.room sign j).sideWidth u < (G.room sign j).upper u := by
    intro sign j u hu
    have huG := hroomStartGlt sign j u hu
    have hord := (G.room sign j).ordered u huG
    have hwle := hwidthle sign j u
    have hsecond : (G.room sign j).good u + retainedRoomWidth G Old joins sign j u <
        (G.room sign j).side u - (G.room sign j).sideWidth u := by linarith
    have hthird : (G.room sign j).side u + (G.room sign j).sideWidth u <
        (G.room sign j).upper u := hord.2.2
    by_cases hj0 : j.val = 0
    · have hlower : retainedRoomLower G Old joins sign j u = (G.room sign j).lower u := by
        simp [retainedRoomLower, hj0]
      rw [hlower]
      exact ⟨by linarith [hord.1], hsecond, hthird⟩
    · have hjpos : 0 < j.val := by omega
      let p : Fin m := ⟨j.val - 1, by omega⟩
      by_cases hp : p ∈ joins
      · have hGentry := G.entering_boundary sign j hjpos u (hcommonG u hu)
        have hOldentry := Old.entering_boundary sign j hjpos u (hcommonOld u hu)
        have hgoodp := hgood sign p hp u hu
        have hGprevpos := (G.room sign p).collar_positive u (hroomStartGlt sign p u hu)
        have hOldprevpos := (Old.room sign p).collar_positive u
          (hroomStartOldlt sign p u hu)
        have hGlower : (G.room sign j).lower u < (G.room sign p).good u := by
          rw [hGentry]
          linarith
        have hOldlower : (Old.room sign j).lower u < (G.room sign p).good u := by
          rw [hOldentry]
          rw [← hgoodp]
          linarith
        have hlowerMax : max ((G.room sign j).lower u) ((Old.room sign j).lower u) <
            (G.room sign p).good u := max_lt hGlower hOldlower
        have hpstart : (G.room sign p).start < u := hroomStartGlt sign p u hu
        have hpord := (G.room sign p).ordered u hpstart
        have hpnext : p.val + 1 < m := by dsimp [p]; omega
        have hnest := G.contours_nested sign p hpnext u (hcommonG u hu)
        have hpnextEq : (⟨p.val + 1, hpnext⟩ : Fin m) = j := by
          apply Fin.ext
          dsimp [p]
          omega
        rw [hpnextEq] at hnest
        have hnest' : (G.room sign p).side u + (G.room sign p).sideWidth u <
            (G.room sign j).good u - (G.room sign j).collarWidth u := by
          simpa only [hpnextEq] using hnest
        have hGcurpos := (G.room sign j).collar_positive u huG
        have hsidePrevpos := (G.room sign p).side_positive u hpstart
        have hgap : (G.room sign p).good u <
            (G.room sign j).good u - (G.room sign j).collarWidth u := by
          linarith [hpord.2.1, hnest', hGprevpos, hGcurpos, hsidePrevpos]
        have hthreshold : (G.room sign j).good u - (G.room sign j).collarWidth u ≤
            (G.room sign j).good u - retainedRoomWidth G Old joins sign j u := by
          linarith
        have hlower : retainedRoomLower G Old joins sign j u =
            max ((G.room sign j).lower u) ((Old.room sign j).lower u) := by
          simp [retainedRoomLower, hjpos, p, hp]
        rw [hlower]
        exact ⟨lt_of_lt_of_le (hlowerMax.trans hgap) hthreshold, hsecond, hthird⟩
      · have hlower : retainedRoomLower G Old joins sign j u = (G.room sign j).lower u := by
          simp [retainedRoomLower, hjpos, p, hp]
        rw [hlower]
        exact ⟨by linarith [hord.1], hsecond, hthird⟩
  exact ⟨hwidthPositive, hsmall, hordered⟩

end Hilbert16.TerminalAtlas.InitialChartData.Retained
