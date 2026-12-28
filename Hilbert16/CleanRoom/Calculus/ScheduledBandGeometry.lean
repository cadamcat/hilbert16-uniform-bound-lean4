import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledBandRegion
import Hilbert16.CleanRoom.Calculus.ScheduledFringeEdge
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonGoodsPhases
import Hilbert16.Separation.RateDefects
/-! # The single-band domain in the given determination

For a nonfinal band take the lower edge of the next room as
the upper edge. This gives continuity directly from that room.
In the last band take the good line, where the cleaned transition
compares with the ordinary terminal coefficient.
Source: `03-separation.tex:115–147,1199–1209`,
`04-calculus.tex:494–537,561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open Hilbert16.PackageProofs.FirstLeafProbeFamilies.CollarComparison.Goods
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  (G : AngularGeometry P) (s : Bool) (j : Fin m) {a b : ℝ} {w : ℂ}

def bandSlab (a b : ℝ) : BandSlab where
  sign := s
  left := a
  right := b
  lower := (G.room s j).lower
  upper := if h : j.val + 1 < m then (G.room s ⟨j.val + 1, h⟩).lower else (G.room s j).good
  low := (G.room s j).continuous_lower
  high := by
    split
    · exact BandRoom.continuous_lower _
    · exact BandRoom.continuous_good _

theorem bandSlab_upper (a b u : ℝ) (start : G.commonStart < u) (next : j.val + 1 < m) :
    (bandSlab G s j a b).upper u = (G.room s j).good u - (G.room s j).collarWidth u := by
  simp only [bandSlab, dite_eq_left next]
  rw [G.entering_boundary s ⟨j.val + 1, next⟩ (Nat.succ_pos _) u start]
  rfl

theorem bandSlab_upper_bounds (a b u : ℝ) (start : G.commonStart < u) :
    (G.room s j).good u - (G.room s j).collarWidth u ≤ (bandSlab G s j a b).upper u ∧
    (bandSlab G s j a b).upper u ≤ (G.room s j).good u := by
  have pos := (G.room s j).collar_positive u (by rwa [G.common_start])
  by_cases next : j.val + 1 < m
  · rw [bandSlab_upper G s j a b u start next]
    exact ⟨le_rfl, sub_le_self _ pos.le⟩
  · simp only [bandSlab, dite_eq_right next]
    exact ⟨sub_le_self _ pos.le, le_rfl⟩

theorem bandSlab_points (start : G.commonStart < a) (hw : w ∈ (bandSlab G s j a b).points) :
    w ∈ (G.room s j).belowSide := by
  have past := start.trans_le hw.1.1
  have begun : (G.room s j).start < w.re := by rwa [G.common_start]
  have low : (G.room s j).lower w.re < signedHeight s w := hw.2.1
  have high : signedHeight s w ≤ (G.room s j).good w.re :=
    hw.2.2.trans (bandSlab_upper_bounds G s j a b w.re past).2
  obtain ⟨_, mid, top⟩ := (G.room s j).ordered w.re begun
  have collar := (G.room s j).collar_positive w.re begun
  have width := (G.room s j).side_positive w.re begun
  exact ⟨⟨begun, low, by linarith⟩, by linarith⟩

theorem bandSlab_above (positive : 0 < j.val) (start : G.commonStart < a)
    (hw : w ∈ (bandSlab G s j a b).points) : 0 < signedHeight s w := by
  have past := start.trans_le hw.1.1
  let p : Fin m := ⟨j.val - 1, by omega⟩
  obtain ⟨good, small⟩ := (G.room s p).collar_small w.re (by rwa [G.common_start])
  have low : (G.room s j).lower w.re < signedHeight s w := hw.2.1
  rw [G.entering_boundary s j positive w.re past] at low
  change (G.room s p).good w.re - (G.room s p).collarWidth w.re < signedHeight s w at low
  linarith

theorem bandSlab_contains (interval : w.re ∈ Icc a b) (hw : w ∈ (G.room s j).belowSide)
    (inside : w ∉ (G.room s j).fringe) : w ∈ (bandSlab G s j a b).points := by
  have past := G.commonStart_lt_of_mem_room hw.1
  have h : signedHeight s w ≤ (G.room s j).good w.re - (G.room s j).collarWidth w.re :=
    le_of_not_gt (fun gt => inside ⟨hw.1, gt, hw.2⟩)
  exact ⟨interval, hw.1.2.1, h.trans (bandSlab_upper_bounds G s j a b w.re past).1⟩

def centeredLog (z : ℂ) : ℂ :=
  (G.determination s j).logarithm j z - Complex.I * (lateralSign s * (Real.pi / 4) : ℝ)

theorem centeredLog_angle (hw : w ∈ (G.room s j).domain) (height : 0 ≤ signedHeight s w)
    (small : G.error.value w.re < 1) : |(centeredLog G s j w).im| ≤ Real.pi / 4 := by
  have eq : atHeight s w.re (signedHeight s w) = w := by
    apply Complex.ext <;> cases s <;> simp [atHeight, signedHeight, lateralSign]
  have room : atHeight s w.re (signedHeight s w) ∈ (G.room s j).domain := by rw [eq]; exact hw
  have low := ec_phase_nonneg G room le_rfl height small.le
  have high := ec_phase_lt_pi_div_two G room le_rfl small
  rw [ecPhase, eq] at low high
  cases s <;> simp [centeredLog, lateralSign, Complex.mul_im] at low high ⊢ <;>
    rw [abs_le] <;> constructor <;> linarith

theorem centeredLog_re (z : ℂ) :
    (centeredLog G s j z).re = ((G.determination s j).logarithm j z).re := by
  simp [centeredLog, Complex.mul_re]

theorem centeredLog_defect (w : ℂ) :
    pathDefect (centeredLog G s j) w = pathDefect ((G.determination s j).logarithm j) w := by
  unfold pathDefect centeredLog
  rw [fderiv_sub_const]

#print axioms bandSlab_upper
#print axioms bandSlab_points
#print axioms bandSlab_contains
#print axioms centeredLog_angle
#print axioms centeredLog_defect

end Hilbert16.CleanRoom.Route
