import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.FamilyCommonSafeColumns.Bounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.EnteringWindowModulus
import Hilbert16.CleanRoom.Calculus.EnteringWindowReady
import Hilbert16.CleanRoom.Calculus.OwnSize
import Hilbert16.CleanRoom.Calculus.ScaleDisplacement
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.SafeColumns.CollarWindow
import Hilbert16.SafeColumns.Columns
/-! # The short windows of expensive column reads

The target's large owning scale forces the exceptional cost to be
large in the case where ordinary growth does not pay the column.
This bounds the distance from the safe column even if numerical
readiness has only been imposed at the target.
Source: `02-flags.tex:842–877`; `03-separation.tex:149–172`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.Blueprint.FamilyCommonSafeColumns
open Hilbert16.CleanRoom.ScaleLoss Hilbert16.OwningSymbols

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- Quantitative closeness of the two real columns from the readiness
at the expensive target. The same modulus covers vertical reads. -/
theorem exists_expensive_column_window (A : ControlledPacketTests F b R ι) (rooms : A.InAngularRooms)
    {length : ℝ} (length0 : 0 < length) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧ ∃ ω : VanishingModulus,
      ∀ i (u : ℝ) sign j z, (A.test i).geometry.commonStart < u →
        z ∈ ((A.test i).geometry.room sign j).belowSide → gate.Ready (A.test i).path z.re →
        ColumnPoint (A.test i) u sign j z →
        (((A.test i).geometry.determination sign j).scale j z).re < (A.test i).path.enteringExceptional j →
        |u - z.re| ≤ length ∧ |u - z.re| ≤ 1 ∧ |u - z.re| ≤ ω.value z.re := by
  let K := A.commonBound
  let B := A.startFloor
  let C := R.collarWindowConstant
  let len := min length 1
  have K0 : 0 < K := A.commonBound_positive
  have len0 : 0 < len := lt_min length0 one_pos
  have C0 : 0 ≤ C := R.collarWindowConstant_positive.le
  obtain ⟨_, D₀, _, _, _, small⟩ :=
    exists_collar_bounds K B C 1 (4 * len) A.polylogBound one_pos (by positivity)
  obtain ⟨ω, modulus⟩ := entering_window_modulus A C0
  obtain ⟨L, large⟩ := exists_ownSize_large A rooms D₀
  refine ⟨farThreshold m L, farThreshold_common A L, ω, fun i u sign j z hu below ready pt costly => ?_⟩
  rcases pt with same | ⟨positive, _, _, win⟩
  · rw [same, sub_self, abs_zero]
    exact ⟨length0.le, zero_le_one, ω.nonnegative _⟩
  let P := (A.test i).path
  let G := (A.test i).geometry
  let p : Fin m := ⟨j.val - 1, by omega⟩
  let D := P.enteringExceptional j
  have Dready : D₀ ≤ D := ((large i sign j z below.1 (farThreshold_ready ready)).1).trans costly.le
  obtain ⟨D1, big, smallGap, _, _⟩ := small _ Dready
  have hv : G.commonStart < z.re := (G.common_start sign j).symm.trans_lt below.1.1
  have lowerSpeed (t : ℝ) (past : min u z.re ≤ t) : Real.exp D * Real.exp (-B) / K ≤ P.rate p t := by
    have H := (lt_min hu hv).trans_le past
    have started := (G.common_start true j).trans_lt H
    have e := G.exceptional_large_speed true j positive t started ((A.geometry_bound i).trans_lt big)
    have floor := A.start_floor i true j positive
    rw [G.common_start] at floor
    have low : Real.exp (-B) ≤ Real.exp (t - P.anchor) :=
      Real.exp_le_exp.mpr (by change P.anchor - B ≤ G.commonStart at floor; linarith)
    exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left low (Real.exp_pos _).le) G.constant_positive
      (A.geometry_bound i)).trans e
  have slope := Hilbert16.SafeColumns.differentiable_and_deriv (P.referenceLog_smooth p)
  have changeLog := Hilbert16.SafeColumns.mul_abs_sub_le_of_le_deriv slope.1
    (s0 := min u z.re) lowerSpeed (by positivity) (min_le_left _ _) (min_le_right _ _)
  have logBound : Real.log (2 + D) ≤ 2 * D := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 2 + D by linarith)
    linarith
  have scaled := changeLog.trans (win.trans (mul_le_mul_of_nonneg_left logBound C0))
  have gap : |z.re - u| ≤ 2 * C * K * Real.exp B * D * Real.exp (-D) := by
    have speed : 0 < Real.exp D * Real.exp (-B) / K := by positivity
    rw [show 2 * C * K * Real.exp B * D * Real.exp (-D) = C * (2 * D) / (Real.exp D * Real.exp (-B) / K) by
      rw [Real.exp_neg, Real.exp_neg]
      field_simp [K0.ne', (Real.exp_pos B).ne', (Real.exp_pos D).ne']
      <;> ring]
    exact (le_div_iff₀ speed).mpr (by rwa [mul_comm |z.re - u|])
  have short : |z.re - u| ≤ len := gap.trans (smallGap.trans_eq (by ring))
  rw [abs_sub_comm]
  exact ⟨short.trans (min_le_left _ _), short.trans (min_le_right _ _),
    modulus i j positive u z.re hu hv big D1 (short.trans (min_le_right _ _)) win⟩

#print axioms exists_expensive_column_window

end Hilbert16.CleanRoom.Series
