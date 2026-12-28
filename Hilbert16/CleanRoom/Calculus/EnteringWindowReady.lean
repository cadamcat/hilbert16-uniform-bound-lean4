import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.FamilyCommonSafeColumns.Bounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.EnteringWindowModulus
import Hilbert16.CleanRoom.Calculus.ScaleDisplacement
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.SafeColumns.CollarWindow
import Hilbert16.SafeColumns.Collars
import Hilbert16.SafeColumns.Columns
/-! # A common gate for the time span of entering windows

The active window's numerical inequality forces a large exceptional
constant when the owning scale is far out. The predecessor's exceptional
speed then puts the two read columns inside any fixed positive span.
Source: `02-flags.tex:842–877`; `03-separation.tex:149–172`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.FamilyCommonSafeColumns
open Hilbert16.CleanRoom.ScaleLoss

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- Beyond a numerical threshold, every active window is short and its
length is bounded by the common modulus at the read target. -/
theorem controlledFamily_entering_window_ready (A : ControlledPacketTests F b R ι) {C length : ℝ}
    (C0 : 0 ≤ C) (length0 : 0 < length) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧ ∃ ω : VanishingModulus,
      ∀ i (j : Fin m) (positive : 0 < j.val) (u v : ℝ),
        (A.test i).geometry.commonStart < u → (A.test i).geometry.commonStart < v →
        gate.Ready (A.test i).path u →
        (A.test i).path.scale j u / Real.rpow ((A.test i).path.referenceLog j u) ((A.test i).geometry.sidePower + 3) <
          (A.test i).path.enteringExceptional j →
        |(A.test i).path.referenceLog ⟨j.val - 1, by omega⟩ v -
          (A.test i).path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
          C * Real.log (2 + (A.test i).path.enteringExceptional j) →
        |v - u| ≤ length ∧ |v - u| ≤ 1 ∧ |v - u| ≤ ω.value v := by
  let K := A.commonBound
  let B := A.startFloor
  let len := min length 1
  have K0 : 0 < K := A.commonBound_positive
  have len0 : 0 < len := lt_min length0 one_pos
  obtain ⟨F₀, D₀, F₁, scale, D_le, small⟩ :=
    exists_collar_bounds K B C 1 (4 * len) A.polylogBound one_pos (by positivity)
  obtain ⟨ω, modulus⟩ := entering_window_modulus A C0
  refine ⟨farThreshold m F₀, farThreshold_common A F₀, ω, fun i j positive u v hu hv ready active win => ?_⟩
  let P := (A.test i).path
  let G := (A.test i).geometry
  let p : Fin m := ⟨j.val - 1, by omega⟩
  let D := P.enteringExceptional j
  have own := (farThreshold_ready ready).log j
  have order : G.sidePower + 3 ≤ 7 := by linarith [G.sidePower_upper]
  obtain ⟨huge, _, _⟩ := Hilbert16.SafeColumns.exceptional_controls_owner (F₁.trans own) own scale order active
  have Dready : D₀ ≤ D := D_le.trans ((Real.exp_le_exp.mpr (by linarith)).trans huge.le)
  obtain ⟨D1, big, smallGap, _, _⟩ := small _ Dready
  have lowerSpeed (t : ℝ) (past : min u v ≤ t) : Real.exp D * Real.exp (-B) / K ≤ P.rate p t := by
    have H := (lt_min hu hv).trans_le past
    have gK := A.geometry_bound i
    have started := (G.common_start true j).trans_lt H
    have e := G.exceptional_large_speed true j positive t started (gK.trans_lt big)
    have floor := A.start_floor i true j positive
    rw [G.common_start] at floor
    have low : Real.exp (-B) ≤ Real.exp (t - P.anchor) :=
      Real.exp_le_exp.mpr (by change P.anchor - B ≤ G.commonStart at floor; linarith)
    exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left low (Real.exp_pos _).le) G.constant_positive gK).trans e
  have slope := Hilbert16.SafeColumns.differentiable_and_deriv (P.referenceLog_smooth p)
  have changeLog := Hilbert16.SafeColumns.mul_abs_sub_le_of_le_deriv slope.1
    (s0 := min u v) lowerSpeed (by positivity) (min_le_left _ _) (min_le_right _ _)
  have logBound : Real.log (2 + D) ≤ 2 * D := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 2 + D by linarith)
    linarith
  have scaled := changeLog.trans (win.trans (mul_le_mul_of_nonneg_left logBound C0))
  have gap : |v - u| ≤ 2 * C * K * Real.exp B * D * Real.exp (-D) := by
    have speed : 0 < Real.exp D * Real.exp (-B) / K := by positivity
    rw [show 2 * C * K * Real.exp B * D * Real.exp (-D) = C * (2 * D) / (Real.exp D * Real.exp (-B) / K) by
      rw [Real.exp_neg, Real.exp_neg]
      field_simp [K0.ne', (Real.exp_pos B).ne', (Real.exp_pos D).ne']
      <;> ring]
    exact (le_div_iff₀ speed).mpr (by rwa [mul_comm |v - u|])
  have short : |v - u| ≤ len := gap.trans (smallGap.trans_eq (by ring))
  exact ⟨short.trans (min_le_left _ _), short.trans (min_le_right _ _),
    modulus i j positive u v hu hv big D1 (short.trans (min_le_right _ _)) win⟩

#print axioms controlledFamily_entering_window_ready

end Hilbert16.CleanRoom
