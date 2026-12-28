import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.FamilyCommonSafeColumns.Collar
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.OwnSize
import Hilbert16.SafeColumns.CollarWindow
import Hilbert16.SafeColumns.Columns
/-! # A vanishing modulus for the length of an active entering window

The predecessor speed has both its ordinary exponential lower bound
in the real time and its exceptional exponential lower bound. Combining
them turns the logarithmic window width into a common modulus at the
target's abscissa.
Source: `02-flags.tex:852–877`; `03-separation.tex:149–172`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- Short active entering windows have a common modulus on the real
line after their exceptional constant exceeds the geometry constant. -/
theorem entering_window_modulus (A : ControlledPacketTests F b R ι) {C : ℝ} (C0 : 0 ≤ C) :
    ∃ ω : VanishingModulus, ∀ i (j : Fin m) (hj : 0 < j.val) (u v : ℝ),
      (A.test i).geometry.commonStart < u → (A.test i).geometry.commonStart < v →
      A.commonBound < (A.test i).path.enteringExceptional j →
      1 ≤ (A.test i).path.enteringExceptional j → |v - u| ≤ 1 →
      |(A.test i).path.referenceLog ⟨j.val - 1, by omega⟩ v -
        (A.test i).path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
          C * Real.log (2 + (A.test i).path.enteringExceptional j) →
      |v - u| ≤ ω.value v := by
  let K := A.commonBound
  let B := A.startFloor
  let c := 4 * C * K * Real.exp ((1 + B) / 2)
  have K0 : 0 < K := A.commonBound_positive
  have c0 : 0 ≤ c := by dsimp [c]; positivity
  let ω : VanishingModulus := {
    value v := c * Real.exp (-(v / 2))
    nonnegative v := mul_nonneg c0 (Real.exp_pos _).le
    tends_zero := by
      have ht : Tendsto (fun v : ℝ => -(v / 2)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
      simpa only [mul_zero, Function.comp_def] using (Real.tendsto_exp_atBot.comp ht).const_mul c }
  refine ⟨ω, fun i j hj u v hu hv big one close win => ?_⟩
  let T := A.test i
  let G := T.geometry
  let P := T.path
  let p : Fin m := ⟨j.val - 1, by omega⟩
  let D := P.enteringExceptional j
  let E := (v - 1 + (D - B)) / 2
  have geoK : G.constant ≤ K := A.geometry_bound i
  have start (l : Fin m) {t : ℝ} (past : G.commonStart < t) : (G.room true l).start < t :=
    (G.common_start true l).trans_lt past
  have rate (t : ℝ) (past : min u v ≤ t) : Real.exp E / K ≤ P.rate p t := by
    have H := (lt_min hu hv).trans_le past
    have htime : v - 1 ≤ t := (le_min (by linarith [(abs_le.mp close).2]) (by linarith)).trans past
    have earliest : P.start < t := G.path_start.trans_lt H
    have last : p ≤ P.smallestNode := by
      have := P.smallest_last
      rw [Fin.le_def]
      omega
    have slow : P.rate P.smallestNode t ≤ P.rate p t := by
      rcases last.eq_or_lt with he | lt
      · rw [he]
      · exact (G.real_rate_order true p p P.smallestNode t (start p H) lt).le
    have ordinary := (G.real_rate_bounds true p P.smallestNode t (start p H)).1
    rw [P.smallest_log t earliest] at ordinary
    have ordinary' := ((div_le_div_of_nonneg_left (Real.exp_pos t).le G.constant_positive geoK).trans ordinary).trans slow
    have exceptional := G.exceptional_large_speed true j hj t (start j H) (geoK.trans_lt big)
    have floor := A.start_floor i true j hj
    rw [G.common_start] at floor
    change Real.exp D * Real.exp (t - P.anchor) / G.constant ≤ P.rate p t at exceptional
    have independent : Real.exp (D - B) / K ≤ P.rate p t := by
      calc
        _ ≤ Real.exp (D - B) / G.constant :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le G.constant_positive geoK
        _ ≤ Real.exp D * Real.exp (t - P.anchor) / G.constant := by
          rw [← Real.exp_add]
          exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) G.constant_positive.le
        _ ≤ _ := exceptional
    rcases le_total (v - 1) (D - B) with h | h
    · exact (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by dsimp [E]; linarith)) K0.le).trans independent
    · exact (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by dsimp [E]; linarith)) K0.le).trans ordinary'
  have slope := Hilbert16.SafeColumns.differentiable_and_deriv (P.referenceLog_smooth p)
  have product := Hilbert16.SafeColumns.mul_abs_sub_le_of_le_deriv slope.1
    (s0 := min u v) rate (by positivity : 0 ≤ Real.exp E / K) (min_le_left _ _) (min_le_right _ _)
  have logBound : Real.log (2 + D) ≤ 2 * D := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 2 + D by linarith)
    linarith
  have bound : Real.exp E / K * |v - u| ≤ C * (2 * D) :=
    product.trans (win.trans (mul_le_mul_of_nonneg_left logBound C0))
  have small : D * Real.exp (-(D / 2)) ≤ 2 := by
    have e := Real.add_one_le_exp (D / 2)
    have h := mul_le_mul_of_nonneg_right (show D ≤ 2 * Real.exp (D / 2) by linarith) (Real.exp_pos (-(D / 2))).le
    rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h
  have amp : C * (2 * D) * K / Real.exp E ≤ ω.value v := by
    change _ ≤ c * Real.exp (-(v / 2))
    have exponent : -E = ((1 + B) / 2) + (-(D / 2)) + (-(v / 2)) := by dsimp [E]; ring
    rw [div_eq_mul_inv, ← Real.exp_neg, exponent, Real.exp_add, Real.exp_add]
    calc
      _ = (2 * C * K * Real.exp ((1 + B) / 2) * Real.exp (-(v / 2))) *
          (D * Real.exp (-(D / 2))) := by ring
      _ ≤ (2 * C * K * Real.exp ((1 + B) / 2) * Real.exp (-(v / 2))) * 2 :=
        mul_le_mul_of_nonneg_left small (by positivity)
      _ = _ := by dsimp [c]; ring
  have h := (le_div_iff₀ (div_pos (Real.exp_pos E) K0)).mpr
    (by simpa only [mul_comm] using bound)
  exact h.trans (by rwa [div_div_eq_mul_div])

#print axioms entering_window_modulus

end Hilbert16.CleanRoom
