import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledScaleWindow
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeGrowth
import Hilbert16.Separation.InnerLevels
import Hilbert16.Separation.InnerMaximum
import Hilbert16.Separation.Pending.CoshBarrier
import Hilbert16.Separation.Pending.InnerGoodSlab
/-! # The short logarithmic box about a safe column

A bound on the lateral boundary within the box and a weaker
global estimate on its ends suffice. The cost of the ends is
uniform because the logarithmic radius grows with the exceptional
constant of the path.
Source: `03-separation.tex:483–499,1335–1374`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Bornology Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {T : PacketTest F n b R} {p q : Fin m}
  {a x K M D c : ℝ} {S Z g : ℂ → ℂ} {z : ℂ}

def boxCost : ℝ := 2 * Real.cosh (1 / 2) / Real.cos ((1 / 2) * (Real.pi / 2))

theorem boxCost_pos : 0 < boxCost := by
  have pos : 0 < Real.cos ((1 / 2) * (Real.pi / 2)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  exact div_pos (mul_pos two_pos (Real.cosh_pos _)) pos

theorem boxPayment (nonneg : 0 ≤ K) (large : 0 ≤ D) :
    K * D / Real.cos ((1 / 2) * (Real.pi / 2)) *
      (Real.cosh (1 / 2) / Real.cosh ((1 / 2) * (2 * Real.log (2 + D)))) ≤ K * boxCost := by
  have pos : 0 < Real.cos ((1 / 2) * (Real.pi / 2)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [show (1 / 2 : ℝ) * (2 * Real.log (2 + D)) = Real.log (2 + D) by ring]
  have low : D ≤ 2 * Real.cosh (Real.log (2 + D)) := by
    rw [Real.cosh_eq, Real.exp_log (by linarith : 0 < 2 + D)]
    linarith [Real.exp_pos (-Real.log (2 + D))]
  have cost := mul_le_mul_of_nonneg_left ((div_le_iff₀ (Real.cosh_pos _)).mpr low)
    (div_nonneg (mul_nonneg nonneg (Real.cosh_pos (1 / 2)).le) pos.le)
  unfold boxCost
  convert cost using 1 <;> ring

set_option maxHeartbeats 2400000 in
theorem WedgeCoordinate.box (h : WedgeCoordinate T q a S) (past : T.geometry.commonStart < a)
    (hol : DiffContOnCl ℂ g (goodCut T q a)) (nonneg : 0 ≤ K) (large : 1 ≤ Real.log (2 + D))
    (loss : 0 ≤ D) (bound : ∀ w ∈ closure (goodCut T q a), ‖g w‖ ≤ Real.exp (K * D))
    (side : ∀ w ∈ closure (goodCut T q a), ∀ s,
      signedHeight s w = (T.geometry.room s q).good w.re →
      |T.path.referenceLog q w.re - T.path.referenceLog q z.re| ≤ 4 * Real.log (2 + D) → ‖g w‖ ≤ 1)
    (hit : z ∈ goodCut T q a)
    (room : 4 * Real.log (2 + D) ≤ T.path.referenceLog q z.re - T.path.referenceLog q a) :
    ‖g z‖ ≤ Real.exp (K * boxCost) := by
  let f := T.path.referenceLog q
  let X := f z.re
  let r := 4 * Real.log (2 + D)
  let U := goodCut T q a
  let V := U ∩ {v : ℂ | |f v.re - X| < r}
  have sub : V ⊆ U := inter_subset_left
  have cont : Continuous (fun v : ℂ => |f v.re - X|) :=
    (((T.path.referenceLog_smooth q).continuous.comp Complex.continuous_re).sub continuous_const).abs
  have opened : IsOpen V := ((innerGoodDomain_isOpen _ _).inter
    (isOpen_Ioi.preimage Complex.continuous_re)).inter (isOpen_lt cont continuous_const)
  have size : closure V ⊆ {v : ℂ | |f v.re - X| ≤ r} :=
    closure_minimal (fun v hv => (show |f v.re - X| < r from hv.2).le) (isClosed_le cont continuous_const)
  have bounded : IsBounded V := by
    obtain ⟨b, later⟩ := eventually_atTop.mp ((T.geometry.reference_diverges q).eventually
      (eventually_ge_atTop (X + r)))
    refine isBounded_iff_forall_norm_le.mpr ⟨max |a| |b| + 1, fun w hw => ?_⟩
    have right : w.re ≤ b := by
      by_contra! hlt
      have gt : X + r ≤ f w.re := later _ hlt.le
      exact (not_lt_of_ge (by linarith : r ≤ f w.re - X)) (abs_lt.mp hw.2).2
    have re : |w.re| ≤ max |a| |b| := abs_le.mpr
      ⟨(neg_le.mpr ((neg_le_abs _).trans (le_max_left _ _))).trans (le_of_lt hw.1.2),
        right.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    exact (Complex.norm_le_abs_re_add_abs_im _).trans
      (add_le_add re (h.strip w (subset_closure hw.1)))
  obtain ⟨_, fr⟩ := innerGoodDomain_slab_closure T.geometry q past
  have front (w : ℂ) (hw : w ∈ frontier V) : ‖g w‖ ≤ Real.exp 0 ∨
      (2 * Real.log (2 + D) ≤ |(Complex.log (S w)).re - X| ∧ ‖g w‖ ≤ Real.exp (0 + K * D)) := by
    have cl := frontier_subset_closure hw
    have inU := closure_mono sub cl
    have stop : w ∉ V := by rw [← opened.interior_eq]; exact hw.2
    have pay : r ≤ |f w.re - X| ∨ ‖g w‖ ≤ 1 := by
      by_cases endPt : r ≤ |f w.re - X|
      · exact Or.inl endPt
      have miss : w ∉ U := fun yes => stop ⟨yes, lt_of_not_ge endPt⟩
      have edge : w ∈ frontier U := ⟨inU, fun h => miss (interior_subset h)⟩
      rcases fr _ edge with eq|⟨s, high⟩
      · left
        rw [eq]
        exact room.trans (by rw [abs_sub_comm]; exact le_abs_self _)
      · exact Or.inr (side _ inU _ high (size cl))
    rw [Real.exp_zero, zero_add]
    rcases pay with endPt|small
    · right
      refine ⟨?_, bound _ inU⟩
      have diff := abs_sub_le (f w.re) (Complex.log (S w)).re X
      have check : |f w.re - (Complex.log (S w)).re| ≤ 1 := by rw [abs_sub_comm]; exact h.height _ inU
      unfold r at endPt
      linarith
    · exact Or.inl small
  have center : z ∈ V := ⟨hit, by
    change |X - X| < 4 * Real.log (2 + D)
    rw [sub_self, abs_zero]
    linarith⟩
  have estimate := norm_le_of_cosh_barrier (κ := 1 / 2) (R := 2 * Real.log (2 + D))
    (A := 0) (B := K * D) (x₀ := X)
    bounded (hol.mono sub) (h.logarithm.mono sub) (by norm_num) (by norm_num)
    (by linarith) (mul_nonneg nonneg loss) (fun w hw => (h.angle w (closure_mono sub hw)).le)
    front center (h.height z (subset_closure hit))
  rw [zero_add] at estimate
  exact estimate.trans (Real.exp_le_exp.mpr (boxPayment nonneg loss))

#print axioms boxPayment
#print axioms WedgeCoordinate.box

end Hilbert16.CleanRoom.Route
