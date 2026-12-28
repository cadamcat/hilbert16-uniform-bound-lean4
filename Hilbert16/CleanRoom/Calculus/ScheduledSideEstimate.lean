import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledBandClock
import Hilbert16.CleanRoom.Calculus.ScheduledSideCharge
import Hilbert16.CleanRoom.Calculus.ScheduledSideDomain
import Hilbert16.CleanRoom.Calculus.ScheduledSideGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledSideMaximum
import Hilbert16.CleanRoom.Calculus.ScheduledSidePayment
/-! # A two-stage estimate for the corrected jet

Use the analytic divisor through both sides. At a later target
only the left-column height and the divisor at the point occur.
The exceptional constant in the growth estimate disappears.
Source: `03-separation.tex:435–481,799–899,1335–1374`,
`04-calculus.tex:494–537,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {T : PacketTest F n b R} {p : Fin m}
  {a x K c : ℝ} {S : Fin m → ℂ → ℂ} {g : ℂ → ℂ} {z : ℂ}

theorem SideGeometry.price (h : SideGeometry T p a S) (z : ℂ) (hz : z ∈ closure (sideCut T p a)) :
    0 < (S p z).re ∧ 2 ≤ (Complex.log (S p z)).re ∧
      (S p z).re ≤ Real.exp 1 * T.path.scale p z.re := by
  obtain ⟨after, _⟩ := sideCut_closed hz
  have pos : 0 < (S p z).re := by linarith [h.large z hz p le_rfl]
  obtain ⟨low, high⟩ := abs_le.mp (h.height z hz)
  refine ⟨pos, by linarith [h.depth _ after], (Complex.re_le_norm _).trans ?_⟩
  have nz : S p z ≠ 0 := by intro eq; rw [eq, Complex.zero_re] at pos; exact lt_irrefl _ pos
  rw [FreePath.scale, ← Real.exp_add, ← Real.log_le_iff_le_exp (norm_pos_iff.mpr nz)]
  rw [Complex.log_re] at high
  linarith

set_option maxHeartbeats 1150000 in
theorem SideGeometry.estimate (h : SideGeometry T p a S)
    (hol : DiffContOnCl ℂ g (sideCut T p a)) (nonneg : 0 ≤ K)
    (growth : ∀ w ∈ closure (sideCut T p a), ‖g w‖ ≤ Real.exp (K * (S p w).re + c))
    (axis : ∃ D, ∀ w ∈ sideCut T p a, w.im = 0 → ‖g w‖ ≤ D)
    (left : ∀ w ∈ closure (sideCut T p a), w.re = a → ‖g w‖ ≤ Real.exp (K * (S p w).re))
    (edge : ∀ w ∈ closure (sideCut T p a), ∀ s,
      signedHeight s w = (T.geometry.room s p).side w.re → ‖g w‖ ≤ Real.exp (K * (S p w).re))
    (hit : z ∈ sideCut T p a) :
    ‖g z‖ ≤ Real.exp (K * (sideCharge p T.geometry.sideWeight S z).re +
      K * (Real.exp 1 * T.path.scale p a)) := by
  let A := T.geometry.sideWeight
  let f (z : ℂ) := (K : ℂ) * sideCharge p A S z
  have pos (v) (hv : v ∈ closure (sideCut T p a)) := (h.price v hv).1
  have deep (v) (hv : v ∈ closure (sideCut T p a)) := (h.price v hv).2.1
  have regular : DiffContOnCl ℂ f (sideCut T p a) := (h.charge_regular pos deep A).const_smul (K : ℂ)
  have pay (w) (hw : w ∈ closure (sideCut T p a)) : 0 ≤ (f w).re := by
    unfold f; rw [Complex.re_ofReal_mul]
    exact mul_nonneg nonneg (sideCharge_pos A T.geometry.sideWeight_positive.le
      (fun r hr => by linarith [h.large w hw r hr]) (deep w hw))
  have bound : ‖g z‖ ≤ Real.exp ((f z).re + K * (Real.exp 1 * T.path.scale p a)) := by
    refine sideMaximum (sideCut_open T p a) hol (h.log_regular pos) regular pay
      (fun w hw => (h.argument w hw).1) (fun w hw => (h.argument w hw).2)
      pos h.proper (by unfold FreePath.scale; positivity) nonneg growth axis ?_ hit
    intro w hw
    have cl := frontier_subset_closure hw
    rcases sideCut_frontier h.past hw with eq|⟨s, eq⟩
    · have atLeft := (h.price w cl).2.2
      rw [eq] at atLeft
      exact Or.inl ((left w cl eq).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left atLeft nonneg)))
    right
    have after := (sideCut_closed cl).1
    have paid := h.toSideScales.pay h.past cl eq (h.clock _ after).accurate.le (h.depth _ after)
      (fun r hr => by linarith [h.large w cl r hr])
    unfold f
    rw [Complex.re_ofReal_mul]
    exact (edge w cl s eq).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left paid nonneg))
  simpa only [f, A, Complex.re_ofReal_mul] using bound

#print axioms SideGeometry.estimate

end Hilbert16.CleanRoom.Route
