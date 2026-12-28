import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledBandBackstep
import Hilbert16.CleanRoom.Calculus.ScheduledBandPropagation
import Hilbert16.CleanRoom.Calculus.ScheduledScaleWindow
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeData
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeGrowth
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeOrder
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeSafe
import Hilbert16.Separation.InnerLevels
import Hilbert16.Separation.Pending.InnerGoodSlab
/-! # Smallness in the completed inner wedge

Divide by the lateral tolerance before the final two-barrier
comparison. A numerical lower bound on the target logarithm
absorbs the left end, independently of the exceptional term.
Source: `03-separation.tex:435–481,1197–1209,1335–1374`,
`04-calculus.tex:540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {T : PacketTest F n b R} {p : Fin m}
  {a x K B c η : ℝ} {S : Fin m → ℂ → ℂ} {g Z : ℂ → ℂ} {safe : ℝ → Prop} {z : ℂ}

def wedgeDepth (K η : ℝ) := 3 * (Real.log (4 * ((K + η⁻¹) * Real.exp 1)) + 1)

set_option maxHeartbeats 1300000 in
theorem WedgeCoordinate.small (h : WedgeCoordinate T p x Z) (past : T.geometry.commonStart < x)
    (hol : DiffContOnCl ℂ g (goodCut T p x)) (growth : 0 ≤ K) (tol : 0 < η)
    (bound : ∀ w ∈ closure (goodCut T p x), ‖g w‖ ≤ Real.exp (K * (Z w).re + c))
    (left : ∀ w ∈ closure (goodCut T p x), w.re = x → ‖g w‖ ≤ Real.exp (K * (Z w).re))
    (edge : ∀ w ∈ closure (goodCut T p x), ∀ s,
      signedHeight s w = (T.geometry.room s p).good w.re → ‖g w‖ ≤ η)
    (hit : z ∈ goodCut T p x) (early : 9 * T.path.referenceLog p x ≤ T.path.referenceLog p z.re)
    (deep : wedgeDepth K η ≤ T.path.referenceLog p z.re) :
    ‖g z‖ ≤ Real.exp 1 * η := by
  let f (w : ℂ) := (η : ℂ)⁻¹ * g w
  have value (w) : ‖f w‖ = η⁻¹ * ‖g w‖ := by
    simp [f, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos tol]
  have pay (w) (hw : w ∈ closure (goodCut T p x)) (d : ℝ) (hw' : ‖g w‖ ≤ Real.exp (K * (Z w).re + d)) :
      ‖f w‖ ≤ Real.exp ((K + η⁻¹) * (Z w).re + d) := by
    rw [value, add_comm K, add_mul, add_assoc, Real.exp_add]
    refine mul_le_mul ?_ hw' (norm_nonneg _) (Real.exp_pos _).le
    exact (le_mul_of_one_le_right (inv_pos.mpr tol).le (h.large w hw)).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have small := h.endsBound (g := f) (M := 0) past (hol.const_smul (η : ℂ)⁻¹)
    (by positivity : 0 ≤ K + η⁻¹) le_rfl (fun w hw => pay w hw c (bound w hw))
    (fun w hw eq => by simpa only [add_zero] using pay w hw 0 (by rw [add_zero]; exact left w hw eq))
    (fun w hw s side => by rw [value, Real.exp_zero, inv_mul_le_iff₀ tol, mul_one]; exact edge w hw s side)
    hit
  rw [value, inv_mul_le_iff₀ tol, mul_comm η, zero_add] at small
  refine small.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) tol.le)
  rw [← Real.exp_log (by positivity : 0 < 4 * ((K + η⁻¹) * Real.exp 1)),
    ← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
  unfold wedgeDepth at deep
  linarith [(abs_le.mp (h.height z (subset_closure hit))).1]

def wedgeSpan (m : ℕ) : ℝ := m * (2 * bandDelay + 1) + 2 * bandDelay

theorem wedgeSpan_nonneg (m : ℕ) : 0 ≤ wedgeSpan m := by
  have := bandSpan_pos
  unfold wedgeSpan bandDelay
  positivity

theorem WedgeData.small (D : WedgeData T p a K B S g safe) (tol : 0 < η)
    (edge : ∀ w ∈ closure (goodCut T p a), ∀ s,
      signedHeight s w = (T.geometry.room s p).good w.re → ‖g w‖ ≤ η)
    (hit : z ∈ innerGoodDomain T.geometry p) (late : a + wedgeSpan m ≤ z.re)
    (deep : wedgeDepth (wedgePriceAt K B p.val) η ≤ T.path.referenceLog p z.re) :
    ‖g z‖ ≤ Real.exp 1 * η := by
  have level : (p.val : ℝ) ≤ m := by exact_mod_cast p.isLt.le
  have enough : a + wedgeShift p + 2 * bandDelay ≤ z.re := by
    have length : 0 ≤ 2 * bandDelay + 1 := by unfold bandDelay; linarith [bandSpan_pos]
    unfold wedgeSpan at late
    unfold wedgeShift
    linarith [mul_le_mul_of_nonneg_right level length]
  have shift := wedgeShift_nonneg p
  obtain ⟨x, start, before, chosen, early⟩ := D.column z.re (by linarith)
  have cut : a + wedgeShift p ≤ x := by unfold bandDelay at enough; linarith
  have later : a ≤ x := by linarith
  have past := D.past.trans_le later
  have sub := goodCut_mono T (le_refl p) later
  have previous (w : ℂ) (hw : w ∈ closure (goodCut T p x)) :=
    D.stage p le_rfl w (closure_mono sub hw) (cut.trans ((innerGoodDomain_slab_closure T.geometry p past).1 w hw).1)
  exact ((D.coord p).later later).small (c := wedgePriceAt K B p.val * T.path.enteringExceptional p) past
    (D.hol.mono sub) (wedgePriceAt_nonneg D.price D.base p.val) tol
    (fun w hw => (previous w hw).1) (fun w hw eq => (previous w hw).2 (eq.symm ▸ chosen))
    (fun w hw => edge w (closure_mono sub hw)) ⟨hit, before⟩ (early p) deep

#print axioms WedgeCoordinate.small
#print axioms WedgeData.small

end Hilbert16.CleanRoom.Route
