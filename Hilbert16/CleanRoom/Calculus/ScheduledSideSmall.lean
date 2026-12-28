import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledBandBackstep
import Hilbert16.CleanRoom.Calculus.ScheduledBandPropagation
import Hilbert16.CleanRoom.Calculus.ScheduledSideCharge
import Hilbert16.CleanRoom.Calculus.ScheduledSideDomain
import Hilbert16.CleanRoom.Calculus.ScheduledSideEstimate
import Hilbert16.CleanRoom.Calculus.ScheduledSideGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledSideGrowth
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeData
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFunctions
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeSafe
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeSmall
/-! # The bound with a fixed delay on the full side domain

Apply the maximum principle after a safe column common to all
bands. The bound at the real locus can depend on the individual
path, since it is absent from the conclusion.
Source: `03-separation.tex:435–499,799–899,1335–1374`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {T : PacketTest F n b R} {p : Fin m}
  {a x K B J : ℝ} {S Z : Fin m → ℂ → ℂ} {g : ℂ → ℂ} {safe : ℝ → Prop} {z : ℂ}

set_option maxHeartbeats 1300000 in
theorem WedgeData.sideSmall (D : WedgeData T p a K B Z g safe)
    (sc : SideGeometry T p a S) (edge : SideFringeBound T p a J S g)
    (reg : DiffContOnCl ℂ g (sideCut T p a))
    (axis : ∃ L, ∀ w ∈ sideCut T p a, w.im = 0 → ‖g w‖ ≤ L)
    (hit : z ∈ innerProxyDomain T.geometry p) (late : a + wedgeSpan m ≤ z.re) :
    ‖g z‖ ≤ Real.exp (sidePrice J K B p * (sideCharge p T.geometry.sideWeight S z).re +
      sidePrice J K B p * (Real.exp 1 * Real.exp (T.path.referenceLog p z.re / 9))) := by
  have level : (p.val : ℝ) ≤ m := by exact_mod_cast p.isLt.le
  have enough : a + wedgeShift p + 2 * bandDelay ≤ z.re := by
    have length : 0 ≤ 2 * bandDelay + 1 := by unfold bandDelay; linarith [bandSpan_pos]
    unfold wedgeSpan at late
    unfold wedgeShift
    linarith [mul_le_mul_of_nonneg_right level length]
  have shift := wedgeShift_nonneg p
  obtain ⟨x, start, before, chosen, early⟩ := D.column z.re (by linarith)
  have cut : a + wedgeShift p < x := by unfold bandDelay at enough; linarith
  have later : a < x := by linarith
  have sub := sideCut_mono T p later.le
  have growth (w : ℂ) (hw : w ∈ closure (sideCut T p x)) := D.sideGrowth sc edge later cut.le hw
  have pos : 0 ≤ sidePrice J K B p :=
    le_trans (mul_nonneg (by norm_num) (wedgePriceAt_nonneg D.price D.base p.val)) (le_max_right _ _)
  obtain ⟨L, realBound⟩ := axis
  have pay : T.path.scale p x ≤ Real.exp (T.path.referenceLog p z.re / 9) :=
    Real.exp_le_exp.mpr (by linarith [early p])
  refine ((sc.later later.le).estimate (reg.mono sub) pos
    (c := sidePrice J K B p * T.path.enteringExceptional p) (fun w hw => (growth w hw).1)
    ⟨L, fun w hw => realBound w (sub hw)⟩ (fun w hw eq => (growth w hw).2 (eq.symm ▸ chosen))
    ?_ ⟨hit, before⟩).trans (Real.exp_le_exp.mpr (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pay (Real.exp_pos _).le) pos)))
  intro w hw s eq
  have past := (sc.past.trans later).trans_le (sideCut_closed hw).1
  obtain ⟨sign, high⟩ := wedgeSign_on_side (T := T) past eq
  exact edge.strong sc (closure_mono sub hw) (by rw [sign]; exact high.le)

#print axioms WedgeData.sideSmall

end Hilbert16.CleanRoom.Route
