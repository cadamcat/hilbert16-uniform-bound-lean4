import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledBandBackstep
import Hilbert16.CleanRoom.Calculus.ScheduledBandPropagation
import Hilbert16.CleanRoom.Calculus.ScheduledScaleWindow
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeCover
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeData
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFunctions
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeGrowth
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeOrder
import Hilbert16.Separation.InnerLevels
import Hilbert16.Separation.Pending.InnerGoodSlab
/-! # The next growth bound on the full inner wedge

Use the previous safe estimate only at the left cut. The
exceptional term at the previous level is allowed in the growth
hypothesis of the two-barrier theorem and drops out of its conclusion.
Source: `03-separation.tex:435–481,1335–1374`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {T : PacketTest F n b R} {p q node : Fin m}
  {a x K B M : ℝ} {S : Fin m → ℂ → ℂ} {g : ℂ → ℂ} {safe : ℝ → Prop}

def stepPrice (K M : ℝ) := K + 4 * (M * Real.exp 1)

theorem stepPrice_le (K : ℝ) (pos : 0 ≤ M) : K ≤ stepPrice K M := by
  unfold stepPrice
  exact le_add_of_nonneg_right (by positivity)

theorem WedgeData.newBand (D : WedgeData T node a K B S g safe)
    (next : q.val + 1 = p.val) (le : p ≤ node) (z : ℂ) (hz : z ∈ closure (goodCut T p a))
    (above : (T.geometry.room (wedgeSign z) q).good z.re ≤ signedHeight (wedgeSign z) z) :
    ‖g z‖ ≤ Real.exp (K * (S p z).re + K * T.path.enteringExceptional p) ∧
      (safe z.re → ‖g z‖ ≤ Real.exp (K * (S p z).re)) := by
  obtain ⟨after, below⟩ := (innerGoodDomain_slab_closure T.geometry p D.past).1 z hz
  exact D.raw p le z hz (nextBandOutside next (D.past.trans_le after) (below _) above)

set_option maxHeartbeats 1300000 in
theorem WedgeData.nextGrowth (D : WedgeData T node a K B S g safe)
    (next : q.val + 1 = p.val) (le : p ≤ node) (pos : 0 ≤ M)
    (prev : WedgeStage T q a M S g safe)
    (z : ℂ) (hz : z ∈ closure (goodCut T p a))
    (late : a + wedgeShift q + 2 * bandDelay ≤ z.re) :
    ‖g z‖ ≤ Real.exp (stepPrice K M * (S p z).re + stepPrice K M * T.path.enteringExceptional p) := by
  have large := (D.coord p).large _ hz
  have loss := wedgeLoss_nonneg T p
  have paid : ‖g z‖ ≤ Real.exp (K * (S p z).re + (K * T.path.enteringExceptional p + 4 * (M * Real.exp 1))) := by
    rcases le_or_gt ((T.geometry.room (wedgeSign z) q).good z.re) (signedHeight (wedgeSign z) z) with high|low
    · refine (D.newBand next le z hz high).1.trans (Real.exp_le_exp.mpr ?_)
      rw [← add_assoc]
      exact le_add_of_nonneg_right (by positivity)
    have shift := wedgeShift_nonneg q
    obtain ⟨x, start, before, chosen, early⟩ := D.column z.re (by linarith)
    have cut : a + wedgeShift q ≤ x := by unfold bandDelay at late; linarith
    have later : a ≤ x := by linarith
    have past := D.past.trans_le later
    have level : q ≤ p := Fin.le_def.mpr (by omega)
    have sub := goodCut_mono T (le_refl q) later
    have sub' := goodCut_mono T level later
    have previous (w : ℂ) (hw : w ∈ closure (goodCut T q x)) :=
      prev w (closure_mono sub hw) (cut.trans ((innerGoodDomain_slab_closure T.geometry q past).1 w hw).1)
    refine ((D.coord q).later later).advance (c := M * T.path.enteringExceptional q) past
      ((D.coord p).later later) level (D.hol.mono (goodCut_mono T (level.trans le) later))
      pos D.price loss (fun w hw => (previous w hw).1) (fun w hw eq => (previous w hw).2 (eq.symm ▸ chosen))
      ?_ ⟨wedgeBandInside (past.trans before) (wedgeSign_height z) le_rfl low, before⟩ (early q)
    intro w hw s edge
    have startW := past.trans_le ((innerGoodDomain_slab_closure T.geometry q past).1 w hw).1
    have sign := wedgeSign_on_edge startW edge
    exact (D.newBand next le w (closure_mono sub' hw) (by rw [sign]; exact edge.ge)).1
  apply paid.trans
  rw [Real.exp_le_exp, stepPrice, add_mul, add_mul]
  have cost : 0 ≤ 4 * (M * Real.exp 1) := by positivity
  linarith [le_mul_of_one_le_right cost large, mul_nonneg cost loss]

#print axioms WedgeData.newBand
#print axioms WedgeData.nextGrowth

end Hilbert16.CleanRoom.Route
