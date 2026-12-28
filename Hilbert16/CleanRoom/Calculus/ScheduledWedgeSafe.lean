import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledBandBackstep
import Hilbert16.CleanRoom.Calculus.ScheduledBandPropagation
import Hilbert16.CleanRoom.Calculus.ScheduledScaleWindow
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeBox
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeCover
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeData
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFunctions
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeGrowth
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeOrder
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeStep
import Hilbert16.Separation.InnerLevels
import Hilbert16.Separation.Pending.InnerGoodSlab
/-! # Recovering uniform growth on the safe columns

A small entering term is absorbed in the real part of the next
scale. Otherwise apply the logarithmic box on the preceding wedge,
where the two good contours are in the entering collar.
Source: `03-separation.tex:435–499,1335–1374`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {T : PacketTest F n b R} {p q node : Fin m}
  {a x K B M : ℝ} {S : Fin m → ℂ → ℂ} {g : ℂ → ℂ} {safe : ℝ → Prop}

set_option maxHeartbeats 1500000 in
theorem WedgeData.boxGrowth (D : WedgeData T node a K B S g safe)
    (next : q.val + 1 = p.val) (le : p ≤ node) (price : K ≤ M)
    (later : a ≤ x) (bound : ∀ w ∈ closure (goodCut T p a), x ≤ w.re →
      ‖g w‖ ≤ Real.exp (M * (S p w).re + M * T.path.enteringExceptional p))
    (z : ℂ) (low : signedHeight (wedgeSign z) z < (T.geometry.room (wedgeSign z) q).good z.re)
    (late : x + 1 ≤ z.re) (chosen : safe z.re) (big : B < T.path.enteringExceptional p)
    (expensive : wedgeThreshold T p z.re < T.path.enteringExceptional p) :
    ‖g z‖ ≤ Real.exp (M * (S p z).re + M * boxCost) := by
  have level : q ≤ p := Fin.le_def.mpr (by omega)
  have past := D.past.trans_le later
  have before : x < z.re := by linarith
  have sub := goodCut_mono T level later
  have sub' := goodCut_mono T (le_refl q) later
  have left (w : ℂ) (hw : w ∈ closure (goodCut T q x)) :=
    ((innerGoodDomain_slab_closure T.geometry q past).1 w hw).1
  obtain ⟨large, room⟩ := D.room p q next big
  apply divideScale_le.mp
  refine ((D.coord q).later later).box past
    (divideScale_regular (D.hol.mono (goodCut_mono T (level.trans le) later)) ((D.coord p).regular.mono sub) M)
    (D.price.trans price) large (wedgeLoss_nonneg T p)
    (fun w hw => divideScale_le.mpr (bound w (closure_mono sub hw) (left w hw))) ?_
    ⟨wedgeBandInside (past.trans before) (wedgeSign_height z) le_rfl low, before⟩ (room _ _ later late)
  intro w hw s edge close
  have hit := closure_mono sub hw
  have sign := wedgeSign_on_edge (past.trans_le (left w hw)) edge
  have small := D.entering p q next le z.re chosen expensive w (closure_mono sub' hw)
    (by rw [sign]; exact edge) close
  rw [← Real.exp_zero, divideScale_le, add_zero]
  exact small.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right price
    (zero_le_one.trans ((D.coord p).large _ hit))))

def safePrice (B M : ℝ) := M * (3 + B + boxCost)

theorem safePrice_le (base : 0 ≤ B) (pos : 0 ≤ M) : M ≤ safePrice B M :=
  le_mul_of_one_le_right pos (by linarith [boxCost_pos])

private theorem paySafe {x d y : ℝ} (pos : 0 ≤ M) (base : 0 ≤ B) (large : 1 ≤ x)
    (raw : y ≤ Real.exp (M * x + M * d)) (small : d ≤ B ∨ d ≤ 2 * x ∨ d ≤ boxCost) :
    y ≤ Real.exp (safePrice B M * x) := by
  refine raw.trans (Real.exp_le_exp.mpr ?_)
  rw [safePrice, mul_assoc, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ pos
  have bx := le_mul_of_one_le_right base large
  have cx := le_mul_of_one_le_right boxCost_pos.le large
  rcases small with small|small|small <;> linarith [boxCost_pos]

set_option maxHeartbeats 1300000 in
theorem WedgeData.step (D : WedgeData T node a K B S g safe)
    (next : q.val + 1 = p.val) (le : p ≤ node) (pos : 0 ≤ M) (prev : WedgeStage T q a M S g safe) :
    WedgeStage T p a (safePrice B (stepPrice K M)) S g safe := by
  let x := a + wedgeShift q + 2 * bandDelay
  have later : a ≤ x := by unfold x bandDelay; linarith [wedgeShift_nonneg q, bandSpan_pos]
  have bound := D.nextGrowth next le pos prev
  have price := stepPrice_le K pos
  have cost := D.price.trans price
  have bigger := safePrice_le D.base cost
  intro z hz late
  rw [wedgeShift_step next] at late
  have after : x + 1 ≤ z.re := by unfold x; linarith
  have generalBound := bound z hz (show x ≤ z.re by linarith)
  have large := (D.coord p).large _ hz
  have nonneg := zero_le_one.trans large
  refine ⟨generalBound.trans (Real.exp_le_exp.mpr (add_le_add (mul_le_mul_of_nonneg_right bigger nonneg)
    (mul_le_mul_of_nonneg_right bigger (wedgeLoss_nonneg T p)))), ?_⟩
  intro chosen
  rcases le_or_gt ((T.geometry.room (wedgeSign z) q).good z.re) (signedHeight (wedgeSign z) z) with high|low
  · exact ((D.newBand next le z hz high).2 chosen).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (price.trans bigger) nonneg))
  rcases le_or_gt (T.path.enteringExceptional p) B with small|big
  · exact paySafe cost D.base large generalBound (Or.inl small)
  rcases le_or_gt (T.path.enteringExceptional p) (wedgeThreshold T p z.re) with small|expensive
  · exact paySafe cost D.base large generalBound (Or.inr (Or.inl (small.trans (D.absorb p z hz))))
  exact paySafe cost D.base large (D.boxGrowth next le price later bound z low after chosen big expensive)
    (Or.inr (Or.inr le_rfl))

def wedgePriceAt (K B : ℝ) : ℕ → ℝ
  | 0 => K
  | l + 1 => safePrice B (stepPrice K (wedgePriceAt K B l))

theorem wedgePriceAt_nonneg (price : 0 ≤ K) (base : 0 ≤ B) (l : ℕ) :
    0 ≤ wedgePriceAt K B l := by
  induction l with
  | zero => exact price
  | succ l ih =>
    have pos := price.trans (stepPrice_le K ih)
    exact pos.trans (safePrice_le base pos)

theorem WedgeData.stage (D : WedgeData T node a K B S g safe) (p : Fin m) (le : p ≤ node) :
    WedgeStage T p a (wedgePriceAt K B p.val) S g safe := by
  induction count : p.val generalizing p with
  | zero => exact D.first le count
  | succ l ih =>
    let q : Fin m := ⟨l, by omega⟩
    have next : q.val + 1 = p.val := count.symm
    exact D.step next le (wedgePriceAt_nonneg D.price D.base l)
      (ih q ((show q ≤ p from Fin.le_def.mpr (by omega)).trans le) rfl)

#print axioms WedgeData.boxGrowth
#print axioms WedgeData.step
#print axioms WedgeData.stage

end Hilbert16.CleanRoom.Route
