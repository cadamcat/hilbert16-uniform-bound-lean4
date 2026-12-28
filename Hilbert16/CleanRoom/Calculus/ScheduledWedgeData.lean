import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledBandBackstep
import Hilbert16.CleanRoom.Calculus.ScheduledBandPropagation
import Hilbert16.CleanRoom.Calculus.ScheduledScaleWindow
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFunctions
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeMaximum
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeOrder
import Hilbert16.Separation.InnerLevels
import Hilbert16.Separation.InnerMaximum
import Hilbert16.Separation.Pending.InnerGoodSlab
/-! # The estimates used at successive good contours

On a fixed path we use one corrected function and the restrictions
of the same corrected scales on all later cuts. The constants for
the starting bounds and the logarithmic boxes are uniform over
the family.
Source: `03-separation.tex:435–499,1335–1374`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {T : PacketTest F n b R} {p q node : Fin m}
  {a x K B : ℝ} {S : Fin m → ℂ → ℂ} {g : ℂ → ℂ} {safe : ℝ → Prop}

theorem wedgeLoss_nonneg (T : PacketTest F n b R) (p : Fin m) : 0 ≤ T.path.enteringExceptional p := by
  unfold FreePath.enteringExceptional
  split
  · exact exceptional_nonneg _
  · exact le_rfl

def wedgeThreshold (T : PacketTest F n b R) (p : Fin m) (u : ℝ) :=
  T.path.scale p u / Real.rpow (T.path.referenceLog p u) (T.geometry.sidePower + 3)

structure WedgeData (T : PacketTest F n b R) (node : Fin m) (a K B : ℝ)
    (S : Fin m → ℂ → ℂ) (g : ℂ → ℂ) (safe : ℝ → Prop) : Prop where
  past : T.geometry.commonStart < a
  price : 0 ≤ K
  base : 0 ≤ B
  coord : ∀ j, WedgeCoordinate T j a (S j)
  hol : DiffContOnCl ℂ g (goodCut T node a)
  column : ∀ u, a + 2 * bandDelay ≤ u → ∃ x, u - 2 * bandSpan ≤ x ∧ x < u ∧ safe x ∧
    ∀ j, 9 * T.path.referenceLog j x ≤ T.path.referenceLog j u
  room : ∀ p q : Fin m, q.val + 1 = p.val → B < T.path.enteringExceptional p →
    1 ≤ Real.log (2 + T.path.enteringExceptional p) ∧ ∀ x u, a ≤ x → x + 1 ≤ u →
      4 * Real.log (2 + T.path.enteringExceptional p) ≤ T.path.referenceLog q u - T.path.referenceLog q x
  absorb : ∀ j, ∀ z ∈ closure (goodCut T j a), wedgeThreshold T j z.re ≤ 2 * (S j z).re
  raw : ∀ j, j ≤ node → ∀ z ∈ closure (goodCut T j a),
    z ∈ (T.geometry.room (wedgeSign z) j).belowSide →
      ‖g z‖ ≤ Real.exp (K * (S j z).re + K * T.path.enteringExceptional j) ∧
      (safe z.re → ‖g z‖ ≤ Real.exp (K * (S j z).re))
  entering : ∀ p q : Fin m, q.val + 1 = p.val → p ≤ node → ∀ u, safe u →
    wedgeThreshold T p u < T.path.enteringExceptional p →
    ∀ z ∈ closure (goodCut T q a),
      signedHeight (wedgeSign z) z = (T.geometry.room (wedgeSign z) q).good z.re →
      |T.path.referenceLog q z.re - T.path.referenceLog q u| ≤ 4 * Real.log (2 + T.path.enteringExceptional p) →
      ‖g z‖ ≤ Real.exp (K * (S p z).re)

def wedgeShift (j : Fin m) : ℝ := j.val * (2 * bandDelay + 1)

theorem wedgeShift_nonneg (j : Fin m) : 0 ≤ wedgeShift j := by
  unfold wedgeShift bandDelay
  have := bandSpan_pos
  positivity

theorem wedgeShift_step (next : q.val + 1 = p.val) :
    wedgeShift p = wedgeShift q + 2 * bandDelay + 1 := by
  unfold wedgeShift
  rw [← next, Nat.cast_add, Nat.cast_one]
  ring

def WedgeStage (T : PacketTest F n b R) (p : Fin m) (a K : ℝ) (S : Fin m → ℂ → ℂ)
    (g : ℂ → ℂ) (safe : ℝ → Prop) : Prop :=
  ∀ z ∈ closure (goodCut T p a), a + wedgeShift p ≤ z.re →
    ‖g z‖ ≤ Real.exp (K * (S p z).re + K * T.path.enteringExceptional p) ∧
    (safe z.re → ‖g z‖ ≤ Real.exp (K * (S p z).re))

theorem WedgeData.first (D : WedgeData T node a K B S g safe) (le : p ≤ node) (root : p.val = 0) :
    WedgeStage T p a K S g safe := by
  intro z hz _
  obtain ⟨after, below⟩ := (innerGoodDomain_slab_closure T.geometry p D.past).1 z hz
  exact D.raw p le z hz (firstBelowGood root (D.past.trans_le after) (wedgeSign_height z) (below _))

#print axioms WedgeData.first
#print axioms wedgeLoss_nonneg

end Hilbert16.CleanRoom.Route
