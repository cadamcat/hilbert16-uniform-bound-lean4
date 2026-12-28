import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledScaleWindow
import Hilbert16.CleanRoom.Calculus.ScheduledSideDomain
import Hilbert16.CleanRoom.Calculus.ScheduledSideEstimate
import Hilbert16.CleanRoom.Calculus.ScheduledSideGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledSideScale
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeCover
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeData
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFunctions
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeSafe
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeSmall
import Hilbert16.Separation.InnerLevels
/-! # Growth up to the lateral edges

The correction used through the side has its own analytic scale.
On the inner wedge both corrected scales approximate the same
determination, so only a constant factor is lost in the exponent.
Source: `03-separation.tex:435–499,1335–1374`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {T : PacketTest F n b R} {p : Fin m}
  {a x K B J : ℝ} {S Z : Fin m → ℂ → ℂ} {g : ℂ → ℂ} {safe : ℝ → Prop} {z : ℂ}

def sidePrice (J K B : ℝ) (p : Fin m) := max J (3 * wedgePriceAt K B p.val)

def SideFringeBound (T : PacketTest F n b R) (p : Fin m) (a J : ℝ)
    (S : Fin m → ℂ → ℂ) (g : ℂ → ℂ) : Prop :=
  ∀ z ∈ closure (sideCut T p a), z ∈ (T.geometry.room (wedgeSign z) p).fringe →
    ‖g z‖ ≤ Real.exp (J * (S p z).re)

theorem SideFringeBound.strong (h : SideFringeBound T p a J S g)
    (sc : SideGeometry T p a S) (hz : z ∈ closure (sideCut T p a))
    (high : (T.geometry.room (wedgeSign z) p).good z.re ≤ signedHeight (wedgeSign z) z) :
    ‖g z‖ ≤ Real.exp (sidePrice J K B p * (S p z).re) := by
  obtain ⟨after, below⟩ := sideCut_closed hz
  exact (h z hz (sideAboveGood (T := T) (sc.past.trans_le after) high (below _))).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (sc.price z hz).1.le))

theorem SideGeometry.compare (sc : SideGeometry T p a S) (coord : WedgeCoordinate T p a (Z p))
    (hz : z ∈ goodCut T p a) :
    (Z p z).re ≤ 3 * (S p z).re := by
  have side := subset_closure (goodCut_sideCut T p a hz)
  obtain ⟨j, hj, hit, top⟩ := wedgeCover (G := T.geometry) hz.1.1 (wedgeSign_height z) (hz.1.2 _).le
  have first := coord.near j hj z hz.2.le hit.1 top
  have second := sc.near p le_rfl z side j hj hit.1 (fun _ => top)
  have le : ‖Z p z - S p z‖ ≤ 1 + 1 := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add first (by rw [norm_sub_rev]; exact second))
  have sub := (Complex.re_le_norm _).trans le
  rw [Complex.sub_re] at sub
  linarith [sc.large z side p le_rfl]

theorem WedgeData.sideGrowth (D : WedgeData T p a K B Z g safe)
    (sc : SideGeometry T p a S) (edge : SideFringeBound T p a J S g)
    (later : a < x) (cut : a + wedgeShift p ≤ x)
    (hz : z ∈ closure (sideCut T p x)) :
    ‖g z‖ ≤ Real.exp (sidePrice J K B p * (S p z).re +
      sidePrice J K B p * T.path.enteringExceptional p) ∧
    (safe z.re → ‖g z‖ ≤ Real.exp (sidePrice J K B p * (S p z).re)) := by
  have mem := closure_mono (sideCut_mono T p later.le) hz
  have after := (sideCut_closed hz).1
  let M := wedgePriceAt K B p.val
  let P := sidePrice J K B p
  have pos : 0 ≤ M := wedgePriceAt_nonneg D.price D.base _
  have price : 3 * M ≤ P := le_max_right _ _
  have loss := wedgeLoss_nonneg T p
  rcases le_or_gt ((T.geometry.room (wedgeSign z) p).good z.re) (signedHeight (wedgeSign z) z) with high|low
  · have bound := edge.strong (K := K) (B := B) sc mem high
    exact ⟨bound.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right
      (mul_nonneg (by change 0 ≤ P; linarith) loss))), fun _ => bound⟩
  have hit : z ∈ goodCut T p a :=
    ⟨wedgeBandInside (sc.past.trans (later.trans_le after)) (wedgeSign_height z) le_rfl low,
      later.trans_le after⟩
  have inner := D.stage p le_rfl z (subset_closure hit) (cut.trans after)
  have paid : M * (Z p z).re ≤ P * (S p z).re := by
    refine (mul_le_mul_of_nonneg_left (sc.compare (Z := Z) (D.coord p) hit) pos).trans ?_
    rw [← mul_assoc, mul_comm M]
    exact mul_le_mul_of_nonneg_right price (sc.price z mem).1.le
  exact ⟨inner.1.trans (Real.exp_le_exp.mpr (add_le_add paid
    (mul_le_mul_of_nonneg_right (by change M ≤ P; linarith) loss))),
    fun chosen => (inner.2 chosen).trans (Real.exp_le_exp.mpr paid)⟩

#print axioms SideGeometry.compare
#print axioms WedgeData.sideGrowth

end Hilbert16.CleanRoom.Route
