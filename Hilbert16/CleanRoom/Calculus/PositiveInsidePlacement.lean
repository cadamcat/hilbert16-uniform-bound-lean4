import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Tools.JointLawFinalSideBarrierSlope
import Hilbert16.FlagContours.Slice
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsPhases
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsRooms
/-! # Inside a good contour, read at one point

A point of a given geometry at or below its good contour has band phase at most the good phase there. A second
geometry with the same band logarithm at the point and a smaller angle over its rate has a larger good phase, and its
own phase is strictly monotone along its own vertical line; so the point lies strictly below its good contour. Only the
values at the point are compared.
Source: `03-separation.tex:1118–1147,1288–1299`; `04-calculus.tex:561–571`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.FlagContours
open Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Goods

variable {m k : ℕ} {F : FlagSignature m k}

/-- The phase at a height of the room at or below the good contour is at most the good phase, which is the arccosine of
the angle over the rate. -/
theorem phase_le_arccos_of_le_good {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (j : Fin m) {u h : ℝ}
    (inside : atHeight sign u h ∈ (G.room sign j).domain) (below : h ≤ (G.room sign j).good u)
    (small : G.error.value u < 1) :
    th (G.determination sign j) sign j u h ≤ Real.arccos (G.epsilon j / P.rate j u) := by
  have past : (G.room sign j).start < u := by simpa only [atHeight_re] using inside.1
  rw [← ec_good_phase_eq_arccos G past]
  exact (ec_phase_strictMonoOn G past (show j ≤ j from le_rfl) small).monotoneOn
    ((ec_atHeight_mem_band_iff _ u h).mp inside).2
    ((ec_atHeight_mem_band_iff _ u _).mp (ec_good_height_mem_band _ past)).2 below

/-- A height of the room at which the phase is below the good phase lies strictly below the good contour. -/
theorem lt_good_of_phase_lt {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (j : Fin m) {u h : ℝ}
    (inside : atHeight sign u h ∈ (G.room sign j).domain) (small : G.error.value u < 1)
    (phase : th (G.determination sign j) sign j u h < Real.arccos (G.epsilon j / P.rate j u)) :
    h < (G.room sign j).good u := by
  have past : (G.room sign j).start < u := by simpa only [atHeight_re] using inside.1
  by_contra! above
  have mono := (ec_phase_strictMonoOn G past (show j ≤ j from le_rfl) small).monotoneOn
    ((ec_atHeight_mem_band_iff _ u _).mp (ec_good_height_mem_band _ past)).2
    ((ec_atHeight_mem_band_iff _ u h).mp inside).2 above
  have good := ec_good_phase_eq_arccos G past
  change ecPhase G sign j j u ((G.room sign j).good u) ≤ ecPhase G sign j j u h at mono
  rw [good] at mono
  change Real.arccos (G.epsilon j / P.rate j u) ≤ th (G.determination sign j) sign j u h at mono
  linarith

/-- A point at or below the good contour of a given geometry lies strictly below the good contour of a second geometry
with the same band logarithm at the point, an angle over its rate strictly smaller, and the point in its room.
Source: `03-separation.tex:1118–1147,1288–1299`; `04-calculus.tex:561–571`. -/
theorem lt_good_at_point {P P' : FreePath F} (O : AngularGeometry P) (T : AngularGeometry P') (sign : Bool)
    (j : Fin m) {u h : ℝ} (hzO : atHeight sign u h ∈ (O.room sign j).domain) (belowO : h ≤ (O.room sign j).good u)
    (hzT : atHeight sign u h ∈ (T.room sign j).domain)
    (same : (O.determination sign j).logarithm j (atHeight sign u h) =
      (T.determination sign j).logarithm j (atHeight sign u h))
    (angle : T.epsilon j / P'.rate j u < O.epsilon j / P.rate j u)
    (cosO : O.epsilon j / P.rate j u ≤ 1) (errO : O.error.value u < 1) (errT : T.error.value u < 1) :
    h < (T.room sign j).good u := by
  have hO := phase_le_arccos_of_le_good O sign j hzO belowO errO
  have pastT : (T.room sign j).start < u := by simpa only [atHeight_re] using hzT.1
  have posT : 0 < T.epsilon j / P'.rate j u := div_pos (T.epsilon_positive j) (T.rates_positive sign j u pastT)
  have arc : Real.arccos (O.epsilon j / P.rate j u) < Real.arccos (T.epsilon j / P'.rate j u) :=
    Real.arccos_lt_arccos (by linarith) angle cosO
  have same' : th (T.determination sign j) sign j u h = th (O.determination sign j) sign j u h := by
    unfold th lg
    rw [same]
  apply lt_good_of_phase_lt T sign j hzT errT
  rw [same']
  linarith

#print axioms phase_le_arccos_of_le_good
#print axioms lt_good_of_phase_lt
#print axioms lt_good_at_point

end Hilbert16.CleanRoom
