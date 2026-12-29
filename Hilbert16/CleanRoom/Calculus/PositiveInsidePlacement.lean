import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Tools.JointLawFinalSideBarrierSlope
/-! # Inside a good contour, read at one point

A point of a given geometry at or below its good contour has band phase at most the good phase there. A second
geometry with the same band logarithm at the point and a smaller angle over its rate has a larger good phase, and its
own phase is strictly monotone along its own vertical line; so the point lies strictly below its good contour. Only the
values at the point are compared.
Source: `03-separation.tex:1118–1147,1288–1299`; `04-calculus.tex:561–571`. -/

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

end Hilbert16.CleanRoom
