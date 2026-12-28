import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.FlagContours.Slice
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # Good-contour points on the owning fringe -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.FlagContours

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The point of the good contour at real part `u` of a member's band room, from its
prescribed backstep on: it lies on the owning fringe, hence in the usable band, at positive
height. Source: `02-flags.tex:581–597`; `04-calculus.tex:46–53`. -/
theorem goodPointAfter {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (sign : Bool) (j : Fin m) {u : ℝ} (after : (T.geometry.room sign j).start < u) :
    (atHeight sign u ((T.geometry.room sign j).good u)).re = u ∧
      atHeight sign u ((T.geometry.room sign j).good u) ∈ (T.geometry.room sign j).fringe ∧
      atHeight sign u ((T.geometry.room sign j).good u) ∈ usablePacketBand T sign j ∧
      0 < signedHeight sign (atHeight sign u ((T.geometry.room sign j).good u)) := by
  set B := T.geometry.room sign j
  have hre : (atHeight sign u (B.good u)).re = u := by simp
  have height : signedHeight sign (atHeight sign u (B.good u)) = B.good u := by
    simp [signedHeight_atHeight]
  have order := B.ordered u after
  have collar := B.collar_positive u after
  have side := B.side_positive u after
  have small := B.collar_small u after
  have room : atHeight sign u (B.good u) ∈ B.fringe := by
    change (B.start < (atHeight sign u (B.good u)).re ∧
        B.lower (atHeight sign u (B.good u)).re < signedHeight sign (atHeight sign u (B.good u)) ∧
        signedHeight sign (atHeight sign u (B.good u)) < B.upper (atHeight sign u (B.good u)).re) ∧
      B.good (atHeight sign u (B.good u)).re - B.collarWidth (atHeight sign u (B.good u)).re <
        signedHeight sign (atHeight sign u (B.good u)) ∧
      signedHeight sign (atHeight sign u (B.good u)) ≤ B.side (atHeight sign u (B.good u)).re
    rw [hre, height]
    exact ⟨⟨after, by linarith [order.1], by linarith [order.2.1, order.2.2]⟩,
      sub_lt_self _ collar, by linarith [order.2.1]⟩
  refine ⟨hre, room, B.fringe_subset_belowSide room, ?_⟩
  rw [height]
  exact small.1

/-- Strictly past the prepared cut the good contour belongs to its owning fringe.
Source: `02-flags.tex:581–597`; `04-calculus.tex:46–53`. -/
theorem goodPoint {R : PacketRequest m n k b} (T : PacketTest F n b R) (sign : Bool) (j : Fin m)
    {u : ℝ} (late : T.workingAnchor - R.backstep < u) :
    (atHeight sign u ((T.geometry.room sign j).good u)).re = u ∧
      atHeight sign u ((T.geometry.room sign j).good u) ∈ (T.geometry.room sign j).fringe ∧
      atHeight sign u ((T.geometry.room sign j).good u) ∈ usablePacketBand T sign j ∧
      0 < signedHeight sign (atHeight sign u ((T.geometry.room sign j).good u)) :=
  goodPointAfter T sign j ((T.geometry.common_start sign j).trans_lt (T.geometry_backstep.trans_lt late))

#print axioms goodPointAfter
#print axioms goodPoint

end Hilbert16.CleanRoom
