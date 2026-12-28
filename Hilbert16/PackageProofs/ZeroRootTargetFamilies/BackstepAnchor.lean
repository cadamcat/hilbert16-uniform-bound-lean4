import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# A working anchor exceeds its prescribed backstep

Source: 02-flags.tex:288–350; 03-separation.tex:91–112.
-/

noncomputable section

namespace Hilbert16.PackageProofs.ZeroRootTargetFamilies

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- First prove commonStart>=0: if it were negative, choose u halfway
between it and zero. reference_positive at the smallest node and
smallest_log give 1<exp(u), contradicting u<0. geometry_backstep, the
common start at the backstep before the working anchor, then gives
backstep<=workingAnchor.
Source: 02-flags.tex:288–350;03-separation.tex:91–112. -/
theorem backstep_le_workingAnchor
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (T : PacketTest F n b R) :
    R.backstep ≤ T.workingAnchor := by
  have hcs : 0 ≤ T.geometry.commonStart := by
    by_contra h
    have hneg : T.geometry.commonStart < 0 := not_le.mp h
    let u : ℝ := T.geometry.commonStart / 2
    have hu_start : T.geometry.commonStart < u := by
      change T.geometry.commonStart < T.geometry.commonStart / 2
      linarith
    have hu_neg : u < 0 := by
      change T.geometry.commonStart / 2 < 0
      linarith
    have hroom : (T.geometry.room true T.path.smallestNode).start < u := by
      rw [T.geometry.common_start]
      exact hu_start
    have href := T.geometry.reference_positive true T.path.smallestNode T.path.smallestNode u hroom
    have hpath_start : T.path.start < u := lt_of_le_of_lt T.geometry.path_start hu_start
    rw [T.path.smallest_log u hpath_start] at href
    have hu_pos : 0 < u := Real.one_lt_exp_iff.mp href
    linarith [hu_pos, hu_neg]
  have hback := T.geometry_backstep
  linarith


end Hilbert16.PackageProofs.ZeroRootTargetFamilies
