import Hilbert16.CleanRoom.Calculus.FiniteFamilyTargets
import Hilbert16.CleanRoom.Calculus.UnionLiftedEvaluation
import Hilbert16.CleanRoom.Tools.JointLawRetainedRoomEvaluation
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
/-! # Paid seam supports inside the common angular rooms -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

/-- The good contour's two collar margins sit strictly inside the band.
Source: 02-flags.tex:581–630; 03-separation.tex:175–205. -/
theorem BandRoom.mem_collar_of_past_of_margin {sign : Bool} (T : BandRoom sign) {z : ℂ}
    (past : T.start < z.re) (small : |signedHeight sign z - T.good z.re| < T.collarWidth z.re) :
    z ∈ T.collar := by
  obtain ⟨left, right⟩ := abs_lt.mp small
  obtain ⟨lower, middle, upper⟩ := T.ordered z.re past
  have width : 0 < T.sideWidth z.re := T.side_positive z.re past
  exact ⟨⟨past, by linarith, by linarith⟩, small⟩

end Hilbert16.CleanRoom.JointGrowth
