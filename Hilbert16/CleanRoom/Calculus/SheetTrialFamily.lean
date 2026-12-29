import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.CleanRoom.Calculus.SlowBranch
import Hilbert16.CleanRoom.Calculus.BranchReads
import Hilbert16.CleanRoom.Calculus.SegmentTrials
/-! # One family of trials through the states of all bands and the segments between them

Over a tuned family of tests of the new chart take all points of all usable bands above the real ray, and in each
fibre all pairs of states within a fixed multiple of the Taylor error of the branch. The segment between the two
states of a pair consists of such states too, so one family of trials of the wide chart runs through all points of all
these segments: through every state, as the segment from it to itself, and through every segment between two states,
for all members, signs and bands together. At their columns the trials run over the real branch.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,663–709,795–869,889–1004`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

open private scalarTaylor_gap from Hilbert16.CleanRoom.Calculus.BroadTaylorFit

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}

/-- The segment between two joined vectors with one first part is the joined vector of the segment. -/
theorem segmentAt_append {p r : ℕ} (o : ComplexSpace p) (v v' : ComplexSpace r) (t : ℝ) :
    segmentAt (Fin.append o v : ComplexSpace (p + r)) (Fin.append o v') t = Fin.append o (segmentAt v v' t) := by
  funext j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · simp only [segmentAt, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Fin.append_left, sub_self, smul_zero, add_zero]
  · simp only [segmentAt, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Fin.append_right]

end Hilbert16.CleanRoom
