import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.Center
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.FlagCalculus.Differentiation
/-! # Agreement of contracted roots on overlapping comparison tubes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

/-- Two tested roots give the same independent germ at a joint point
when the old equations agree on the tube overlap and the first root is
in the second uniqueness room. The working Taylor orders may differ.
Source: `04-calculus.tex:907–939`. -/
theorem contractedRoots_sameGerm {p q N N' : ℕ}
    {E E' : ComplexTubeEquation p q} {T : ComplexTubeTrial E N} {T' : ComplexTubeTrial E' N'}
    (v : ComplexTubeRoot T) (v' : ComplexTubeRoot T')
    (equations : EqOn E.equation E'.equation (E.tube ∩ E'.tube))
    {y : ComplexSpace p} (source : y ∈ E.sourceDomain) (target : y ∈ E'.sourceDomain)
    (room : (y, v.value y) ∈ E'.tube) :
    v.value =ᶠ[𝓝 y] v'.value := by
  have smooth := (v.smooth.continuousOn y source).continuousAt (E.source_open.mem_nhds source)
  have graphContinuous : ContinuousAt (fun z => (z, v.value z)) y := continuousAt_id.prodMk smooth
  filter_upwards [E.source_open.mem_nhds source, E'.source_open.mem_nhds target,
    graphContinuous.eventually (E'.tube_open.mem_nhds room)] with z hz hz' inside
  refine v'.unique z hz' _ inside ?_
  exact (equations ⟨v.room z hz, inside⟩).symm.trans (v.equation z hz)

/-- A narrow Taylor ball inside a broad comparison ball keeps the
contracted root in the broad ball.
Source: `04-calculus.tex:825–846,907–939`. -/
theorem contractedRoot_in_broad {p q N : ℕ} {E : ComplexTubeEquation p q}
    {T : ComplexTubeTrial E N} (root : ComplexTubeRoot T)
    {y : ComplexSpace p} (source : y ∈ E.sourceDomain) (center : ComplexSpace q) (radius : ℝ)
    (fit : ‖T.center y - center‖ + T.constant * |T.height y| ^ N ≤ radius) :
    ‖root.value y - center‖ ≤ radius := by
  calc
    _ ≤ ‖root.value y - T.center y‖ + ‖T.center y - center‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ T.constant * |T.height y| ^ N + ‖T.center y - center‖ :=
      add_le_add (root.inside y source) le_rfl
    _ ≤ _ := by simpa only [add_comm] using fit

#print axioms contractedRoots_sameGerm
#print axioms contractedRoot_in_broad

end Hilbert16.CleanRoom
