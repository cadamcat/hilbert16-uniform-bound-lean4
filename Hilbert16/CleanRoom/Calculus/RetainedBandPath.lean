import Mathlib.Topology.LocallyConstant.Basic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.CleanRoom.Calculus.OldTubeEquation
/-! # One old determination along discarded-coordinate segments -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Along a covered segment on which only discarded free inputs vary,
the old raw agrees at its endpoints. Adjacent local determinations
agree through the common mark. Source: `04-calculus.tex:95–109,915–939`. -/
theorem retainedBandPath_constant {Tag : Type} {n k : ℕ}
    {raw : LiftedFunction Tag (n + k)} {node : Fin k → ℕ} {depth : ℕ}
    (independent : raw.IndependentBefore (n := n) node depth) {mark : Tag}
    (path : Icc (0 : ℝ) 1 → ComplexSpace (n + k)) (cont : Continuous path)
    (covered : ∀ t, Nonempty (RepresentativeAt raw mark (path t)))
    (ordinary : ∀ s t (j : Fin n), path s (Fin.castAdd k j) = path t (Fin.castAdd k j))
    (free : ∀ s t (j : Fin k), depth ≤ node j → path s (Fin.natAdd n j) = path t (Fin.natAdd n j))
    {s t : Icc (0 : ℝ) 1} (r : RepresentativeAt raw mark (path s)) (u : RepresentativeAt raw mark (path t)) :
    r.value = u.value := by
  let f : Icc (0 : ℝ) 1 → ℂ := fun v => (covered v).some.value
  have same (v) (rep : RepresentativeAt raw mark (path v)) : f v = rep.value := by
    change (covered v).some.value = rep.value
    exact raw.overlap _ _ ((covered v).some.same_lift.trans rep.same_lift.symm)
      ⟨(covered v).some.contains, rep.contains⟩
  have constant : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq f).2 <| by
    intro v
    obtain ⟨rep⟩ := covered v
    filter_upwards [cont.continuousAt.eventually ((raw.domain_open rep.representative).mem_nhds rep.contains)]
      with w hw
    let other : RepresentativeAt raw mark (path w) := ⟨rep.representative, hw, rep.same_lift⟩
    exact (same w other).trans ((independent rep.representative (path w) (path v) hw rep.contains
      (ordinary w v) (free w v)).trans (same v rep).symm)
  letI : PreconnectedSpace (Icc (0 : ℝ) 1) := isPreconnected_iff_preconnectedSpace.mp
    ((isConnected_Icc (by norm_num : (0 : ℝ) ≤ 1)).isPreconnected)
  exact (same s r).symm.trans ((constant.apply_eq_of_preconnectedSpace s t).trans (same t u))

#print axioms retainedBandPath_constant

end Hilbert16.CleanRoom
