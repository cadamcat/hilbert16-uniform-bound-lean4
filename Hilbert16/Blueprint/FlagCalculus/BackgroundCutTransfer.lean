import Hilbert16.Blueprint.FlagCalculus.BackgroundCutGoal
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCharts.BackgroundSaturation
/-! # The dependent/free cut after bounded background reevaluation -/

noncomputable section

namespace Hilbert16.Blueprint

theorem bounded_background_cut_transfer_proof : BoundedBackgroundCutStatement := by
  intro m k F A hA V B M hM hbackground hscale i j hi hj hheight
  have hfree : ∀ q l, l ∈ Set.range F.freeNode → B.scale q l = A.scale q l := by
    intro q l hl
    obtain ⟨a, rfl⟩ := hl
    calc
      B.scale q (F.freeNode a) = V.scale q (B.background q) (F.freeNode a) :=
        congrFun (hscale q) (F.freeNode a)
      _ = A.scale q (F.freeNode a) := V.free_fixed q (B.background q) a
  exact Hilbert16.EliminationCharts.sameFree_saturation_cut
    A B hA hfree i j hi hj hheight

#print axioms bounded_background_cut_transfer_proof

end Hilbert16.Blueprint
