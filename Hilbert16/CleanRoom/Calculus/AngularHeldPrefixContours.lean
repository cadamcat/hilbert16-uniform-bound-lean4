import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Tools.JointLawSameContours
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonGoodsPhases
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonGoodsRooms
/-! # The common contours of a retained initial segment

The good contour of a held band is determined in its room by its phase
and its own angle. Comparing two such contours uses the held predecessors.
Source: 02-flags.tex:581–634; 03-separation.tex:106–112,132–147.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint
open Hilbert16.PackageProofs.FirstLeafProbeFamilies.CollarComparison.Goods
open private inside side_lt_good from Hilbert16.CleanRoom.Tools.JointLawSameContours

variable {m k : ℕ} {F : FlagSignature m k} {P P' : FreePath F}
  {old : AngularGeometry P} {new : AngularGeometry P'} {sign : Bool} {u : ℝ}

private theorem SamePhasesAt.good_not_lt_of_previous (h : SamePhasesAt old new sign u) {j : Fin m}
    (kept : new.epsilon j = old.epsilon j)
    (previous : ∀ i : Fin m, i.val + 1 = j.val → (old.room sign i).good u = (new.room sign i).good u) :
    ¬ (new.room sign j).good u < (old.room sign j).good u := by
  intro closer
  have oldStart := (old.common_start sign j).trans_lt h.old_start
  have newStart := (new.common_start sign j).trans_lt h.new_start
  have atOld := ec_good_height_mem_band (old.room sign j) oldStart
  have atNew := ec_good_height_mem_band (new.room sign j) newStart
  have edge := ((ec_atHeight_mem_band_iff _ _ _).mp atOld).2.2
  have common : atHeight sign u ((new.room sign j).good u) ∈ (old.room sign j).domain := by
    refine inside h.old_start ((new.room sign j).collar_small u newStart).1 ?_ (closer.trans edge)
    intro i next
    rw [previous i next]
    have goodBelowSide := ec_good_lt_side (new.room sign i) ((new.common_start sign i).trans_lt h.new_start)
    exact (goodBelowSide.trans (side_lt_good new h.new_start next)).le
  have climbs := ec_phase_strictMonoOn old (sign := sign) (j := j) (l := j) oldStart le_rfl h.old_error
    ((ec_atHeight_mem_band_iff _ _ _).mp common).2 ((ec_atHeight_mem_band_iff _ _ _).mp atOld).2 closer
  rw [← h.phase j _ common atNew, ec_good_phase_eq_arccos new newStart,
    ec_good_phase_eq_arccos old oldStart, h.rate j, kept] at climbs
  exact lt_irrefl _ climbs

/-- The good contours through a held band agree when the angles of its
predecessors and its own angle agree. Later unheld angles are free. -/
theorem SamePhasesAt.good_eq_of_kept_prefix (h : SamePhasesAt old new sign u) (j : Fin m)
    (kept : ∀ i ≤ j, new.epsilon i = old.epsilon i) :
    (new.room sign j).good u = (old.room sign j).good u := by
  obtain ⟨index, valid⟩ := j
  induction index using Nat.strong_induction_on with
  | _ index ih =>
    let j : Fin m := ⟨index, valid⟩
    have previous (i : Fin m) (next : i.val + 1 = j.val) : (old.room sign i).good u = (new.room sign i).good u := by
      have before : i.val < index := by
        change i.val + 1 = index at next
        omega
      have order : i ≤ j := Fin.le_def.mpr before.le
      exact (ih i.val before i.isLt (fun q hq => kept q (hq.trans order))).symm
    exact le_antisymm
      (le_of_not_gt (h.symm.good_not_lt_of_previous (kept j le_rfl).symm (fun i next => (previous i next).symm)))
      (le_of_not_gt (h.good_not_lt_of_previous (kept j le_rfl) previous))

#print axioms SamePhasesAt.good_eq_of_kept_prefix

end Hilbert16.CleanRoom.JointGrowth
