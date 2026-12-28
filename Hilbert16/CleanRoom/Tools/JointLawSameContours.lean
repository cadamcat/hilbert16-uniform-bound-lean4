import Hilbert16.Blueprint.FlagCalculus.ProbeFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonGoodsPhases
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonGoodsRooms
/-! # The good contours of two angular geometries on one path

Two finite requests can be served on one free path by two angular geometries. At the common heights their
determinations agree. The good contour of a band is the point at which the band phase reaches the angle of its join, and
the phase is strictly increasing. So the contours are ordered as the angles are, and a join which keeps its angle keeps
its contour. The entering boundary of a band lies below the old side, so the old contour lies in the new room.
Source: `02-flags.tex:581–634,672–697`; `03-separation.tex:91–112,191–205,1080–1115`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint
open Hilbert16.PackageProofs.FirstLeafProbeFamilies.CollarComparison.Goods

variable {m k : ℕ} {F : FlagSignature m k} {P P' : FreePath F}

/-- Two geometries at one column: the same rates, and the same band phases at the common heights of their rooms.
Source: `02-flags.tex:581–597,672–697`; `03-separation.tex:106–112`. -/
structure SamePhasesAt (old : AngularGeometry P) (new : AngularGeometry P') (sign : Bool) (u : ℝ) : Prop where
  old_start : old.commonStart < u
  new_start : new.commonStart < u
  old_error : old.error.value u < 1
  new_error : new.error.value u < 1
  rate : ∀ j, P'.rate j u = P.rate j u
  phase : ∀ j v, atHeight sign u v ∈ (old.room sign j).domain → atHeight sign u v ∈ (new.room sign j).domain →
    ecPhase new sign j j u v = ecPhase old sign j j u v

namespace SamePhasesAt

variable {old : AngularGeometry P} {new : AngularGeometry P'} {sign : Bool} {u : ℝ}

theorem symm (h : SamePhasesAt old new sign u) : SamePhasesAt new old sign u :=
  ⟨h.new_start, h.old_start, h.new_error, h.old_error, fun j => (h.rate j).symm,
    fun j v there here => (h.phase j v here there).symm⟩

/-- A height above the preceding good contour and below the upper edge lies in the room of the band. -/
private theorem inside {Q : FreePath F} {G : AngularGeometry Q} (start : G.commonStart < u) {j : Fin m} {v : ℝ}
    (positive : 0 < v) (previous : ∀ i : Fin m, i.val + 1 = j.val → (G.room sign i).good u ≤ v)
    (below : v < (G.room sign j).upper u) : atHeight sign u v ∈ (G.room sign j).domain := by
  have began (i : Fin m) : (G.room sign i).start < u := (G.common_start sign i).trans_lt start
  refine (ec_atHeight_mem_band_iff _ _ _).mpr ⟨began j, ?_, below⟩
  by_cases first : j.val = 0
  · have ray := G.root_ray j first sign u (began j)
    have low := ray.2.1
    have zero : signedHeight sign (u : ℂ) = 0 := by cases sign <;> simp [signedHeight, lateralSign]
    rw [zero, Complex.ofReal_re] at low
    exact low.trans positive
  · have pos : 0 < j.val := Nat.pos_of_ne_zero first
    rw [G.entering_boundary sign j pos u start]
    have width := (G.room sign ⟨j.val - 1, by omega⟩).collar_positive u (began _)
    have bound := previous ⟨j.val - 1, by omega⟩ (by simp only; omega)
    linarith

/-- The good contour of a preceding band lies below that of the band. -/
private theorem side_lt_good {Q : FreePath F} (G : AngularGeometry Q) (start : G.commonStart < u) {i j : Fin m}
    (next : i.val + 1 = j.val) : (G.room sign i).side u < (G.room sign j).good u := by
  have began (i : Fin m) : (G.room sign i).start < u := (G.common_start sign i).trans_lt start
  have nested := G.contours_nested sign i (by omega) u start
  have same : (⟨i.val + 1, by omega⟩ : Fin m) = j := Fin.ext next
  rw [same] at nested
  have width := (G.room sign i).side_positive u (began i)
  have collar := (G.room sign j).collar_positive u (began j)
  linarith

/-- Smaller join angles have farther good contours.
Source: `02-flags.tex:581–597`; `03-separation.tex:106–112,191–205`. -/
theorem good_le (h : SamePhasesAt old new sign u) (angles : ∀ j, new.epsilon j ≤ old.epsilon j) (j : Fin m) :
    (old.room sign j).good u ≤ (new.room sign j).good u := by
  obtain ⟨i, hi⟩ := j
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    set j : Fin m := ⟨i, hi⟩
    by_contra! farther
    have oldBegan : (old.room sign j).start < u := (old.common_start sign j).trans_lt h.old_start
    have newBegan : (new.room sign j).start < u := (new.common_start sign j).trans_lt h.new_start
    have atNew := ec_good_height_mem_band (new.room sign j) newBegan
    have atOld := ec_good_height_mem_band (old.room sign j) oldBegan
    have edge := ((ec_atHeight_mem_band_iff _ _ _).mp atOld).2.2
    have here : atHeight sign u ((new.room sign j).good u) ∈ (old.room sign j).domain := by
      refine inside h.old_start ((new.room sign j).collar_small u newBegan).1 (fun i' next => ?_) (farther.trans edge)
      have before : i'.val < i := by
        have : i'.val + 1 = i := next
        omega
      have lower := ih i'.val before i'.isLt
      have good := ec_good_lt_side (new.room sign i') ((new.common_start sign i').trans_lt h.new_start)
      exact (lower.trans good.le).trans (side_lt_good new h.new_start next).le
    have climbs := ec_phase_strictMonoOn old (sign := sign) (j := j) (l := j) oldBegan le_rfl h.old_error
      ((ec_atHeight_mem_band_iff _ _ _).mp here).2 ((ec_atHeight_mem_band_iff _ _ _).mp atOld).2 farther
    rw [← h.phase j _ here atNew, ec_good_phase_eq_arccos new newBegan, ec_good_phase_eq_arccos old oldBegan, h.rate j] at climbs
    have rate := old.rates_positive sign j u oldBegan
    exact absurd (Real.arccos_le_arccos (div_le_div_of_nonneg_right (angles j) rate.le)) (not_le.mpr climbs)

/-- A join which keeps its angle keeps its good contour, when the earlier new contours lie below the old sides.
Source: `02-flags.tex:581–634`; `03-separation.tex:106–112,191–205,1107–1115`. -/
theorem good_eq (h : SamePhasesAt old new sign u) (angles : ∀ j, new.epsilon j ≤ old.epsilon j) {j : Fin m}
    (kept : new.epsilon j = old.epsilon j)
    (under : ∀ i : Fin m, i.val + 1 = j.val → (new.room sign i).good u ≤ (old.room sign i).side u) :
    (new.room sign j).good u = (old.room sign j).good u := by
  refine (h.good_le angles j).antisymm' ?_
  by_contra! farther
  have oldBegan : (old.room sign j).start < u := (old.common_start sign j).trans_lt h.old_start
  have newBegan : (new.room sign j).start < u := (new.common_start sign j).trans_lt h.new_start
  have atNew := ec_good_height_mem_band (new.room sign j) newBegan
  have atOld := ec_good_height_mem_band (old.room sign j) oldBegan
  have edge := ((ec_atHeight_mem_band_iff _ _ _).mp atNew).2.2
  have here : atHeight sign u ((old.room sign j).good u) ∈ (new.room sign j).domain :=
    inside h.new_start ((old.room sign j).collar_small u oldBegan).1
      (fun i next => (under i next).trans (side_lt_good old h.old_start next).le) (farther.trans edge)
  have climbs := ec_phase_strictMonoOn new (sign := sign) (j := j) (l := j) newBegan le_rfl h.new_error
    ((ec_atHeight_mem_band_iff _ _ _).mp here).2 ((ec_atHeight_mem_band_iff _ _ _).mp atNew).2 farther
  rw [h.phase j _ atOld here, ec_good_phase_eq_arccos new newBegan, ec_good_phase_eq_arccos old oldBegan, h.rate j, kept] at climbs
  exact lt_irrefl _ climbs

end SamePhasesAt

#print axioms SamePhasesAt.good_le
#print axioms SamePhasesAt.good_eq

end Hilbert16.CleanRoom.JointGrowth
