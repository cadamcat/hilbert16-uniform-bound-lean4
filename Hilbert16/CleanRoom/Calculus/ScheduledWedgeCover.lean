import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeGeometry
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InnerLevels
import Hilbert16.Separation.RawLogarithms
/-! # The band at a point of the closed wedge

Use the first good contour which reaches the point. If it is
not the first band then the preceding contour lies strictly
below the point, and the band starts below that contour.
Source: `03-separation.tex:115–147,270–294,435–481`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {G : AngularGeometry P} {s : Bool} {j p : Fin m} {z : ℂ}

theorem wedgeCover (past : G.commonStart < z.re) (up : 0 ≤ signedHeight s z)
    (below : signedHeight s z ≤ (G.room s p).good z.re) :
    ∃ j : Fin m, j ≤ p ∧ z ∈ (G.room s j).belowSide ∧ signedHeight s z ≤ (G.room s j).good z.re := by
  classical
  let I := Finset.univ.filter fun q : Fin m => signedHeight s z ≤ (G.room s q).good z.re
  have hp : p ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, below⟩
  let j := I.min' ⟨p, hp⟩
  have high := (Finset.mem_filter.mp (I.min'_mem ⟨p, hp⟩)).2
  refine ⟨j, I.min'_le _ hp, ?_, high⟩
  rcases Nat.eq_zero_or_pos j.val with first | earlier
  · exact firstBelowGood first past up high
  let l : Fin m := ⟨j.val - 1, by omega⟩
  have prev : (G.room s l).good z.re < signedHeight s z := by
    by_contra! h
    have le : j ≤ l := I.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have lt : l < j := Fin.lt_def.mpr (by unfold l; simp only; omega)
    exact (not_lt_of_ge le) lt
  have started : (G.room s j).start < z.re := by rwa [G.common_start]
  have low : (G.room s j).lower z.re < signedHeight s z := by
    rw [G.entering_boundary s j earlier z.re past]
    exact (sub_lt_self _ ((G.room s l).collar_positive _ (by rwa [G.common_start]))).trans prev
  obtain ⟨_, mid, top⟩ := (G.room s j).ordered z.re started
  have collar := (G.room s j).collar_positive z.re started
  have width := (G.room s j).side_positive z.re started
  change signedHeight s z ≤ (G.room s j).good z.re at high
  exact ⟨⟨started, low, by linarith⟩, by linarith⟩

theorem wedgeBandInside (past : G.commonStart < z.re) (height : 0 ≤ signedHeight s z)
    (hj : j ≤ p) (low : signedHeight s z < (G.room s j).good z.re) :
    z ∈ innerGoodDomain G p := by
  refine ⟨past, fun t => ?_⟩
  by_cases same : t = s
  · subst t
    rcases eq_or_lt_of_le hj with rfl | earlier
    · exact low
    have start : (G.room s j).start < z.re := by rwa [G.common_start]
    have finish : (G.room s p).start < z.re := by rwa [G.common_start]
    have before := collar_edges_separated G s past earlier
    linarith [(G.room s j).collar_positive _ start, (G.room s p).collar_positive _ finish]
  have eq : signedHeight t z = -signedHeight s z := by
    cases t <;> cases s <;> simp_all only [signedHeight, lateralSign, Bool.false_eq_true, ↓reduceIte,
      one_mul, neg_one_mul, neg_neg, not_true_eq_false]
  linarith [((G.room t p).collar_small z.re (by rwa [G.common_start])).1]

#print axioms wedgeCover
#print axioms wedgeBandInside

end Hilbert16.CleanRoom.Route
