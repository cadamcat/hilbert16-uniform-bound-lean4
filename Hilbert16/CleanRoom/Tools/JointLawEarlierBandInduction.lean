import Hilbert16.Blueprint.FlagCalculus.TargetFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagContours.Slice
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsRooms
/-! # The successive boundary comparisons of the retained bands -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FlagContours
open Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Goods

variable {m k : ℕ} {F : FlagSignature m k} {P Q : FreePath F}

/-- A comparison of the sides on one band places the new good contour
in the old band and makes the next entering comparison available. The
first band uses the common real ray. On the final band it suffices to
fit the new side interval strictly below the old upper edge.
Source: 02-flags.tex:581–630,672–690; 03-separation.tex:91–112,142–147,191–205. -/
theorem earlierBand_boundaries_from_sideComparisons
    (old : AngularGeometry P) (new : AngularGeometry Q) (sign : Bool) (u : ℝ)
    (earlier : old.commonStart < u) (later : new.commonStart < u)
    (enter : ∀ (j : Fin m) (positive : 0 < j.val),
      let prev : Fin m := ⟨j.val - 1, by omega⟩
      atHeight sign u ((new.room sign prev).good u) ∈ (old.room sign prev).domain →
      (old.room sign j).lower u ≤ (new.room sign j).lower u)
    (compare : ∀ j : Fin m, (new.room sign j).lower u < (old.room sign j).side u →
      (new.room sign j).side u + (new.room sign j).sideWidth u < (old.room sign j).upper u ∧
      (j.val + 1 < m → (new.room sign j).side u ≤ (old.room sign j).side u)) :
    ∀ j : Fin m,
      (0 < j.val → (old.room sign j).lower u ≤ (new.room sign j).lower u) ∧
      ((new.room sign j).lower u < (old.room sign j).side u) ∧
      atHeight sign u ((new.room sign j).good u) ∈ (old.room sign j).domain ∧
      (new.room sign j).side u + (new.room sign j).sideWidth u < (old.room sign j).upper u := by
  have inOld (j : Fin m) : (old.room sign j).start < u := (old.common_start sign j).trans_lt earlier
  have inNew (j : Fin m) : (new.room sign j).start < u := (new.common_start sign j).trans_lt later
  have loop (q : ℕ) : ∀ (j : Fin m), j.val = q →
      (0 < j.val → (old.room sign j).lower u ≤ (new.room sign j).lower u) ∧
      ((new.room sign j).lower u < (old.room sign j).side u) ∧
      atHeight sign u ((new.room sign j).good u) ∈ (old.room sign j).domain ∧
      (new.room sign j).side u + (new.room sign j).sideWidth u < (old.room sign j).upper u ∧
      (j.val + 1 < m → (new.room sign j).side u ≤ (old.room sign j).side u) := by
    induction q using Nat.strong_induction_on with
    | h q smaller =>
      intro j eq
      let B := old.room sign j
      let T := new.room sign j
      have oldG := B.ordered u (inOld j)
      have newG := T.ordered u (inNew j)
      have oldCollar := B.collar_positive u (inOld j)
      have oldWidth := B.side_positive u (inOld j)
      have newCollar := T.collar_positive u (inNew j)
      have newWidth := T.side_positive u (inNew j)
      have payments : (0 < j.val → B.lower u ≤ T.lower u) ∧ T.lower u < B.side u ∧ B.lower u < T.good u := by
        by_cases root : j.val = 0
        · have firstOld : B.lower u < 0 := by
            simpa only [B, signedHeight, Complex.ofReal_im, Complex.ofReal_re, mul_zero] using
              (old.root_ray j root sign u (inOld j)).2.1
          have firstNew : T.lower u < 0 := by
            simpa only [T, signedHeight, Complex.ofReal_im, Complex.ofReal_re, mul_zero] using
              (new.root_ray j root sign u (inNew j)).2.1
          exact ⟨fun h => (by omega : False).elim,
            by linarith [(B.collar_small u (inOld j)).1, oldG.2.1],
            firstOld.trans (T.collar_small u (inNew j)).1⟩
        · have positive : 0 < j.val := Nat.pos_of_ne_zero root
          let prev : Fin m := ⟨j.val - 1, by omega⟩
          have next : prev.val + 1 < m := by have := j.isLt; dsimp [prev]; omega
          have pred := smaller prev.val (by dsimp [prev]; omega) prev rfl
          have entered := enter j positive pred.2.2.1
          have same : (⟨prev.val + 1, next⟩ : Fin m) = j := by apply Fin.ext; dsimp [prev]; omega
          have nesting := old.contours_nested sign prev next u earlier
          rw [same] at nesting
          have lower := new.entering_boundary sign j positive u later
          have prevRoom := (new.room sign prev).ordered u (inNew prev)
          have prevCollar := (new.room sign prev).collar_positive u (inNew prev)
          have prevWidth := (new.room sign prev).side_positive u (inNew prev)
          have held := pred.2.2.2.2 next
          have oldPrevWidth := (old.room sign prev).side_positive u (inOld prev)
          change T.lower u = (new.room sign prev).good u - (new.room sign prev).collarWidth u at lower
          change _ < B.good u - B.collarWidth u at nesting
          refine ⟨fun _ => entered, ?_, ?_⟩
          · linarith only [lower, nesting, prevRoom.2.1, prevCollar, prevWidth, held, oldPrevWidth, oldG.2.1,
              oldCollar, oldWidth]
          · exact entered.trans_lt (by linarith only [newG.1, newCollar])
      obtain ⟨clear, side⟩ := compare j payments.2.1
      have coverage : atHeight sign u (T.good u) ∈ B.domain :=
        (ec_atHeight_mem_band_iff B u (T.good u)).mpr ⟨inOld j, payments.2.2,
          by linarith only [clear, newG.2.1, newCollar, newWidth]⟩
      exact ⟨payments.1, payments.2.1, coverage, clear, side⟩
  intro j
  obtain ⟨entering, lower, covered, clear, _⟩ := loop j.val j rfl
  exact ⟨entering, lower, covered, clear⟩

#print axioms earlierBand_boundaries_from_sideComparisons

end Hilbert16.CleanRoom.JointGrowth
