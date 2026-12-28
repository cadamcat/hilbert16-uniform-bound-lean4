import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Separation.InnerLevels
/-!
Geometry of the level-`q` good-contour domain: its closure and frontier past a
left column, and the band piece containing a point of its closure.
Source: 03-separation.tex:270–294, 462–468.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k}

/- Proof sketch. Take `sign := decide (0 ≤ z.im)`, so `0 ≤ signedHeight sign z`.
Let `j` be the largest index `≤ q` with `j = 0` or
`good_{j-1} - collar_{j-1} < signedHeight sign z` (finite search over `Fin m`).
Then `z ∈ room j`: the lower edge is `good_{j-1} - collar_{j-1}` for `0 < j`
(`entering_boundary`) and is negative for `j = 0` (`root_ray` at the real point
`z.re`); the upper edge exceeds `good_j + collar_j` (`ordered`). The top bound
`signedHeight sign z < good_j + collar_j` holds for `j = q` from `≤ good_q` and
`collar_positive`, and for `j < q` by maximality (`≤ good_j - collar_j`).
Since `j ≤ q < p`, the `j < p` clause of `coupledDomain` holds. -/
/-- A point of the closed good-contour domain lies in a band piece of level at
most `q`, on the nonnegative side of one lateral sign, inside the coupled
domain of any later level. -/
theorem innerGood_band_piece {P : FreePath F} (geom : AngularGeometry P) (q p : Fin m)
    (hq : q < p) {z : ℂ} (hstart : geom.commonStart < z.re)
    (hz : ∀ sign, signedHeight sign z ≤ (geom.room sign q).good z.re) :
    ∃ sign j, 0 ≤ signedHeight sign z ∧ j ≤ q ∧ z ∈ (geom.room sign j).domain ∧
      signedHeight sign z < (geom.room sign j).good z.re + (geom.room sign j).collarWidth z.re ∧
      z ∈ coupledDomain geom sign p := by
  obtain ⟨sign, hheight⟩ : ∃ sign, 0 ≤ signedHeight sign z := by
    by_cases him : 0 ≤ z.im
    · exact ⟨true, by simpa [signedHeight, lateralSign] using him⟩
    · exact ⟨false, by
        simpa [signedHeight, lateralSign] using (lt_of_not_ge him).le⟩
  classical
  let bands := Finset.univ.filter (fun j : Fin m =>
    j ≤ q ∧ signedHeight sign z <
      (geom.room sign j).good z.re + (geom.room sign j).collarWidth z.re)
  have hroomStart (j : Fin m) : (geom.room sign j).start < z.re := by
    rwa [geom.common_start]
  have hbands : bands.Nonempty := by
    refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, ?_⟩⟩
    have hcollar := (geom.room sign q).collar_positive z.re (hroomStart q)
    linarith [hz sign, hcollar]
  let j := bands.min' hbands
  have hjmem : j ∈ bands := Finset.min'_mem bands hbands
  obtain ⟨hjq, htop⟩ := (Finset.mem_filter.mp hjmem).2
  have hlower : (geom.room sign j).lower z.re < signedHeight sign z := by
    by_cases hjzero : j.val = 0
    · have hroot := geom.root_ray j hjzero sign z.re (hroomStart j)
      have hnegative : (geom.room sign j).lower z.re < 0 := by
        simpa only [signedHeight, Complex.ofReal_re, Complex.ofReal_im, mul_zero]
          using hroot.2.1
      exact hnegative.trans_le hheight
    · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hjzero
      let previous : Fin m := ⟨j.val - 1, by omega⟩
      have hprevious : previous < j := by
        change j.val - 1 < j.val
        omega
      have hprevious_le : previous ≤ q := le_of_lt (hprevious.trans_le hjq)
      have hnot : ¬ signedHeight sign z <
          (geom.room sign previous).good z.re +
            (geom.room sign previous).collarWidth z.re := by
        intro hpreviousTop
        have hprevious_mem : previous ∈ bands := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hprevious_le, hpreviousTop⟩
        have hmin := Finset.min'_le bands previous hprevious_mem
        exact (not_le_of_gt hprevious) hmin
      have hprevious_top :
          (geom.room sign previous).good z.re +
            (geom.room sign previous).collarWidth z.re ≤ signedHeight sign z :=
        le_of_not_gt hnot
      rw [geom.entering_boundary sign j hjpos z.re hstart]
      change (geom.room sign previous).good z.re -
        (geom.room sign previous).collarWidth z.re < signedHeight sign z
      have hcollar := (geom.room sign previous).collar_positive z.re
        (hroomStart previous)
      linarith
  have horder := (geom.room sign j).ordered z.re (hroomStart j)
  have hside := (geom.room sign j).side_positive z.re (hroomStart j)
  have hupper : signedHeight sign z < (geom.room sign j).upper z.re := by
    linarith [htop, horder.2.1, horder.2.2, hside]
  have hroom : z ∈ (geom.room sign j).domain :=
    ⟨hroomStart j, hlower, hupper⟩
  have hjp : j ≤ p := hjq.trans (le_of_lt hq)
  have hjltp : j < p := lt_of_le_of_lt hjq hq
  have hcoupled : z ∈ coupledDomain geom sign p := by
    refine ⟨j, hjp, hroom, ?_⟩
    simpa only [if_pos hjltp] using htop
  exact ⟨sign, j, hheight, hjq, hroom, htop, hcoupled⟩

end Hilbert16.Separation
