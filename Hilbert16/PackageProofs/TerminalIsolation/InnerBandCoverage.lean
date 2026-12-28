import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.Root
import Hilbert16.Blueprint.FlagGeometry
/-!
# Coverage of the closed terminal good-contour region

The first band whose collar top exceeds the height contains the point in
the actual coupled domain. The same region has a fixed finite strip width.
Source: 02-flags.tex:581–634; 03-separation.tex:435–475.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

theorem terminalGood_band_piece {P : FreePath F} (geom : AngularGeometry P) (p : Fin m)
    {z : ℂ} (hstart : geom.commonStart < z.re)
    (hz : ∀ sign, signedHeight sign z ≤ (geom.room sign p).good z.re) :
    ∃ sign j, 0 ≤ signedHeight sign z ∧ j ≤ p ∧ z ∈ (geom.room sign j).domain ∧
      signedHeight sign z < (geom.room sign j).good z.re + (geom.room sign j).collarWidth z.re ∧
      z ∈ coupledDomain geom sign p := by
  obtain ⟨sign, hheight⟩ : ∃ sign, 0 ≤ signedHeight sign z := by
    by_cases him : 0 ≤ z.im
    · exact ⟨true, by simpa [signedHeight, lateralSign] using him⟩
    · exact ⟨false, by
        simpa [signedHeight, lateralSign] using (lt_of_not_ge him).le⟩
  classical
  let bands := Finset.univ.filter (fun j : Fin m =>
    j ≤ p ∧ signedHeight sign z <
      (geom.room sign j).good z.re + (geom.room sign j).collarWidth z.re)
  have hroomStart (j : Fin m) : (geom.room sign j).start < z.re := by
    rwa [geom.common_start]
  have hbands : bands.Nonempty := by
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, ?_⟩⟩
    have hcollar := (geom.room sign p).collar_positive z.re (hroomStart p)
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
      have hprevious_le : previous ≤ p := le_of_lt (hprevious.trans_le hjq)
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
  have hcoupled : z ∈ coupledDomain geom sign p := by
    refine ⟨j, hjq, hroom, ?_⟩
    by_cases hlt : j < p
    · rw [if_pos hlt]
      exact htop
    · rw [if_neg hlt]
      have heq : j = p := le_antisymm hjq (not_lt.mp hlt)
      rw [← heq]
      linarith [htop, horder.2.1, hside]
  exact ⟨sign, j, hheight, hjq, hroom, htop, hcoupled⟩

theorem terminalGood_im_bound {P : FreePath F} (geom : AngularGeometry P) (q : Fin m)
    {z : ℂ} (hstart : geom.commonStart < z.re)
    (hz : ∀ sign, signedHeight sign z ≤ (geom.room sign q).good z.re) :
    |z.im| ≤ geom.constant ^ 2 := by
  have hgoodBound (sign : Bool) : (geom.room sign q).good z.re ≤ geom.constant ^ 2 := by
    let room := geom.room sign q
    have hroomStart : room.start < z.re := by
      rw [geom.common_start sign q]
      exact hstart
    have hord := room.ordered z.re hroomStart
    have hcollar := room.collar_positive z.re hroomStart
    have hside := room.side_positive z.re hroomStart
    have hgoodPos := (room.collar_small z.re hroomStart).1
    have hgoodLower : room.lower z.re < room.good z.re := by
      linarith
    have hgoodUpper : room.good z.re < room.upper z.re := by
      linarith
    have hgoodPoint : atHeight sign z.re (room.good z.re) ∈ room.domain := by
      change room.start < (atHeight sign z.re (room.good z.re)).re ∧
        room.lower (atHeight sign z.re (room.good z.re)).re <
          signedHeight sign (atHeight sign z.re (room.good z.re)) ∧
        signedHeight sign (atHeight sign z.re (room.good z.re)) <
          room.upper (atHeight sign z.re (room.good z.re)).re
      have hheight : signedHeight sign (atHeight sign z.re (room.good z.re)) =
          room.good z.re := by
        cases sign <;> simp [atHeight, signedHeight, lateralSign]
      rw [hheight]
      refine ⟨?_, ?_, ?_⟩
      · simpa [atHeight] using hroomStart
      · simpa [atHeight] using hgoodLower
      · simpa [atHeight] using hgoodUpper
    have hwidth := geom.angular_width sign q _ hgoodPoint
    have him : |(atHeight sign z.re (room.good z.re)).im| = room.good z.re := by
      cases sign <;> simp [atHeight, lateralSign, abs_of_pos hgoodPos]
    have hwidth' : |(atHeight sign z.re (room.good z.re)).im| ≤
        geom.constant / P.rate q z.re := by
      simpa [atHeight] using hwidth
    have hrateLower : 1 / geom.constant ≤ P.rate q z.re := by
      have href := geom.reference_positive sign q q z.re hroomStart
      exact (div_le_div_of_nonneg_right (by linarith)
        geom.constant_positive.le).trans
          (geom.real_rate_bounds sign q q z.re hroomStart).1
    have hwidthBound : geom.constant / P.rate q z.re ≤ geom.constant ^ 2 := by
      calc
        geom.constant / P.rate q z.re ≤ geom.constant / (1 / geom.constant) :=
          div_le_div_of_nonneg_left geom.constant_positive.le
            (div_pos one_pos geom.constant_positive) hrateLower
        _ = geom.constant ^ 2 := by field_simp
    calc
      room.good z.re = |room.good z.re| := (abs_of_pos hgoodPos).symm
      _ = |(atHeight sign z.re (room.good z.re)).im| := by
        rw [him]
        exact abs_of_pos hgoodPos
      _ ≤ geom.constant / P.rate q z.re := hwidth'
      _ ≤ geom.constant ^ 2 := hwidthBound
  have himUpper : z.im ≤ geom.constant ^ 2 := by
    have h := (hz true).trans (hgoodBound true)
    simpa [signedHeight, lateralSign] using h
  have himLower : -geom.constant ^ 2 ≤ z.im := by
    have h := (hz false).trans (hgoodBound false)
    have h' : -z.im ≤ geom.constant ^ 2 := by
      simpa [signedHeight, lateralSign] using h
    linarith
  exact abs_le.mpr ⟨himLower, himUpper⟩

end Hilbert16.PackageProofs.TerminalIsolation
