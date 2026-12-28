import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Separation.InnerLevels
/-!
The closed good-contour domain lies in a strip of fixed width.
Source: 02-flags.tex:581–634.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k}

/- Proof sketch. For each sign the good point `atHeight sign u (good_q u)` lies
in `room sign q` (`ordered`, `collar_small`), so `angular_width` gives
`good_q u ≤ constant / rate_q u`; `real_rate_bounds` with `1 < referenceLog`
(`reference_positive`) gives `1 / constant < rate_q u`. Hence both
`z.im < good_q^true` and `-z.im < good_q^false` are at most `constant ^ 2`. -/
/-- The closed good-contour domain lies in a strip of fixed width. -/
theorem innerGood_im_bound {P : FreePath F} (geom : AngularGeometry P) (q : Fin m)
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

end Hilbert16.Separation
