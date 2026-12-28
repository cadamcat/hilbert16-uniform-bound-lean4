import Hilbert16.Blueprint.FlagCalculus.SourcesData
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

/- Proof sketch. `good_q < good_q + collar_q < side_q - sideWidth_q < side_q`
(`collar_positive`, `ordered`, `side_positive`), at `z.re > commonStart`. -/
/-- The closed good-contour domain lies in the proxy domain. -/
theorem innerGood_mem_proxyDomain {P : FreePath F} (geom : AngularGeometry P) (q : Fin m)
    {z : ℂ} (hstart : geom.commonStart < z.re)
    (hz : ∀ sign, signedHeight sign z ≤ (geom.room sign q).good z.re) :
    z ∈ innerProxyDomain geom q ∧ ∀ sign, signedHeight sign z <
      (geom.room sign q).good z.re + (geom.room sign q).collarWidth z.re := by
  have hroomStart (sign : Bool) : (geom.room sign q).start < z.re := by
    rw [geom.common_start sign q]
    exact hstart
  have hgoodCollar (sign : Bool) :
      (geom.room sign q).good z.re <
        (geom.room sign q).good z.re + (geom.room sign q).collarWidth z.re := by
    have hc := (geom.room sign q).collar_positive z.re (hroomStart sign)
    linarith
  have hgoodSide (sign : Bool) :
      (geom.room sign q).good z.re + (geom.room sign q).collarWidth z.re <
        (geom.room sign q).side z.re := by
    have horder := (geom.room sign q).ordered z.re (hroomStart sign)
    have hw := (geom.room sign q).side_positive z.re (hroomStart sign)
    linarith
  refine ⟨?_, ?_⟩
  · change geom.commonStart < z.re ∧
      ∀ sign, signedHeight sign z < (geom.room sign q).side z.re
    exact ⟨hstart, fun sign =>
      (lt_of_le_of_lt (hz sign) (hgoodCollar sign)).trans (hgoodSide sign)⟩
  · exact fun sign => lt_of_le_of_lt (hz sign) (hgoodCollar sign)

end Hilbert16.Separation
