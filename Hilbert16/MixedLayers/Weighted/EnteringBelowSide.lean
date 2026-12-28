import Hilbert16.Blueprint.FlagGeometry
/-!
# The entering collar lies in the band proper

Band `j` extends from the preceding good contour, with its collar, to its own side. So a point of the
level-`(j-1)` good collar that lies in the room of band `j` lies at or below the side of band `j`.

Source: `03-separation.tex:115–117`; `02-flags.tex:581–634`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint

/-- A point of the entering level-`(j-1)` good collar in the room of band `j` lies below the side of
band `j`: the collar is below the side of band `j-1`, which is below the good contour of band `j`
(`contours_nested`). Source: `03-separation.tex:115–117`; `02-flags.tex:581–634`. -/
theorem enteringCollar_mem_belowSide {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (sign : Bool) (j : Fin m) (hj : 0 < j.val) {z : ℂ}
    (hzprev : z ∈ (G.room sign ⟨j.val - 1, by omega⟩).collar)
    (hz : z ∈ (G.room sign j).domain) :
    z ∈ (G.room sign j).belowSide := by
  refine ⟨hz, ?_⟩
  have hu : (G.room sign j).start < z.re := hz.1
  have hu_prev : (G.room sign ⟨j.val - 1, by omega⟩).start < z.re := hzprev.1.1
  have hord_prev := (G.room sign ⟨j.val - 1, by omega⟩).ordered z.re hu_prev
  have hord_curr := (G.room sign j).ordered z.re hu
  have hcol_bound : signedHeight sign z <
      (G.room sign ⟨j.val - 1, by omega⟩).good z.re +
        (G.room sign ⟨j.val - 1, by omega⟩).collarWidth z.re := by
    have := (abs_lt.mp hzprev.2).2
    linarith
  have hj_step : (j.val - 1) + 1 < m := by omega
  have hnest := G.contours_nested sign ⟨j.val - 1, by omega⟩ hj_step z.re (by
    rw [← G.common_start sign j]
    exact hu)
  have hj_eq : (⟨(j.val - 1) + 1, hj_step⟩ : Fin m) = j := by
    ext
    dsimp
    omega
  rw [hj_eq] at hnest
  have hcol_pos := (G.room sign j).collar_positive z.re hu
  have hside_pos := (G.room sign j).side_positive z.re hu
  have hside_prev_pos := (G.room sign ⟨j.val - 1, by omega⟩).side_positive z.re hu_prev
  linarith [hord_prev.2.1, hord_curr.2.1]

end Hilbert16.MixedLayers
