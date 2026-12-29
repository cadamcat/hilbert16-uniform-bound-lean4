import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Separation.GoodPhase
/-! # Placing a target in the predecessor's collar

The overlapping portions of successive rooms transfer the estimate to the
band that enters through the collar. The central part only needs control of
the displacement of the good contour; a matched good contour gives the
full collar when the trial has the canonical width.
Source: `02-flags.tex:581–619`; `03-separation.tex:115–118,155–172`;
`04-calculus.tex:101–127`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P Q : FreePath F}
  (G : AngularGeometry P) (H : AngularGeometry Q) {sign : Bool}

private theorem BandRoom.mem_collar_of_height {B : BandRoom sign} {z : ℂ}
    (past : B.start < z.re) (height : |signedHeight sign z - B.good z.re| < B.collarWidth z.re) :
    z ∈ B.collar := by
  have edges := B.ordered z.re past
  have side := B.side_positive z.re past
  have sides := abs_lt.mp height
  exact ⟨⟨past, by linarith [edges.1, sides.1], by linarith [edges.2.1, edges.2.2, sides.2]⟩, height⟩

/-- The central half of the canonical collar lies inside the trial's collar
and inside the next band if the good contour moves by at most one eighth
of the canonical width. The reference room keeps its original width. -/
theorem entering_trial_of_central_height {z : ℂ} (j : Fin m) (hj : 0 < j.val)
    (past : H.commonStart < z.re) (startG : G.commonStart < z.re)
    (middle : |signedHeight sign z - (G.room sign ⟨j.val - 1, by omega⟩).good z.re| ≤
      G.epsilon ⟨j.val - 1, by omega⟩ / (8 * (P.rate ⟨j.val - 1, by omega⟩ z.re) ^ 2))
    (wide : G.epsilon ⟨j.val - 1, by omega⟩ / (4 * (P.rate ⟨j.val - 1, by omega⟩ z.re) ^ 2) ≤
      (H.room sign ⟨j.val - 1, by omega⟩).collarWidth z.re)
    (near : |(G.room sign ⟨j.val - 1, by omega⟩).good z.re - (H.room sign ⟨j.val - 1, by omega⟩).good z.re| ≤
      G.epsilon ⟨j.val - 1, by omega⟩ / (32 * (P.rate ⟨j.val - 1, by omega⟩ z.re) ^ 2)) :
    z ∈ (H.room sign ⟨j.val - 1, by omega⟩).collar ∧ z ∈ (H.room sign j).domain := by
  let p : Fin m := ⟨j.val - 1, by omega⟩
  let D := 4 * (P.rate p z.re) ^ 2
  let width := G.epsilon p / D
  have widthPositive : 0 < width := div_pos (G.epsilon_positive p)
    (by have hp := G.rates_positive sign p z.re (by rwa [G.common_start]); dsimp [D]; positivity)
  have half : G.epsilon p / (8 * (P.rate p z.re) ^ 2) = width / 2 := by
    rw [show (8 : ℝ) * (P.rate p z.re) ^ 2 = D * 2 by unfold D; ring, ← div_div]
  have eighth : G.epsilon p / (32 * (P.rate p z.re) ^ 2) = width / 8 := by
    rw [show (32 : ℝ) * (P.rate p z.re) ^ 2 = D * 8 by unfold D; ring, ← div_div]
  change |signedHeight sign z - (G.room sign p).good z.re| ≤ _ at middle
  change |(G.room sign p).good z.re - (H.room sign p).good z.re| ≤ _ at near
  rw [half] at middle
  rw [eighth] at near
  have triangle := abs_sub_le (signedHeight sign z) ((G.room sign p).good z.re) ((H.room sign p).good z.re)
  have collar : z ∈ (H.room sign p).collar := BandRoom.mem_collar_of_height (by rwa [H.common_start]) (by
    change width ≤ _ at wide
    linarith only [triangle, middle, near, wide, widthPositive])
  exact ⟨collar, H.entering_overlap sign j hj collar⟩

/-- Exact agreement of the good contours places every point of the original
collar in the canonically wide trial collar. -/
theorem entering_trial_of_same_good {z : ℂ} (j : Fin m) (hj : 0 < j.val)
    (past : H.commonStart < z.re)
    (height : (G.room sign ⟨j.val - 1, by omega⟩).good z.re = (H.room sign ⟨j.val - 1, by omega⟩).good z.re)
    (wider : (G.room sign ⟨j.val - 1, by omega⟩).collarWidth z.re ≤
      (H.room sign ⟨j.val - 1, by omega⟩).collarWidth z.re)
    (point : z ∈ (G.room sign ⟨j.val - 1, by omega⟩).collar) :
    z ∈ (H.room sign ⟨j.val - 1, by omega⟩).collar ∧ z ∈ (H.room sign j).domain := by
  have collar := BandRoom.mem_collar_of_height (B := H.room sign ⟨j.val - 1, by omega⟩)
    (show (H.room sign _).start < z.re by rwa [H.common_start]) (by
      rw [← height]
      exact point.2.trans_le wider)
  exact ⟨collar, H.entering_overlap sign j hj collar⟩

end Hilbert16.CleanRoom
