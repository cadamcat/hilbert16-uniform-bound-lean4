import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.ScheduledFringePhase
import Hilbert16.CleanRoom.Calculus.ScheduledFringeRoom
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.OuterPhase
/-! # The next real scale on the extension beyond a collar

Pay the scale at the original good contour by the later-scale
estimate. Variation of the cosine then costs an exponentially
small multiple of the join cost in the gap of reference logarithms.
Source: `02-flags.tex:581–630`, `03-separation.tex:556–573,1053–1115`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route.FringePhase

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {G : AngularGeometry P} {s : Bool} {j q : Fin m} {u v M : ℝ}

set_option maxHeartbeats 1300000 in
theorem nextScale (h : FringePhase G s j q u M) (low : (G.room s j).good u ≤ v)
    (width : v ≤ (G.room s j).good u + 256 / P.rate j u ^ 2) :
    ((G.determination s q).scale q (atHeight s u v)).re ≤
      (Real.exp 2 * G.error.value u + 513 * Real.exp (1 - (P.referenceLog j u - P.referenceLog q u))) *
        P.joinCost j u := by
  let z := atHeight s u v
  let a := (G.room s j).good u
  let w := atHeight s u a
  let x := ((G.determination s j).logarithm q w).re
  let y := ((G.determination s q).logarithm q z).re
  let r := P.rate j u
  have before : w ∈ (G.room s j).collar := by
    refine ⟨good_height_mem_band _ (h.started j), ?_⟩
    simp only [w, atHeight_re, signedHeight_atHeight, a, sub_self, abs_zero]
    exact (G.room s j).collar_positive _ (h.started j)
  have old := (le_abs_self _).trans (G.later_join_cost s j q w h.first before)
  have here := (h.room low width).1
  have xx := G.angular_real s j q w h.first.le before.1
  have yy := G.angular_real s q q z le_rfl here
  have t : w.re = u := atHeight_re _ _ _
  rw [t] at xx old
  rw [show z.re = u from atHeight_re _ _ _] at yy
  have largest : y ≤ 1 + P.referenceLog q u := by
    unfold y
    linarith [(abs_le.mp yy).2, h.accurate]
  have spread : y ≤ 2 + x := by
    unfold x
    linarith [(abs_le.mp xx).1, h.accurate]
  have positive : 0 ≤ phaseCos G s j q u a := by
    have big := scale_re_pos_on_band G h.first.le before.1
    rw [BandDetermination.scale, Complex.exp_re] at big
    exact (pos_of_mul_pos_right big (Real.exp_pos _).le).le
  have diff := (abs_le.mp (h.variation le_rfl low (h.belowGood width).le width)).2
  have prior : Real.exp y * phaseCos G s j q u a ≤
      Real.exp 2 * (G.error.value u * P.joinCost j u) := by
    refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr spread) positive).trans ?_
    rw [Real.exp_add, mul_assoc]
    rw [BandDetermination.scale, Complex.exp_re] at old
    exact mul_le_mul_of_nonneg_left old (Real.exp_pos _).le
  have extra : Real.exp y * (513 / r) ≤
      513 * Real.exp (1 - (P.referenceLog j u - P.referenceLog q u)) * P.joinCost j u := by
    have r0 : 0 < r := h.positive _
    refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr largest) (by positivity : 0 ≤ 513 / r)).trans_eq ?_
    unfold FreePath.joinCost FreePath.scale r
    rw [← mul_div_assoc, ← mul_div_assoc, mul_assoc (513 : ℝ), ← Real.exp_add]
    rw [show 1 - (P.referenceLog j u - P.referenceLog q u) + P.referenceLog j u =
      1 + P.referenceLog q u by ring]
    ring
  rw [BandDetermination.scale, Complex.exp_re, add_mul, mul_assoc (Real.exp 2)]
  change Real.exp y * phaseCos G s q q u v ≤ _
  refine (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mp diff) (Real.exp_pos y).le).trans ?_
  rw [mul_add]
  exact add_le_add prior extra

#print axioms nextScale

end Hilbert16.CleanRoom.Route.FringePhase
