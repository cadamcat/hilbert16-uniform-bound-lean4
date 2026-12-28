import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledScaleJump
import Hilbert16.Separation.FringeComparisons
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InnerBarrierAngle
import Hilbert16.Separation.RawLogarithms
/-! # Phase control above the entering collar

The next determination agrees with the current one at the good
contour to an error smaller than the reciprocal speed. Its phase
varies by at most another fixed multiple of the reciprocal speed
within the prescribed height interval.
Source: `02-flags.tex:581–630`, `03-separation.tex:556–573,959–1004`,
`04-calculus.tex:455–489`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {G : AngularGeometry P} {s : Bool} {j q l : Fin m} {u v M : ℝ}

def phaseCos (G : AngularGeometry P) (s : Bool) (j l : Fin m) (u v : ℝ) :=
  Real.cos (((G.determination s j).logarithm l (atHeight s u v)).im)

structure FringePhase (G : AngularGeometry P) (s : Bool) (j q : Fin m) (u M : ℝ) : Prop where
  next : j.val + 1 = q.val
  past : G.commonStart < u
  accurate : G.error.value u ≤ 1 / 2
  small : G.epsilon j ≤ 1
  later : G.epsilon q ≤ 1
  nonnegative : 0 ≤ M
  speed : 32 ≤ P.rate q u
  gap : 32 * (M + 514) ≤ P.rate j u - P.rate q u
  jump : ∀ l, q ≤ l →
    let z := atHeight s u ((G.room s j).good u)
    ‖(G.determination s j).logarithm l z - (G.determination s q).logarithm l z‖ ≤ 1 / P.rate j u

namespace FringePhase

theorem first (h : FringePhase G s j q u M) : j < q := Fin.lt_def.mpr (by rw [← h.next]; omega)

theorem started (h : FringePhase G s j q u M) (l : Fin m) : (G.room s l).start < u := by
  rw [G.common_start]
  exact h.past

theorem positive (h : FringePhase G s j q u M) (l : Fin m) : 0 < P.rate l u :=
  G.rates_positive s l u (h.started l)

theorem base (h : FringePhase G s j q u M) :
    (G.room s j).good u ∈ Ioo ((G.room s q).lower u) ((G.room s q).good u) := by
  have pos : 0 < q.val := by rw [← h.next]; omega
  have prev : (⟨q.val - 1, by omega⟩ : Fin m) = j := Fin.ext (by simp only; have := h.next; omega)
  constructor
  · rw [G.entering_boundary s q pos u h.past, prev]
    exact sub_lt_self _ ((G.room s j).collar_positive _ (h.started _))
  linarith [collar_edges_separated G s h.past h.first,
    (G.room s j).collar_positive _ (h.started _), (G.room s q).collar_positive _ (h.started _)]

theorem variation (h : FringePhase G s j q u M) (later : q ≤ l)
    (low : (G.room s j).good u ≤ v) (high : v ≤ (G.room s q).good u)
    (width : v ≤ (G.room s j).good u + 256 / P.rate j u ^ 2) :
    |phaseCos G s q l u v - phaseCos G s j l u ((G.room s j).good u)| ≤ 513 / P.rate j u := by
  let a := (G.room s j).good u
  let f := signedPhase G s q l u
  have top := ((atHeight_mem_band_iff _ _ _).mp (good_height_mem_band (G.room s q) (h.started q))).2.2
  have inc : f a ≤ f v :=
    (signedPhase_strictMonoOn G (h.started q) later (by linarith [h.accurate])).monotoneOn
      ⟨h.base.1, h.base.2.trans top⟩ ⟨h.base.1.trans_le low, high.trans_lt top⟩ low
  have phase : f v - f a ≤ 512 / P.rate j u := by
    have le := signedPhase_increment_le G (h.started q) later h.base.1 low (high.trans_lt top)
    have order := G.real_rate_order s j j l u (h.started _) (h.first.trans_le later)
    have factor : (1 + G.error.value u) * P.rate l u ≤ 2 * P.rate j u :=
      mul_le_mul (by linarith [h.accurate]) order.le (h.positive _).le two_pos.le
    refine le.trans ((mul_le_mul factor (by linarith : v - a ≤ 256 / P.rate j u ^ 2)
      (sub_nonneg.mpr low) (mul_nonneg two_pos.le (h.positive _).le)).trans_eq ?_)
    have := h.positive j
    field_simp
    <;> ring
  have changeCos : |phaseCos G s q l u v - phaseCos G s q l u a| ≤ 512 / P.rate j u := by
    unfold phaseCos
    rw [← cos_signedPhase, ← cos_signedPhase]
    exact (Real.abs_cos_sub_cos_le (f v) (f a)).trans ((abs_of_nonneg (sub_nonneg.mpr inc)).trans_le phase)
  have changeBand : |phaseCos G s q l u a - phaseCos G s j l u a| ≤ 1 / P.rate j u := by
    unfold phaseCos
    rw [abs_sub_comm]
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    have le := (Complex.abs_im_le_norm _).trans (h.jump l later)
    rw [Complex.sub_im] at le
    exact le
  exact (abs_sub_le _ (phaseCos G s q l u a) _).trans
    ((add_le_add changeCos changeBand).trans_eq (by ring))

#print axioms base
#print axioms variation

end FringePhase
end Hilbert16.CleanRoom.Route
