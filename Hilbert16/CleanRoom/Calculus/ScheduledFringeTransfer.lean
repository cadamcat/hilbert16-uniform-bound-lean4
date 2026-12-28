import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledFringeDisc
import Hilbert16.CleanRoom.Calculus.ScheduledFringeMaximum
import Hilbert16.CleanRoom.Calculus.ScheduledFringeUpper
import Hilbert16.Separation.RateDefects
/-! # Transfer from a good collar to a more vertical point

The disc can cross the upper edge of the selected collar.
Compare the costs on its real projection before weighting.
Only the part of the disc above the join uses a source bound.
Source: `03-separation.tex:115–147,959–1058,1335–1374`,
`04-calculus.tex:407–429,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {G : AngularGeometry P} {s : Bool} {j q : Fin m}
  {z : ℂ} {f : ℂ → ℂ} {B r c K : ℝ}

set_option maxHeartbeats 2300000 in
theorem fringeTransfer (nonneg : 0 ≤ K) :
    ∃ start, ∀ {P : FreePath F} {G : AngularGeometry P} {s : Bool} {j q : Fin m}
      {z : ℂ} {f : ℂ → ℂ} {B r c : ℝ},
      j.val + 1 = q.val → 0 < r → 0 ≤ c → 0 ≤ B →
      z ∈ (G.room s j).fringe →
      (∀ u, |u - z.re| ≤ r → G.commonStart < u ∧ start < u ∧
        signedHeight s z ≤ fringeFloor G s j q u + r / 8 ∧
        P.joinCost j z.re / 2 ≤ P.joinCost j u) →
      (∀ v ∈ (G.room s j).collar, |v.re - z.re| ≤ r →
        ‖f v‖ ≤ B * Real.exp (-c * P.joinCost j v.re)) →
      (∀ v, ‖v - z‖ ≤ r → fringeFloor G s j q v.re ≤ signedHeight s v →
        |v.im| ≤ 1 ∧ ContDiffAt ℝ 1 f v ∧
        ‖f v‖ ≤ B * Real.exp (c * P.joinCost j z.re / 64) ∧
        (fringeFloor G s j q v.re < signedHeight s v →
          ‖pathDefect f v‖ ≤ Real.exp (-(c * P.joinCost j z.re / 2)) * (K * Real.exp (-v.re)))) →
      ‖f z‖ ≤ (B + 2) * Real.exp (-(c / 16) * P.joinCost j z.re) := by
  obtain ⟨start, maximum⟩ := fringeMaximum nonneg
  refine ⟨start, ?_⟩
  intro P G s j q z f B r c next pos rate price hit room bottom above
  let V := P.joinCost j z.re
  have v0 : 0 ≤ V := div_nonneg (Real.exp_pos _).le (G.rates_positive s j _ hit.1.1).le
  have cost : 0 ≤ c * V / 2 := by positivity
  have cont := fringeFloor_continuous G s j q
  have atCenter : |z.re - z.re| ≤ r := by simpa using pos.le
  let U := fringeDisc s z r (fringeFloor G s j q)
  have pay (w : ℂ) (hw : |w.re - z.re| ≤ r) (mem : w ∈ (G.room s j).collar) :
      ‖f w‖ ≤ B * Real.exp (-(c * V / 2)) := by
    refine (bottom w mem hw).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) price)
    have h : V / 2 ≤ P.joinCost j w.re := (room _ hw).2.2.2
    linarith [mul_le_mul_of_nonneg_left h rate]
  have atFloor (w : ℂ) (hd : ‖w - z‖ ≤ r) (eq : signedHeight s w = fringeFloor G s j q w.re) :
      ‖f w‖ ≤ B * Real.exp (-(c * V / 2)) := by
    have hu : |w.re - z.re| ≤ r := (Complex.abs_re_le_norm (w - z)).trans hd
    refine fringeEdge next (room _ hu).1 eq (above w hd eq.ge).2.1.continuousAt ?_
    exact fun v hv same => pay v (by rw [same]; exact hu) hv
  rcases lt_trichotomy (signedHeight s z) (fringeFloor G s j q z.re) with below|eq|high
  · have here : z ∈ (G.room s j).collar := by
      rw [fringeFloor_eq _ _ next (room _ atCenter).1] at below
      exact ⟨hit.1, abs_lt.mpr ⟨by linarith [hit.2.1], by linarith⟩⟩
    exact (pay z atCenter here).trans (mul_le_mul (by linarith)
      (Real.exp_le_exp.mpr (by unfold V; nlinarith [mul_nonneg rate v0])) (Real.exp_pos _).le (by positivity))
  · exact (atFloor z (by simpa using pos.le) eq).trans (mul_le_mul (by linarith)
      (Real.exp_le_exp.mpr (by unfold V; nlinarith [mul_nonneg rate v0])) (Real.exp_pos _).le (by positivity))
  have mem : z ∈ U := ⟨Metric.mem_ball_self pos, high⟩
  have shape (w) (hw : w ∈ closure U) :=
    fringeDisc_shape cont (fun t ht => (room t ht).2.2.1) hw
  have good (w) (hw : w ∈ closure U) := above w (fringeDisc_closed cont hw).1 (fringeDisc_closed cont hw).2
  rw [show -(c / 16) * P.joinCost j z.re = -(c * V / 2 / 8) by unfold V; ring]
  refine maximum pos cost price (fringeDisc_open _ _ _ cont) mem shape ?_
    (fun w hw => (good w hw).2.1) (fun w hw => (good w (subset_closure hw)).2.2.2 hw.2) ?_
  · intro w hw
    have near : |w.re - z.re| ≤ r := (Complex.abs_re_le_norm (w - z)).trans (shape _ (subset_closure hw)).1
    exact ⟨(room _ near).2.1, (good w (subset_closure hw)).1⟩
  intro w hw
  have cl := frontier_subset_closure hw
  rcases fringeDisc_frontier cont hw with edge|arc
  · exact Or.inl (atFloor w (shape w cl).1 edge)
  refine Or.inr ⟨arc, ?_⟩
  rw [show c * V / 2 / 32 = c * P.joinCost j z.re / 64 by unfold V; ring]
  exact (good w cl).2.2.1

#print axioms fringeTransfer

end Hilbert16.CleanRoom.Route
