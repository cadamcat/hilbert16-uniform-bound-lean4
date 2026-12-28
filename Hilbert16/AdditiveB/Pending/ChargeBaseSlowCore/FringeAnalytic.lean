import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Defs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Terms
import Hilbert16.Blueprint.Controls
/-! # Analyticity of the fringe coefficients of a slow expansion -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom SlowChargeInner chargeArguments chargeSeries
  chargeProfileSum)
open Hilbert16.OneRateLayers (smallTaylorCoeff)
open scoped BigOperators

namespace SlowChargeExpansion

variable {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}

/-- One term of the fringe coefficients is analytic on the capped fringe room. The outer series of the term
is analytic on its room, and the inner kernels at the anchor are analytic on the capped set and lie in the
ball of the outer series there. -/
private theorem term_fringeCoeff_analytic (t : SlowChargeTerm d r θ₀ α₀ room upper) (j : ℕ) (R : ℝ) :
    AnalyticOnNhd ℂ
      (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => t.fringeCoeff j R p.1 p.2.1 p.2.2)
      {p | p.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧ ‖p.1‖ < 2 * R ∧
        p.2.1 ∈ Metric.ball 0 (2 * r) ∧ p.2.2 ∈ room ∧ ‖p.2.1 0‖ ^ d * R < 128 * ‖p.1‖} := by
  intro p hp
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp
  have hz : ‖p.2.1 0‖ < 2 * r :=
    lt_of_le_of_lt (norm_le_pi_norm p.2.1 0) (mem_ball_zero_iff.1 h3)
  have hD : t.args R p.1 (p.2.1 0) p.2.2 ∈ Metric.ball t.outer.center t.outer.radius := by
    rw [Metric.mem_ball, dist_pi_lt_iff t.outer.radius_pos]
    intro i
    rw [dist_eq_norm]
    show ‖(t.inner i).inner R p.1 (p.2.1 0) p.2.2 - t.outer.center i‖ < t.outer.radius
    have hi := t.inner_mem i R p.1 (p.2.1 0) p.2.2 h1 h2 hz h4 h5
    linarith [t.outer.radius_pos]
  have hout : AnalyticAt ℂ
      (fun q : ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace t.slots =>
        t.outer.outer j q.1 q.2.1 q.2.2.1 q.2.2.2)
      (p.1, p.2.1, p.2.2, t.args R p.1 (p.2.1 0) p.2.2) :=
    t.outer.outer_analytic j _ ⟨h1, h3, h4, hD⟩
  have hfst : AnalyticAt ℂ (fun q : ℂ × (Fin 5 → ℂ) × ComplexSpace a => q.1) p :=
    analyticAt_fst
  have hsnd : AnalyticAt ℂ (fun q : ℂ × (Fin 5 → ℂ) × ComplexSpace a => q.2) p :=
    analyticAt_snd
  have hcoord : AnalyticAt ℂ (fun q : ℂ × (Fin 5 → ℂ) × ComplexSpace a => q.2.1) p :=
    analyticAt_fst.comp hsnd
  have hproj : AnalyticAt ℂ (fun v : Fin 5 → ℂ => v 0) p.2.1 :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 0).analyticAt p.2.1
  have hev : AnalyticAt ℂ (fun q : ℂ × (Fin 5 → ℂ) × ComplexSpace a => q.2.1 0) p :=
    AnalyticAt.comp (g := fun v : Fin 5 → ℂ => v 0)
      (f := fun q : ℂ × (Fin 5 → ℂ) × ComplexSpace a => q.2.1) (x := p) hproj hcoord
  have hsnd2 : AnalyticAt ℂ (fun q : ℂ × (Fin 5 → ℂ) × ComplexSpace a => q.2.2) p :=
    analyticAt_snd.comp hsnd
  have hL : AnalyticAt ℂ
      (fun q : ℂ × (Fin 5 → ℂ) × ComplexSpace a => (q.1, q.2.1 0, q.2.2)) p :=
    hfst.prod (hev.prod hsnd2)
  have hargs : AnalyticAt ℂ
      (fun q : ℂ × (Fin 5 → ℂ) × ComplexSpace a => t.args R q.1 (q.2.1 0) q.2.2) p := by
    refine (analyticAt_pi_iff (f := fun (i : Fin t.slots)
      (q : ℂ × (Fin 5 → ℂ) × ComplexSpace a) => (t.inner i).inner R q.1 (q.2.1 0) q.2.2)).2
      (fun i => ?_)
    have hin : AnalyticAt ℂ
        (fun q : ℂ × ℂ × ComplexSpace a => (t.inner i).inner R q.1 q.2.1 q.2.2)
        (p.1, p.2.1 0, p.2.2) :=
      (t.inner i).inner_analytic R _ ⟨h1, h2, hz, h4, h5⟩
    exact AnalyticAt.comp
      (g := fun q : ℂ × ℂ × ComplexSpace a => (t.inner i).inner R q.1 q.2.1 q.2.2)
      (f := fun q : ℂ × (Fin 5 → ℂ) × ComplexSpace a => (q.1, q.2.1 0, q.2.2)) (x := p) hin hL
  have hF : AnalyticAt ℂ
      (fun q : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
        (q.1, q.2.1, q.2.2, t.args R q.1 (q.2.1 0) q.2.2)) p :=
    hfst.prod (hcoord.prod (hsnd2.prod hargs))
  exact AnalyticAt.comp
    (g := fun q : ℂ × (Fin 5 → ℂ) × ComplexSpace a × ComplexSpace t.slots =>
      t.outer.outer j q.1 q.2.1 q.2.2.1 q.2.2.2)
    (f := fun q : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
      (q.1, q.2.1, q.2.2, t.args R q.1 (q.2.1 0) q.2.2)) (x := p) hout hF

/-- The fringe coefficients of an expansion are analytic on the capped fringe room.
Proof sketch: a finite sum (`Finset.analyticOnNhd_sum`); for one term, `outer_analytic j` composed with the analytic map
`p ↦ (p.1, p.2.1, p.2.2, args R p.1 (p.2.1 0) p.2.2)`, whose last component is analytic on the capped set by
`(inner i).inner_analytic R` composed with `p ↦ (p.1, p.2.1 0, p.2.2)` (`‖ζ 0‖ ≤ ‖ζ‖ < 2 r`, `norm_le_pi_norm`), and maps
into `ball center radius` by `inner_mem` (`≤ radius / 2 < radius`, sup norm: `pi_norm_lt_iff`). The capped set is open
in the relevant sense only through `AnalyticOnNhd` pointwise: use `AnalyticAt.comp` at each point.
Source: `06-additive.tex:1173–1196`. -/
theorem fringe_analytic (E : SlowChargeExpansion d r θ₀ α₀ room upper) (π : ℤ × ℤ × ℕ × ℕ) (j : ℕ)
    (R : ℝ) :
    AnalyticOnNhd ℂ
      (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => E.fringe π j R p.1 p.2.1 p.2.2)
      {p | p.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧ ‖p.1‖ < 2 * R ∧
        p.2.1 ∈ Metric.ball 0 (2 * r) ∧ p.2.2 ∈ room ∧ ‖p.2.1 0‖ ^ d * R < 128 * ‖p.1‖} := by
  unfold fringe
  exact Finset.analyticOnNhd_fun_sum _ fun t _ => term_fringeCoeff_analytic (E.term t) j R

end SlowChargeExpansion

end Hilbert16.AdditiveB
