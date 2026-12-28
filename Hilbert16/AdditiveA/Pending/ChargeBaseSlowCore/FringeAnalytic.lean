import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Defs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Factors
import Hilbert16.Blueprint.Controls
/-! # Analyticity of the fringe coefficients built from the factors -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers (smallTaylorCoeff)
open scoped BigOperators

namespace SlowChargeFactors

variable {a : ℕ} {d : ℕ} {r θ₀ s₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
  {F : ℂ → ℂ → ComplexSpace a → ℂ}

/-- The fringe coefficient `outer j · inner` is analytic on the capped fringe room.
Proof sketch: `Φ.outer_analytic j` on `inner ×ˢ ball 0 (2 r) ×ˢ room` (which contains the capped set, the
cap being dropped) times `Φ.inner_analytic R` composed with the analytic map `p ↦ (p.1, p.2.1 0, p.2.2)`;
`‖ζ 0‖ ≤ ‖ζ‖ < 2 r` (`norm_le_pi_norm`). `AnalyticAt.mul`, `AnalyticAt.comp`.
Source: `06-additive.tex:1173–1196`. -/
theorem fringeCoeff_analytic (Φ : SlowChargeFactors d r θ₀ s₀ α₀ room upper F) (j : ℕ) (R : ℝ) :
    AnalyticOnNhd ℂ
      (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => Φ.fringeCoeff j R p.1 p.2.1 p.2.2)
      {p | p.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧ ‖p.1‖ < 2 * R ∧
        p.2.1 ∈ Metric.ball 0 (2 * r) ∧ p.2.2 ∈ room ∧ ‖p.2.1 0‖ ^ d * R < 128 * ‖p.1‖} := by
  intro p hp
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp
  have hz : ‖p.2.1 0‖ < 2 * r :=
    lt_of_le_of_lt (norm_le_pi_norm p.2.1 0) (mem_ball_zero_iff.1 h3)
  have hout : AnalyticAt ℂ
      (fun q : ℂ × (Fin 5 → ℂ) × ComplexSpace a => Φ.outer j q.1 q.2.1 q.2.2) p :=
    Φ.outer_analytic j p ⟨h1, h3, h4⟩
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
  have hin : AnalyticAt ℂ
      (fun q : ℂ × ℂ × ComplexSpace a => Φ.inner R q.1 q.2.1 q.2.2) (p.1, p.2.1 0, p.2.2) :=
    Φ.inner_analytic R _ ⟨h1, h2, hz, h4, h5⟩
  have hg : AnalyticAt ℂ
      (fun q : ℂ × (Fin 5 → ℂ) × ComplexSpace a => Φ.inner R q.1 (q.2.1 0) q.2.2) p :=
    AnalyticAt.comp
      (g := fun q : ℂ × ℂ × ComplexSpace a => Φ.inner R q.1 q.2.1 q.2.2)
      (f := fun q : ℂ × (Fin 5 → ℂ) × ComplexSpace a => (q.1, q.2.1 0, q.2.2)) (x := p) hin hL
  exact hout.mul hg

end SlowChargeFactors

end Hilbert16.AdditiveA
