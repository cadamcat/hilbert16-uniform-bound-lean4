import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.L3PathCalc
import Hilbert16.TerminalAnnuli.L3SlowStraight
import Hilbert16.TerminalAnnuli.L3StraightData
import Hilbert16.TerminalAnnuli.L3Straighten
/-!
# The straightened state along actual logarithmic paths

Along a state path `v(θ)` whose slow profiles follow the slow curve, the
orbit average `b` is constant, the primitive `H` moves with derivative
`(f − b) v' / D`, and the straightened state `ṽ = v + D H / b` moves with
derivative `v' f / b`, where `f` is the reciprocal slow factor.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Hilbert16.Blueprint Hilbert16.AdditivePrimitives

variable {k s : ℕ}

/-- Chain rule through the slow curve and the state path. -/
theorem slowPath_hasDerivAt (o : Space k) (χ : Space s) (D : ℕ) (Ws : Fin s → ℤ)
    (v : ℝ → ℝ) (v' θ : ℝ) (hv : HasDerivAt v v' θ)
    {g : ComplexSpace (k + s) → ℂ} (hg : DifferentiableAt ℂ g (slowCurve o χ D Ws (v θ))) :
    HasDerivAt (fun θ => g (slowCurve o χ D Ws (v θ)))
      (v' • ((1 / (D : ℂ)) * torusEuler (slowWeights Ws) g (slowCurve o χ D Ws (v θ)))) θ :=
  (slowCurve_comp_hasDerivAt o χ D Ws (v θ) hg).scomp θ hv

/-- Derivatives of the average and the primitive along a state path. -/
theorem straight_path_derivs {U : Set (ComplexSpace (k + s))} (o : Space k) (χ : Space s)
    (D : ℕ) (hD : 0 < D) (Ws : Fin s → ℤ) {f : ComplexSpace (k + s) → ℂ}
    (hbA : AnalyticOnNhd ℂ (straightAvg (slowWeights Ws) f) U)
    (hHA : AnalyticOnNhd ℂ (straightPrim (slowWeights Ws) f) U)
    (hdec : ∀ x ∈ U, f x = straightAvg (slowWeights Ws) f x +
      torusEuler (slowWeights Ws) (straightPrim (slowWeights Ws) f) x)
    (hEb : ∀ x ∈ U, torusEuler (slowWeights Ws) (straightAvg (slowWeights Ws) f) x = 0)
    (v : ℝ → ℝ) (v' θ : ℝ) (hv : HasDerivAt v v' θ)
    (hw : slowCurve o χ D Ws (v θ) ∈ U) :
    HasDerivAt (fun θ => straightAvg (slowWeights Ws) f (slowCurve o χ D Ws (v θ))) 0 θ ∧
    HasDerivAt (fun θ => straightPrim (slowWeights Ws) f (slowCurve o χ D Ws (v θ)))
      (v' • ((1 / (D : ℂ)) * (f (slowCurve o χ D Ws (v θ)) -
        straightAvg (slowWeights Ws) f (slowCurve o χ D Ws (v θ))))) θ := by
  constructor
  · have h := slowPath_hasDerivAt o χ D Ws v v' θ hv (hbA _ hw).differentiableAt
    rw [hEb _ hw, mul_zero, smul_zero] at h
    exact h
  · have h := slowPath_hasDerivAt o χ D Ws v v' θ hv (hHA _ hw).differentiableAt
    have e : torusEuler (slowWeights Ws) (straightPrim (slowWeights Ws) f)
        (slowCurve o χ D Ws (v θ)) = f (slowCurve o χ D Ws (v θ)) -
          straightAvg (slowWeights Ws) f (slowCurve o χ D Ws (v θ)) := by
      rw [hdec _ hw]; ring
    rw [e] at h
    exact h

/-- The straightened state moves with derivative `v' f / b`. -/
theorem straight_state_hasDerivAt {U : Set (ComplexSpace (k + s))} (o : Space k) (χ : Space s)
    (D : ℕ) (hD : 0 < D) (Ws : Fin s → ℤ) {f : ComplexSpace (k + s) → ℂ}
    (hbA : AnalyticOnNhd ℂ (straightAvg (slowWeights Ws) f) U)
    (hHA : AnalyticOnNhd ℂ (straightPrim (slowWeights Ws) f) U)
    (hdec : ∀ x ∈ U, f x = straightAvg (slowWeights Ws) f x +
      torusEuler (slowWeights Ws) (straightPrim (slowWeights Ws) f) x)
    (hEb : ∀ x ∈ U, torusEuler (slowWeights Ws) (straightAvg (slowWeights Ws) f) x = 0)
    (hb0 : ∀ x ∈ U, straightAvg (slowWeights Ws) f x ≠ 0)
    (v : ℝ → ℝ) (v' θ : ℝ) (hv : HasDerivAt v v' θ)
    (hw : slowCurve o χ D Ws (v θ) ∈ U) :
    HasDerivAt (fun θ => (v θ : ℂ) + (D : ℂ) *
        straightPrim (slowWeights Ws) f (slowCurve o χ D Ws (v θ)) /
        straightAvg (slowWeights Ws) f (slowCurve o χ D Ws (v θ)))
      ((v' : ℂ) * (f (slowCurve o χ D Ws (v θ)) /
        straightAvg (slowWeights Ws) f (slowCurve o χ D Ws (v θ)))) θ := by
  obtain ⟨hb, hH⟩ := straight_path_derivs o χ D hD Ws hbA hHA hdec hEb v v' θ hv hw
  have hB := hb0 _ hw
  have hq := ((hH.const_mul (D : ℂ)).div hb hB)
  have hv' : HasDerivAt (fun θ => (v θ : ℂ)) (v' : ℂ) θ := hv.ofReal_comp
  convert hv'.add hq using 1
  have hDne : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  simp only [Complex.real_smul, mul_zero, sub_zero]
  field_simp
  ring

#print axioms straight_path_derivs
#print axioms straight_state_hasDerivAt

end Hilbert16.TerminalAnnuli
