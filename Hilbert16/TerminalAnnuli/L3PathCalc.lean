import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.L3SlowStraight
import Hilbert16.TerminalAnnuli.MixedField
/-!
# Euler derivatives along pure-state profile curves

Along the real curve of slow profiles `v ↦ (o, (χ_j e^{β_j v})_j)` with
weights `β = W / D`, the derivative of a holomorphic function equals `1/D`
times its Euler derivative for the integer weights `W`.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Hilbert16.Blueprint Hilbert16.AdditivePrimitives

variable {k s : ℕ}

/-- The slow profile curve. -/
def slowCurve (o : Space k) (χ : Space s) (D : ℕ) (Ws : Fin s → ℤ) (v : ℝ) : ComplexSpace (k + s) :=
  complexify (Fin.append o (fun j => χ j * Real.exp (((Ws j : ℝ) / D) * v)))

theorem slowCurve_hasDerivAt (o : Space k) (χ : Space s) (D : ℕ) (Ws : Fin s → ℤ) (v : ℝ) :
    HasDerivAt (slowCurve o χ D Ws)
      (fun i => (((slowWeights Ws i : ℤ) : ℂ) / D) * slowCurve o χ D Ws v i) v := by
  refine hasDerivAt_pi.mpr fun i => ?_
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · simp only [slowCurve, complexify, slowWeights, Fin.append_left, Int.cast_zero, zero_div,
      zero_mul]
    exact hasDerivAt_const _ _
  · simp only [slowCurve, complexify, slowWeights, Fin.append_right]
    have h1 : HasDerivAt (fun v : ℝ => χ l * Real.exp (((Ws l : ℝ) / D) * v))
        (χ l * (Real.exp (((Ws l : ℝ) / D) * v) * ((Ws l : ℝ) / D))) v := by
      have := ((hasDerivAt_id v).const_mul ((Ws l : ℝ) / D)).exp
      simpa using this.const_mul (χ l)
    have h2 := h1.ofReal_comp
    convert h2 using 1
    push_cast
    ring

/-- Derivative of a holomorphic function along the slow profile curve. -/
theorem slowCurve_comp_hasDerivAt (o : Space k) (χ : Space s) (D : ℕ) (Ws : Fin s → ℤ) (v : ℝ)
    {g : ComplexSpace (k + s) → ℂ} (hg : DifferentiableAt ℂ g (slowCurve o χ D Ws v)) :
    HasDerivAt (fun v => g (slowCurve o χ D Ws v))
      ((1 / (D : ℂ)) * torusEuler (slowWeights Ws) g (slowCurve o χ D Ws v)) v := by
  have hc := slowCurve_hasDerivAt o χ D Ws v
  have hgd := (hg.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt v hc
  refine hgd.congr_deriv ?_
  show fderiv ℂ g (slowCurve o χ D Ws v) _ = _
  rw [fderiv_apply_eq_sum, torusEuler, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

#print axioms slowCurve_comp_hasDerivAt

end Hilbert16.TerminalAnnuli
