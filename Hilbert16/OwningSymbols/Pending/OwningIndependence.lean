import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.TailScaleIndependence
/-!
# Independence of the owning symbols from discarded coordinates

Source: 04-calculus.tex:95–109,356–390.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

open Set Filter
open scoped Topology

/-- Points of one room that agree on ordinary inputs and on free inputs of nodes
at least `i` have the same `scaleValue i` after any common small translation.
Source: 04-calculus.tex:95–109,315–336. -/
private theorem scaleValue_shift_eventuallyEq
    {C : PacketCore Tag F n b} {sign : Bool} {i : Fin m}
    (R : CurrentRoom C sign i) (x y : ComplexSpace (n + k))
    (hx : x ∈ R.domain) (hy : y ∈ R.domain)
    (ordinary : ∀ j : Fin n, x (Fin.castAdd k j) = y (Fin.castAdd k j))
    (free : ∀ l : Fin k, i.val ≤ (F.freeNode l).val →
      x (Fin.natAdd n l) = y (Fin.natAdd n l)) :
    (fun h => R.scaleValue i (x + h)) =ᶠ[𝓝 (0 : ComplexSpace (n + k))]
      fun h => R.scaleValue i (y + h) := by
  have hx0 : ∀ᶠ h in 𝓝 (0 : ComplexSpace (n + k)), x + h ∈ R.domain := by
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (R.domain_open.mem_nhds hx)
    filter_upwards [Metric.ball_mem_nhds (0 : ComplexSpace (n + k)) hε] with h hh
    refine hsub ?_
    rw [Metric.mem_ball, dist_eq_norm] at hh ⊢
    simpa [sub_zero, add_sub_cancel_left] using hh
  have hy0 : ∀ᶠ h in 𝓝 (0 : ComplexSpace (n + k)), y + h ∈ R.domain := by
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (R.domain_open.mem_nhds hy)
    filter_upwards [Metric.ball_mem_nhds (0 : ComplexSpace (n + k)) hε] with h hh
    refine hsub ?_
    rw [Metric.mem_ball, dist_eq_norm] at hh ⊢
    simpa [sub_zero, add_sub_cancel_left] using hh
  filter_upwards [hx0, hy0] with h hx' hy'
  refine R.tail_scales_independent (x + h) (y + h) hx' hy' ?_ ?_ i le_rfl
  · intro j
    have hxy := ordinary j
    simp only [Pi.add_apply, hxy]
  · intro l hl
    have hxy := free l hl
    simp only [Pi.add_apply, hxy]

/- Proof sketch. A representative is a `CurrentRoom R` with open domain, and the
value is `-complexIndependentJet [slot] (R.scaleValue i)`. By
`CurrentRoom.tail_scales_independent` (band `i`, scale `i`), `R.scaleValue i`
takes equal values at any two points of `R.domain` with equal ordinary inputs and
equal free inputs of nodes `≥ i`. If the slot is a free coordinate of a node `< i`,
the difference quotient along it vanishes, so the jet is `0` at both points.
Otherwise translate both points by `t` times the slot direction: for small `t`
both stay in the open domain and still agree on the retained inputs, so the
difference quotients agree and so do the limits. Write the jet through its
definition (`complexIndependentJet`, a real-directional derivative). -/
/-- The owning symbol of band `i` is independent of the free inputs of earlier
nodes. Source: 04-calculus.tex:95–109,356–390. -/
theorem owningDerivative_independent (C : PacketCore Tag F n b) (sign : Bool) (i : Fin m)
    (slot : ComplexDerivativeSlot (n + k)) :
    (owningDerivativeFunction C sign i slot).IndependentBefore
      (fun l => (F.freeNode l).val) i.val := by
  intro R x y hx hy ordinary free
  -- Retained inputs determine the scale, so the translated germs agree and
  -- their real derivatives at the two base points are equal.
  have hshift := scaleValue_shift_eventuallyEq R x y hx hy ordinary free
  have hderiv :
      fderiv ℝ (R.scaleValue i) x = fderiv ℝ (R.scaleValue i) y := by
    calc
      fderiv ℝ (R.scaleValue i) x
          = fderiv ℝ (R.scaleValue i) (x + 0) := by rw [add_zero]
      _ = fderiv ℝ (fun h => R.scaleValue i (x + h)) (0 : ComplexSpace (n + k)) :=
          (fderiv_comp_add_left (𝕜 := ℝ) (f := R.scaleValue i)
            (x := (0 : ComplexSpace (n + k))) x).symm
      _ = fderiv ℝ (fun h => R.scaleValue i (y + h)) (0 : ComplexSpace (n + k)) :=
          hshift.fderiv_eq (𝕜 := ℝ)
      _ = fderiv ℝ (R.scaleValue i) (y + 0) :=
          fderiv_comp_add_left (𝕜 := ℝ) (f := R.scaleValue i)
            (x := (0 : ComplexSpace (n + k))) y
      _ = fderiv ℝ (R.scaleValue i) y := by rw [add_zero]
  let v : ComplexSpace (n + k) :=
    Pi.single slot.1 (if slot.2 then Complex.I else (1 : ℂ))
  have hjet :
      complexIndependentJet [slot] (R.scaleValue i) x =
        complexIndependentJet [slot] (R.scaleValue i) y := by
    simpa only [complexIndependentJet] using
      congr_arg (fun φ : ComplexSpace (n + k) →L[ℝ] ℂ => φ v) hderiv
  simpa only [owningDerivativeFunction, owningDerivativeValue] using congrArg Neg.neg hjet

end Hilbert16.OwningSymbols
