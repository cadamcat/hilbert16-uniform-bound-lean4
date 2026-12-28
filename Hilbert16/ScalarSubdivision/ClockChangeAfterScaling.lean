import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.SignedClock
import Hilbert16.ScalarSubdivision.StateScaling
import Hilbert16.ScalarSubdivision.StateScalingGeometry
/-! # Euler clock changes after actual state scaling -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- State scaling preserves the old clock, so the same clock center and
orientation remain valid on every retained physical subregion.
Source: 09-subdivision.tex:78–105,479–493. -/
def clockChangeDomain_afterStateScaling (s : Space a → ℝ → ℝ)
    (D : StateScalingDomain P s) (c : Space a → ℝ) (σ : ℝ)
    (E : ClockChangeDomain P c σ) (hsub : D.region ⊆ E.region) :
    ClockChangeDomain (stateScalingPiece P s D) c σ where
  region := D.region
  subset := Subset.rfl
  fiber_open := D.fiber_open
  definable := D.definable
  center_definable := globallySubanalyticOn_mono E.center_definable D.definable hsub
  positive_clock x hx := E.positive_clock x (hsub hx)

theorem clockChange_afterStateScaling_coordinate (s : Space a → ℝ → ℝ)
    (D : StateScalingDomain P s) (c : Space a → ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (E : ClockChangeDomain P c σ) (hsub : D.region ⊆ E.region) (x : Space (a + 2)) :
    (clockChangePiece (stateScalingPiece P s D) c hσ
      (clockChangeDomain_afterStateScaling s D c σ E hsub)).coordinate x =
        (σ * ((P.coordinate x).1 - c (fun j => x (Fin.castAdd 2 j))),
          (P.coordinate x).2 / s (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1) := rfl

/-- The state-scale logarithmic drift is multiplied by the exact same
Euler multiplier as the original field. Source: 09-subdivision.tex:479–493. -/
theorem clockChange_afterStateScaling_scalar (s : Space a → ℝ → ℝ)
    (D : StateScalingDomain P s) (c : Space a → ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (E : ClockChangeDomain P c σ) (hsub : D.region ⊆ E.region)
    {x : Space (a + 2)} (hx : x ∈ D.region) :
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let τ := (P.coordinate x).1
    let z := (P.coordinate x).2 / s p τ
    let Q := clockChangePiece (stateScalingPiece P s D) c hσ
      (clockChangeDomain_afterStateScaling s D c σ E hsub)
    Q.scalar p (Q.coordinate x) =
      ((τ - c p) / τ) * P.scalar p (P.coordinate x) / s p τ -
        ((τ - c p) * deriv (s p) τ / s p τ) * z := by
  let p : Space a := fun j => x (Fin.castAdd 2 j)
  let τ := (P.coordinate x).1
  have ht : τ ≠ 0 := ne_of_gt (P.positive_clock x (D.subset hx))
  have hs : s p τ ≠ 0 := D.scale_nonzero x hx
  have hi := stateScaling_leftInverse (s p) (P.coordinate x) hs
  change (clockChangePiece (stateScalingPiece P s D) c hσ
    (clockChangeDomain_afterStateScaling s D c σ E hsub)).scalar p
      (signedClock (c p) σ ((stateScalingPiece P s D).coordinate x)) = _
  rw [clockChangePiece_scalar]
  change ((τ - c p) / τ) *
      (P.scalar p (stateScalingInverse (s p) (stateScaling (s p) (P.coordinate x))) / s p τ -
        τ * deriv (s p) τ / s p τ * ((P.coordinate x).2 / s p τ)) =
      ((τ - c p) / τ) * P.scalar p (P.coordinate x) / s p τ -
        ((τ - c p) * deriv (s p) τ / s p τ) * ((P.coordinate x).2 / s p τ)
  rw [hi]
  field_simp [ht, hs]
  <;> ring

#print axioms clockChangeDomain_afterStateScaling
#print axioms clockChange_afterStateScaling_coordinate
#print axioms clockChange_afterStateScaling_scalar

end Hilbert16.ScalarSubdivision
