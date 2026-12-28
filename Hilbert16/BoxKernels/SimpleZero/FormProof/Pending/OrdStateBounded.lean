import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.FormProof.RootHyp
import Hilbert16.BoxKernels.ZeroNozero.LogPath
/-!
# Boundedness of realized ordinary blocks and states
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

/-
Proof sketch:
`N.room x hx` puts `complexify (N.factor.arguments p X z)` in
`ball N.factor.center N.factor.radius`; hence every coordinate of the real
argument has absolute value `≤ ‖N.factor.center‖ + N.factor.radius`
(`norm_complexify`-type bound, sup norm). The ordinary block and the state are
coordinates of the argument (`argOrd`/last slot of `mkArg`), so `ordState N '' P.region`
lies in a closed ball of radius `‖center‖ + radius` around `0` in the product
(sup metric); use `Metric.isBounded_iff_subset_closedBall`.
-/
/-- The realized ordinary blocks and states of a box are bounded: the
realized factor arguments lie in the fixed ball of the factor.
Source: 09-subdivision.tex:365–401. -/
theorem ordState_bounded (N : TerminalBoxForm P ε) :
    Bornology.IsBounded (ordState N '' P.region) := by
  let R : ℝ := ‖N.factor.center‖ + N.factor.radius
  have hR : 0 ≤ R := by
    dsimp [R]
    exact add_nonneg (norm_nonneg _) N.factor.radius_positive.le
  rw [Metric.isBounded_iff_subset_closedBall (0 : Space N.factor.ordinaryCount × ℝ)]
  refine ⟨R, ?_⟩
  intro y hy
  change ∃ x, x ∈ P.region ∧ ordState N x = y at hy
  rcases hy with ⟨x, hx, hxy⟩
  subst y
  let p : Space a := fun j => x (Fin.castAdd 2 j)
  let X : Space N.profiles.count :=
    N.profiles.value p (P.coordinate x).1 1
  let args : Space (N.factor.ordinaryCount + N.profiles.count + 1) :=
    N.factor.arguments p X (P.coordinate x).2
  have hball' : dist (complexify (N.factor.arguments
      (fun j => x (Fin.castAdd 2 j))
      (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
      (P.coordinate x).2)) N.factor.center < N.factor.radius :=
    Metric.mem_ball.mp (N.room x hx)
  rw [dist_eq_norm] at hball'
  have hball : ‖complexify args - N.factor.center‖ < N.factor.radius := by
    simpa only [args, p, X] using hball'
  have hcoord (i : Fin (N.factor.ordinaryCount + N.profiles.count + 1)) :
      ‖(complexify args) i‖ ≤ R := by
    have hdiff : ‖(complexify args) i - N.factor.center i‖ ≤
        ‖complexify args - N.factor.center‖ := by
      simpa only [Pi.sub_apply] using norm_le_pi_norm
        (complexify args - N.factor.center) i
    calc
      ‖(complexify args) i‖ ≤
          ‖(complexify args) i - N.factor.center i‖ + ‖N.factor.center i‖ :=
        norm_le_norm_sub_add _ _
      _ ≤ ‖complexify args - N.factor.center‖ + ‖N.factor.center i‖ :=
        add_le_add hdiff le_rfl
      _ ≤ N.factor.radius + ‖N.factor.center i‖ :=
        add_le_add hball.le le_rfl
      _ ≤ N.factor.radius + ‖N.factor.center‖ :=
        add_le_add le_rfl (norm_le_pi_norm N.factor.center i)
      _ = R := by
        dsimp [R]
        ring
  have hOrd : ‖N.factor.ordinary p‖ ≤ R := by
    apply (pi_norm_le_iff_of_nonneg hR).2
    intro j
    have hj := hcoord (Fin.castAdd 1 (Fin.castAdd N.profiles.count j))
    have heq : (complexify args) (Fin.castAdd 1 (Fin.castAdd N.profiles.count j)) =
        ((N.factor.ordinary p j : ℝ) : ℂ) := by
      simp [args, ScalarFactor.arguments, complexify, Fin.append_left]
    rw [heq] at hj
    simpa only [Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] using hj
  have hState : ‖(P.coordinate x).2‖ ≤ R := by
    have hz := hcoord (Fin.natAdd (N.factor.ordinaryCount + N.profiles.count) (0 : Fin 1))
    have heq : (complexify args)
        (Fin.natAdd (N.factor.ordinaryCount + N.profiles.count) (0 : Fin 1)) =
        (((P.coordinate x).2 : ℝ) : ℂ) := by
      simp [args, ScalarFactor.arguments, complexify]
    rw [heq] at hz
    simpa only [Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] using hz
  rw [Metric.mem_closedBall, dist_zero_right]
  change ‖(N.factor.ordinary p, (P.coordinate x).2)‖ ≤ R
  rw [Prod.norm_def]
  exact max_le hOrd hState

end Hilbert16.BoxKernels
