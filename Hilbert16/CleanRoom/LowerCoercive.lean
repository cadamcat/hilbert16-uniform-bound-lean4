import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CorrectedJacobian
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LayoutReadingJets
import Hilbert16.CleanRoom.LayoutTangent
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerDirections
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.LowerResponse
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.TangentProjection
import Hilbert16.CleanRoom.ThicknessDrop
import Hilbert16.CleanRoom.ThicknessEstimate
import Hilbert16.CleanRoom.ThicknessLinear
/-! # The lower physical Jacobian on the independent ball

Compare its lower rows with the center square on the directions
that fix the exogenous variables. The center square has zero
exogenous variation on these directions. The derivative variation
of the completed square and the comparison error pay one lower
inverse loss.
Source: `05-elimination.tex:319–352,383–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {M : Layout V e r}

theorem Layout.square_extra (L : Layout C e r) {i : ℕ} {z : Space (Y.n + e)}
    (inside : z ∈ L.domain i) (v : Space (Y.n + e)) (j : Fin e) :
    fderiv ℝ (L.square i) z v (Fin.natAdd Y.n j) = v (Fin.natAdd Y.n j) := by
  let g : Space (Y.n + e) →L[ℝ] ℝ := ContinuousLinearMap.proj (Fin.natAdd Y.n j)
  have read : g ∘ L.square i = g := by
    funext x
    change L.square i x (Fin.natAdd Y.n j) = x (Fin.natAdd Y.n j)
    rw [square, Fin.append_right]
    rfl
  have derivative := (g.hasFDerivAt.comp z (L.square_differentiable inside).hasFDerivAt).fderiv
  rw [read, g.hasFDerivAt.fderiv] at derivative
  exact DFunLike.congr_fun derivative.symm v

namespace LiftRequest

variable {i t : ℕ} {z x : Space (X.n + e)} {y : Space (Y.n + e)} {δ ε : ℝ}

theorem lower_projection (retain : V.retention = R.retention)
    (inside : z ∈ M.domain i) (there : y ∈ L.domain t) (hd : 0 ≤ δ) (he : 0 ≤ ε)
    (near : ∀ v j, |M.tangent i z v (R.ambientSlot j) -
      L.tangent t y (R.dropParameter v) j| ≤ δ * ‖v‖)
    (variation : ‖fderiv ℝ (M.square i) z - fderiv ℝ (M.square i) x‖ ≤ ε) (v : Space Y.n) :
    ‖fderiv ℝ (L.square t) y (R.dropParameter (R.lowerIn v))‖ ≤
      ‖R.lowerOut (fderiv ℝ (M.square i) x (R.lowerIn v))‖ + (δ + ε) * ‖v‖ := by
  let u := R.lowerIn v
  have hu : ‖u‖ ≤ ‖v‖ := R.norm_lowerIn _
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  induction j using Fin.addCases with
  | right j =>
    rw [L.square_extra there, R.lowerIn_apply, R.drop_withParameter, Fin.append_right,
      Pi.zero_apply, norm_zero]
    positivity
  | left j =>
    let k := Fin.castAdd e (Fin.cast R.center.1.symm j.castSucc)
    have h := near u (L.squarePosition (Fin.castAdd e j))
    have step : M.squarePosition k = R.ambientSlot (L.squarePosition (Fin.castAdd e j)) := by
      simp only [k, Layout.squarePosition, Fin.addCases_left, ambientSlot, retain]
      exact congrArg (Fin.castAdd I.k) (Fin.ext (R.lower_inputs j))
    rw [← step, ← M.square_tangent inside, ← L.square_tangent there, abs_sub_comm] at h
    let d := fderiv ℝ (M.square i) z - fderiv ℝ (M.square i) x
    have err := (norm_le_pi_norm (d u) k).trans
      ((d.le_opNorm u).trans (mul_le_mul variation hu (norm_nonneg _) he))
    have column : ‖fderiv ℝ (M.square i) x u k‖ ≤ ‖R.lowerOut (fderiv ℝ (M.square i) x u)‖ :=
      norm_le_pi_norm (R.lowerOut (fderiv ℝ (M.square i) x u)) j
    have step₁ := norm_sub_norm_le (fderiv ℝ (L.square t) y (R.dropParameter u) (Fin.castAdd e j))
      (fderiv ℝ (M.square i) z u k)
    rw [Real.norm_eq_abs (_ - _)] at step₁
    have step₂ := norm_sub_norm_le (fderiv ℝ (M.square i) z u k) (fderiv ℝ (M.square i) x u k)
    have hz := step₂.trans err
    have hy := step₁.trans (h.trans (mul_le_mul_of_nonneg_left hu hd))
    rw [add_mul]
    change ‖fderiv ℝ (L.square t) y (R.dropParameter u) (Fin.castAdd e j)‖ ≤ _
    linarith

theorem lower_inverse {G : Space (Y.n + e) →L[ℝ] Space (Y.n + e)}
    {A w : ℝ} (hA : 0 < A) (hw : 0 < w)
    (inv : G.IsInvertible) (bound : ‖G.inverse‖ ≤ A * w⁻¹)
    (small : A * δ ≤ w / 2)
    (H : Space Y.n →L[ℝ] Space Y.n)
    (near : ∀ v, ‖G (R.dropParameter (R.lowerIn v))‖ ≤ ‖H v‖ + δ * ‖v‖) :
    H.IsInvertible ∧ ‖H.inverse‖ ≤ 2 * A * w⁻¹ := by
  refine inverse_of_lower_bound H (by positivity) fun v => ?_
  have hi := G.inverse.le_opNorm (G (R.dropParameter (R.lowerIn v)))
  rw [inv.inverse_apply_self] at hi
  have step := (R.norm_drop_lowerIn v).trans (hi.trans (mul_le_mul bound
    (near v) (norm_nonneg _) (by positivity)))
  rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ hw] at step ⊢
  linarith [mul_le_mul_of_nonneg_right small (norm_nonneg v)]

#print axioms Layout.square_extra
#print axioms lower_projection
#print axioms lower_inverse

end LiftRequest
end Hilbert16.CleanRoom
