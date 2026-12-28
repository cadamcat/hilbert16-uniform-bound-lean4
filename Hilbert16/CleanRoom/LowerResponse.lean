import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CorrectedJacobian
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LayoutPowerMove
import Hilbert16.CleanRoom.LayoutReadingJets
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerDirections
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # The record derivative at fixed lower output

The tangent of the completed square already includes the first
transverse substitution. Take its lower rows and restrict its
columns to the lower variable and the fresh parameter in turn.
Source: `05-elimination.tex:334–352`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r s : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} (R : LiftRequest X I L)
  {V : Segment X I E} {M : Layout V e r}

theorem lower_columns {f : Space (X.n + e) → Space s} {z : Space (X.n + e)}
    (df : DifferentiableAt ℝ f z) :
    fderiv ℝ (fun y => f (R.withParameter y (R.parameter z) (unknownBlock z))) (R.lowerVariables z) =
      fderiv ℝ f z ∘L R.lowerIn ∧
    deriv (fun v => f (R.withParameter (R.lowerVariables z) v (unknownBlock z))) (R.parameter z) =
      fderiv ℝ f z R.unitParameter := by
  have atPoint : HasFDerivAt f (fderiv ℝ f z)
      (R.withParameter (R.lowerVariables z) (R.parameter z) (unknownBlock z)) := by
    rw [R.withParameter_recovers]
    exact df.hasFDerivAt
  exact ⟨(atPoint.comp (f := fun q => R.withParameter q (R.parameter z) (unknownBlock z))
    (R.lowerVariables z) (R.lowerIn_derivative _ _ _)).fderiv,
    (atPoint.comp_hasDerivAt_of_eq (R.parameter z) (R.parameter_derivative (R.lowerVariables z) _ (unknownBlock z)) rfl).deriv⟩

def lowerResponse (F : Space (X.n + e) →L[ℝ] Space (X.n + e))
    (G : Space (X.n + e) →L[ℝ] Space r) (inv err : ℝ) : Prop :=
  let Yq := (R.lowerOut ∘L F) ∘L R.lowerIn
  let Rq := G ∘L R.lowerIn
  let Yu := R.lowerOut (F R.unitParameter)
  let Ru := G R.unitParameter
  Yq.IsInvertible ∧ ‖Yq.inverse‖ ≤ inv ∧ ‖Ru - Rq (Yq.inverse Yu)‖ ≤ err

theorem lowerRecords_of_response {ρ : ℕ → ℝ} {power loss accuracy : ℕ} {c K : ℝ}
    (hc : 0 < c) (hK : 0 < K)
    (bound : ∀ᶠ i in atTop, ∀ z ∈ ball (M.anchor i) (c * V.hitScale ρ i ^ power),
      z ∈ M.domain i ∧ R.lowerResponse (fderiv ℝ (M.square i) z) (fderiv ℝ (M.output i) z)
        (K * (V.hitScale ρ i ^ loss)⁻¹) (K * V.hitScale ρ i ^ accuracy)) :
    R.lowerRecords M ρ power loss accuracy := by
  intro _
  refine ⟨c, K, hc, hK, ?_⟩
  filter_upwards [bound] with i hi
  dsimp only
  intro z hz
  obtain ⟨inside, response⟩ := hi z hz
  let f := R.lowerOut ∘ M.square i
  have df : DifferentiableAt ℝ f z :=
    R.lowerOut.differentiableAt.comp z (M.square_differentiable inside)
  have read (x : Space (X.n + e)) :
      (fun j : Fin Y.n => M.physical i x (Fin.cast R.center.1.symm j.castSucc)) = f x := by
    funext j
    change _ = M.square i x (Fin.castAdd e (Fin.cast R.center.1.symm j.castSucc))
    rw [Layout.square, Fin.append_left]
  have derivative : fderiv ℝ f z = R.lowerOut ∘L fderiv ℝ (M.square i) z :=
    (R.lowerOut.hasFDerivAt.comp z (M.square_differentiable inside).hasFDerivAt).fderiv
  obtain ⟨yq, yu⟩ := R.lower_columns df
  obtain ⟨rq, ru⟩ := R.lower_columns (M.output_differentiable inside)
  have qrows := funext fun q => read (R.withParameter q (R.parameter z) (unknownBlock z))
  have urows := funext fun u => read (R.withParameter (R.lowerVariables z) u (unknownBlock z))
  rw [qrows, urows, yq, yu, rq, ru, derivative]
  exact ⟨inside, response⟩

#print axioms lower_columns
#print axioms lowerRecords_of_response

end Hilbert16.CleanRoom.LiftRequest
