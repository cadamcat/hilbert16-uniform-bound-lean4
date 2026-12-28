import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CorrectedJacobian
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LayoutPowerMove
import Hilbert16.CleanRoom.LayoutRecordDerivative
import Hilbert16.CleanRoom.RetainedInputsInverse
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # The tangent inverse records on their actual image room

At an admitted source point in the power source ball whose image
lies in the prescribed inverse image ball, the inverse is the
same point. Its differentiated identity transfers the measured
record bound to the inverse Jacobian of the actual square.
Source: `05-elimination.tex:184–229,943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination ContinuousLinearMap

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E : Endpoint source} {C : Segment X I E} {L : Layout C e r}
  {a order loss precision : ℕ} {scale sr ir K K' : ℝ} {powers : ℕ → ℕ}

/-- Read the inverse Jacobian and its actual exogenous-record
norm at any source point of the given local inverse. -/
theorem inverse_record_image_tangent
    (B : PowerInverse (L.square a) (L.anchor a) scale sr ir K order loss powers K') (one : 1 ≤ order)
    {z : Space (X.n+e)} (domain : z ∈ L.domain a) (inside : z ∈ ball (L.anchor a) sr)
    (image : L.square a z ∈ ball (L.square a (L.anchor a)) ir)
    (record : ‖L.inverseRecords a B.inverse (L.square a z)‖ ≤ K' * scale^precision) :
    (fderiv ℝ (L.square a) z).IsInvertible ∧
      ‖(fderiv ℝ (L.square a) z).inverse‖ ≤ K' * (scale^(powers 1))⁻¹ ∧
      ‖fderiv ℝ (L.output a) z ∘L ((fderiv ℝ (L.square a) z).inverse ∘L
        ((appendCoordinates X.n e).toContinuousLinearEquiv.toContinuousLinearMap ∘L inr ℝ (Space X.n) (Space e)))‖ ≤
        K' * scale^precision := by
  have back := B.left_inverse z inside image
  have squareDiff : DifferentiableAt ℝ (L.square a) (B.inverse (L.square a z)) := by
    rw [back]
    exact L.square_differentiable domain
  have outputDiff : DifferentiableAt ℝ (L.output a) (B.inverse (L.square a z)) := by
    rw [back]
    exact L.output_differentiable domain
  obtain ⟨_,inv,eq⟩ := L.inverse_square_derivative B one image squareDiff
  have recEq := L.inverseRecords_eq B one image squareDiff outputDiff
  rw [back] at inv eq recEq
  refine ⟨inv,?_,?_⟩
  · rw [eq,← norm_iteratedFDeriv_one]
    exact B.derivative_bound 1 le_rfl one _ image
  · rw [recEq] at record
    exact record

#print axioms inverse_record_image_tangent

end Hilbert16.CleanRoom.Layout
