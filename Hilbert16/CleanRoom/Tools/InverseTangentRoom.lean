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
import Hilbert16.CleanRoom.Tools.InverseRecordImageTangent
/-! # A source ball inside the given inverse image room

A power source ball can be fixed using the available source,
inverse source and image powers, together with the forward first
jet loss. On this ball the original inverse applies at every
actual square image, giving both the inverse Jacobian and its
prescribed record derivative bound. Source:
`05-elimination.tex:184–229,943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination ContinuousLinearMap

/-- The source radius needed to test the derivative of the actual
inverse at the image of every point in the ball. -/
def Powers.tangentSource (p : Powers) : ℕ :=
  max p.availableSource (max p.inverseSource (p.image + p.forward 1))

namespace Layout

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E : Endpoint source} {C : Segment X I E} {L : Layout C e r}
  {ρ : ℕ → ℝ} {order : ℕ} {p : Powers} {accuracy : Option ℕ}

/-- Move within a fixed power source ball and retain the actual
inverse and record-derivative estimates of the original layout. -/
theorem Bounds.inverse_tangent_room (bounds : L.Bounds ρ order p accuracy) (one : 1 ≤ order)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ i in atTop,
      ∀ z ∈ ball (L.anchor i) (c * ρ i^p.tangentSource),
        z ∈ L.domain i ∧ (fderiv ℝ (L.square i) z).IsInvertible ∧
          ‖(fderiv ℝ (L.square i) z).inverse‖ ≤ K * (ρ i^(p.inverseDerivative 1))⁻¹ ∧
          ‖fderiv ℝ (L.output i) z‖ ≤ K * (ρ i^(p.record 1))⁻¹ ∧
          ∀ q, accuracy = some q →
            ‖fderiv ℝ (L.output i) z ∘L ((fderiv ℝ (L.square i) z).inverse ∘L
              ((appendCoordinates X.n e).toContinuousLinearEquiv.toContinuousLinearMap ∘L inr ℝ (Space X.n) (Space e)))‖ ≤ K * ρ i^q := by
  obtain ⟨c,d,b,K,hc,hd,hb,hK,ev⟩ := bounds
  let β := min c (min d (b/K))
  refine ⟨β,K,lt_min hc (lt_min hd (div_pos hb hK)),hK,?_⟩
  filter_upwards [ev,unit] with i hi hu z hz
  obtain ⟨room,src,forward,_,_,B,record⟩ := hi
  let w := ρ i
  let a := L.anchor i
  have hβ : 0 < β := lt_min hc (lt_min hd (div_pos hb hK))
  have sub (a₀ : ℝ) (pow : ℕ) (coef : β ≤ a₀) (positive : 0 ≤ a₀) (le : pow ≤ p.tangentSource) :
      ball a (β*w^p.tangentSource) ⊆ ball a (a₀*w^pow) :=
    ball_subset_ball (mul_le_mul coef (pow_le_pow_of_le_one hu.1.le hu.2 le) (pow_nonneg hu.1.le _) positive)
  have srcMem := sub d p.inverseSource ((min_le_right _ _).trans (min_le_left _ _)) hd.le
    ((le_max_left _ _).trans (le_max_right _ _)) hz
  have forwardMem := sub c p.availableSource (min_le_left _ _) hc.le (le_max_left _ _) hz
  have dom := room forwardMem
  have move := (convex_ball a (c*w^p.availableSource)).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => L.square_differentiable (room hx)) (fun x hx => by
      rw [← norm_iteratedFDeriv_one]
      exact (forward x hx 1 le_rfl (by omega)).1)
    (mem_ball_self (mul_pos hc (pow_pos hu.1 _))) forwardMem
  have budget := sub (b/K) (p.image+p.forward 1) ((min_le_right _ _).trans (min_le_right _ _)) (div_nonneg hb.le hK.le)
    ((le_max_right _ _).trans (le_max_right _ _)) hz
  have image : L.square i z ∈ ball (L.square i a) (b*w^p.image) := by
    rw [mem_ball,dist_eq_norm]
    have bound : ‖z-a‖ < (b/K)*w^(p.image+p.forward 1) := by rwa [← dist_eq_norm]
    calc
      _ ≤ K*(w^p.forward 1)⁻¹ * ‖z-a‖ := move
      _ < K*(w^p.forward 1)⁻¹ * ((b/K)*w^(p.image+p.forward 1)) :=
        mul_lt_mul_of_pos_left bound (mul_pos hK (inv_pos.mpr (pow_pos hu.1 _)))
      _ = _ := by rw [pow_add]; field_simp [ne_of_gt hK,ne_of_gt (show 0<w from hu.1)]
  have back := B.left_inverse z srcMem image
  have sd : DifferentiableAt ℝ (L.square i) (B.inverse (L.square i z)) := by
    rw [back]
    exact L.square_differentiable dom
  have od : DifferentiableAt ℝ (L.output i) (B.inverse (L.square i z)) := by
    rw [back]
    exact L.output_differentiable dom
  obtain ⟨_,invertible,derivative⟩ := L.inverse_square_derivative B one image sd
  have recEq := L.inverseRecords_eq B one image sd od
  rw [back] at invertible derivative recEq
  refine ⟨dom,invertible,?_,?_,?_⟩
  · rw [derivative,← norm_iteratedFDeriv_one]
    exact B.derivative_bound 1 le_rfl one _ image
  · rw [← norm_iteratedFDeriv_one]
    exact (forward z forwardMem 1 le_rfl (by omega)).2
  · intro q equal
    have bound := record q equal _ image
    rw [recEq] at bound
    exact bound

#print axioms Bounds.inverse_tangent_room

end Layout
end Hilbert16.CleanRoom
