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
/-! # The common inverse image ball for record precision

A power bound on the inverse-record tangent on a power source
ball becomes the same bound on a fixed smaller image ball of the
actual local inverse. Only the image exponent needs to include
one further inverse-Jacobian loss. Source:
`05-elimination.tex:184–229,943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination ContinuousLinearMap

/-- The extra image power leaves every source and derivative
power of the common profile intact. -/
def Powers.recordImage (p : Powers) (source : ℕ) : Powers :=
  {p with image := max p.image (source + p.inverseJacobian)}

namespace Layout

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E : Endpoint source} {C : Segment X I E} {L : Layout C e r}
  {ρ : ℕ → ℝ} {order precision pw : ℕ} {p : Powers}

/-- The prescribed tangent estimate suffices for measured inverse
records on the smaller image ball, without changing the source
power profile of the calculation. -/
theorem Bounds.record_accuracy_from_source (bounds : L.Bounds ρ order p none) (one : 1 ≤ order)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (small : ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ i in atTop,
      ∀ z ∈ ball (L.anchor i) (c * ρ i^pw), z ∈ L.domain i ∧
        ‖fderiv ℝ (L.output i) z ∘L ((fderiv ℝ (L.square i) z).inverse ∘L
          ((appendCoordinates X.n e).toContinuousLinearEquiv.toContinuousLinearMap ∘L inr ℝ (Space X.n) (Space e)))‖ ≤
          K * ρ i^precision) :
    L.Bounds ρ order (p.recordImage pw) (some precision) := by
  obtain ⟨c,d,b,K,hc,hd,hb,hK,ev⟩ := bounds
  obtain ⟨c',H,hc',hH,receipts⟩ := small
  let β := min b (c'/K)
  let W := max K H
  have hβ : 0 < β := lt_min hb (div_pos hc' hK)
  have hW : 0 < W := hK.trans_le (le_max_left _ _)
  refine ⟨c,d,β,W,hc,hd,hβ,hW,?_⟩
  filter_upwards [ev,receipts,unit] with i hi hr hu
  obtain ⟨room,src,forward,inv,norm,B,_⟩ := hi
  let w := ρ i
  let f := L.square i
  let z := L.anchor i
  let exponent := max p.image (pw + p.inverseJacobian)
  let image := ball (f z) (β*w^exponent)
  have imageSub : image ⊆ ball (f z) (b*w^p.image) := by
    apply ball_subset_ball
    exact mul_le_mul (min_le_left _ _) (pow_le_pow_of_le_one hu.1.le hu.2 (le_max_left _ _))
      (pow_nonneg hu.1.le _) hb.le
  have gain : K*β ≤ c' := by
    rw [mul_comm]
    exact (le_div_iff₀ hK).mp (min_le_right _ _)
  have move (y : Space (X.n+e)) (hy : y ∈ image) : B.inverse y ∈ ball z (c'*w^pw) := by
    have bound : ‖y-f z‖ < β*w^exponent := by rwa [← dist_eq_norm]
    rw [mem_ball,dist_eq_norm]
    calc
      _ ≤ K*(w^p.inverseJacobian)⁻¹ * ‖y-f z‖ := B.correction y (imageSub hy)
      _ < K*(w^p.inverseJacobian)⁻¹ * (β*w^exponent) :=
        mul_lt_mul_of_pos_left bound (mul_pos hK (inv_pos.mpr (pow_pos hu.1 _)))
      _ ≤ K*(w^p.inverseJacobian)⁻¹ * (β*w^(pw+p.inverseJacobian)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hu.1.le hu.2 (le_max_right _ _)) hβ.le)
          (mul_nonneg hK.le (inv_nonneg.mpr (pow_nonneg hu.1.le _)))
      _ = K*β*w^pw := by rw [pow_add]; field_simp [ne_of_gt (show 0<w from hu.1)]
      _ ≤ _ := mul_le_mul_of_nonneg_right gain (pow_nonneg hu.1.le _)
  let B' : PowerInverse f z w (d*w^p.inverseSource) (β*w^exponent) W order p.inverseJacobian p.inverseDerivative W := {
    inverse := B.inverse
    smooth := B.smooth.mono imageSub
    maps_to := fun y hy => B.maps_to y (imageSub hy)
    right_inverse := fun y hy => B.right_inverse y (imageSub hy)
    left_inverse := fun x hx hy => B.left_inverse x hx (imageSub hy)
    injective := B.injective
    correction := fun y hy => (B.correction y (imageSub hy)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr (pow_nonneg hu.1.le _))) (norm_nonneg _))
    derivative_bound := fun j lo high y hy => (B.derivative_bound j lo high y (imageSub hy)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr (pow_nonneg hu.1.le _))) }
  refine ⟨room,src,?_,inv,norm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr (pow_nonneg hu.1.le _))),B',?_⟩
  · intro y hy j lo high
    obtain ⟨v,u⟩ := forward y hy j lo high
    exact ⟨v.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr (pow_nonneg hu.1.le _))),
      u.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr (pow_nonneg hu.1.le _)))⟩
  · intro q eq y hy
    have same := Option.some.inj eq
    subst q
    have ⟨dom,est⟩ := hr _ (move y hy)
    have read := L.inverseRecords_eq B one (imageSub hy) (L.square_differentiable dom) (L.output_differentiable dom)
    change ‖L.inverseRecords i B.inverse y‖ ≤ W*w^precision
    rw [read]
    exact est.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hu.1.le _))

#print axioms Bounds.record_accuracy_from_source

end Layout
end Hilbert16.CleanRoom
