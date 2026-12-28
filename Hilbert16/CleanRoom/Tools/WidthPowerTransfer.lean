import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # Power conditioning at a smaller controlling width -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- Transfer the source and derivative powers to a width whose fixed
power is bounded by the previous width. The image exponent includes
an additional loss for the smaller inverse source ball. -/
def Powers.weakenWidth (p : Powers) (N : ℕ) : Powers where
  availableSource := N * p.availableSource
  inverseJacobian := N * p.inverseJacobian
  forward j := N * p.forward j
  record j := N * p.record j
  inverseSource := N * p.inverseSource
  image := N * (p.image + p.inverseSource + p.inverseJacobian)
  inverseDerivative j := N * p.inverseDerivative j

private theorem width_pow_le {η ρ : ℝ} {N : ℕ} (pη : 0 < η) (h : η^N ≤ ρ) (j : ℕ) :
    η^(N*j) ≤ ρ^j := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_pos pη N).le h j

private theorem width_inv_pow_le {η ρ : ℝ} {N : ℕ} (pη : 0 < η) (pρ : 0 < ρ)
    (h : η^N ≤ ρ) (j : ℕ) : (ρ^j)⁻¹ ≤ (η^(N*j))⁻¹ :=
  (inv_le_inv₀ (pow_pos pρ j) (pow_pos pη _)).mpr (width_pow_le pη h j)

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E : Endpoint source} {C : Segment X I E}

namespace Layout

variable {L : Layout C e r} {ρ η : ℕ → ℝ} {order N : ℕ} {p : Powers}

/-- Forward estimates at a transported prefix survive a decrease of
the controlling width by a fixed power. -/
theorem forwardAt.weakenWidth {time : ℕ → ℕ} {point : ℕ → Space (X.n+e)}
    (h : L.forwardAt time point ρ order p)
    (floor : ∀ᶠ a in atTop, 0 < η a ∧ 0 < ρ a ∧ η a^N ≤ ρ a) :
    L.forwardAt time point η order (p.weakenWidth N) := by
  obtain ⟨c,K,hc,hK,near⟩ := h
  refine ⟨c,K,hc,hK,?_⟩
  filter_upwards [near,floor] with a ha hp
  obtain ⟨pη,pρ,le⟩ := hp
  have sub : ball (point a) (c * η a ^ (N*p.availableSource)) ⊆
      ball (point a) (c * ρ a ^ p.availableSource) :=
    ball_subset_ball (mul_le_mul_of_nonneg_left (width_pow_le pη le _) hc.le)
  refine ⟨sub.trans ha.1,?_⟩
  intro y hy j hj horder
  obtain ⟨left,right⟩ := ha.2 y (sub hy) j hj horder
  exact ⟨left.trans (mul_le_mul_of_nonneg_left (width_inv_pow_le pη pρ le _) hK.le),
    right.trans (mul_le_mul_of_nonneg_left (width_inv_pow_le pη pρ le _) hK.le)⟩

/-- The inverse on the previous image ball can be restricted to a
smaller image ball. Its correction bound places that image inside the
smaller source ball, including all inverse derivative estimates. -/
theorem Bounds.weakenWidthWithAccuracy {oldAccuracy newAccuracy : Option ℕ}
    (h : L.Bounds ρ order p oldAccuracy)
    (floor : ∀ᶠ a in atTop, 0 < η a ∧ η a ≤ 1 ∧ 0 < ρ a ∧ η a^N ≤ ρ a)
    (recordCost : ∀ᶠ a in atTop, ∀ q, newAccuracy = some q →
      ∃ q', oldAccuracy = some q' ∧ ρ a^q' ≤ η a^q) :
    L.Bounds η order (p.weakenWidth N) newAccuracy := by
  obtain ⟨c,a₀,a₁,K,hc,h₀,h₁,hK,near⟩ := h
  let a₁' := min a₁ (a₀/K)
  have h₁' : 0 < a₁' := lt_min h₁ (div_pos h₀ hK)
  have budget : K * a₁' ≤ a₀ := by
    have le := (min_le_right a₁ (a₀/K))
    exact (by rw [mul_comm]; exact (le_div_iff₀ hK).mp le)
  refine ⟨c,a₀,a₁',K,hc,h₀,h₁',hK,?_⟩
  filter_upwards [near,floor,recordCost] with a ha hp hrecord
  obtain ⟨pη,sη,pρ,le⟩ := hp
  let z := L.anchor a
  let f := L.square a
  let sr := a₀ * η a^(N*p.inverseSource)
  let ir := a₁' * η a^(N*(p.image+p.inverseSource+p.inverseJacobian))
  have domainSub : ball z (c * η a^(N*p.availableSource)) ⊆
      ball z (c * ρ a ^ p.availableSource) :=
    ball_subset_ball (mul_le_mul_of_nonneg_left (width_pow_le pη le _) hc.le)
  have sourceSub : ball z sr ⊆ ball z (a₀ * ρ a ^ p.inverseSource) :=
    ball_subset_ball (mul_le_mul_of_nonneg_left (width_pow_le pη le _) h₀.le)
  have imageSub : ball (f z) ir ⊆ ball (f z) (a₁ * ρ a ^ p.image) := by
    apply ball_subset_ball
    apply mul_le_mul (min_le_left _ _) _ (pow_nonneg pη.le _) h₁.le
    exact (pow_le_pow_of_le_one pη.le sη (Nat.mul_le_mul_left N (by omega : p.image ≤ p.image+p.inverseSource+p.inverseJacobian))).trans
      (width_pow_le pη le _)
  obtain ⟨dom,src,forward,inv,loss,B,oldRecord⟩ := ha
  refine ⟨domainSub.trans dom,sourceSub.trans src,?_,inv,
    loss.trans (mul_le_mul_of_nonneg_left (width_inv_pow_le pη pρ le _) hK.le),?_⟩
  · intro y hy j hj horder
    obtain ⟨left,right⟩ := forward y (domainSub hy) j hj horder
    exact ⟨left.trans (mul_le_mul_of_nonneg_left (width_inv_pow_le pη pρ le _) hK.le),
      right.trans (mul_le_mul_of_nonneg_left (width_inv_pow_le pη pρ le _) hK.le)⟩
  let B' : PowerInverse f z (η a) sr ir K order (N*p.inverseJacobian) (fun j => N*p.inverseDerivative j) K := {
    inverse := B.inverse
    smooth := B.smooth.mono imageSub
    maps_to := by
      intro y hy
      have old := B.correction y (imageSub hy)
      rw [mem_ball,dist_eq_norm]
      have hn : ‖y-f z‖ < ir := by simpa only [mem_ball,dist_eq_norm] using hy
      have osc : 0 < K * (η a ^ (N*p.inverseJacobian))⁻¹ :=
        mul_pos hK (inv_pos.mpr (pow_pos pη _))
      calc
        ‖B.inverse y-z‖ ≤ K * (ρ a ^ p.inverseJacobian)⁻¹ * ‖y-f z‖ := old
        _ ≤ K * (η a^(N*p.inverseJacobian))⁻¹ * ‖y-f z‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (width_inv_pow_le pη pρ le _) hK.le) (norm_nonneg _)
        _ < K * (η a^(N*p.inverseJacobian))⁻¹ * ir := mul_lt_mul_of_pos_left hn osc
        _ = (K*a₁') * η a^(N*p.inverseSource) * η a^(N*p.image) := by
          dsimp [ir]
          rw [Nat.mul_add,Nat.mul_add,pow_add,pow_add]
          have nz := (pow_pos pη (N*p.inverseJacobian)).ne'
          field_simp
          <;> ring
        _ ≤ sr := by
          have cost := mul_le_mul_of_nonneg_right budget (pow_nonneg pη.le (N*p.inverseSource))
          exact (mul_le_of_le_one_right (mul_nonneg (mul_nonneg hK.le h₁'.le) (pow_nonneg pη.le _))
            (pow_le_one₀ pη.le sη)).trans cost
    right_inverse := fun y hy => B.right_inverse y (imageSub hy)
    left_inverse := fun x hx hy => B.left_inverse x (sourceSub hx) (imageSub hy)
    injective := B.injective.mono sourceSub
    correction := by
      intro y hy
      exact (B.correction y (imageSub hy)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (width_inv_pow_le pη pρ le _) hK.le) (norm_nonneg _))
    derivative_bound := by
      intro j hj horder y hy
      exact (B.derivative_bound j hj horder y (imageSub hy)).trans
        (mul_le_mul_of_nonneg_left (width_inv_pow_le pη pρ le _) hK.le) }
  refine ⟨B',fun q hq y hy => ?_⟩
  obtain ⟨q',hq',power⟩ := hrecord q hq
  change ‖L.inverseRecords a B.inverse y‖ ≤ K * η a^q
  exact (oldRecord q' hq' y (imageSub hy)).trans (mul_le_mul_of_nonneg_left power hK.le)

/-- The same change of scale when no inverse-record accuracy is
requested. -/
theorem Bounds.weakenWidth (h : L.Bounds ρ order p none)
    (floor : ∀ᶠ a in atTop, 0 < η a ∧ η a ≤ 1 ∧ 0 < ρ a ∧ η a^N ≤ ρ a) :
    L.Bounds η order (p.weakenWidth N) none :=
  h.weakenWidthWithAccuracy floor (Eventually.of_forall fun _ _ absurd => nomatch absurd)

end Layout

#print axioms Layout.forwardAt.weakenWidth
#print axioms Layout.Bounds.weakenWidthWithAccuracy
#print axioms Layout.Bounds.weakenWidth

end Hilbert16.CleanRoom
