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
/-! # Choosing a smaller source neighborhood for a power inverse

Keep the same inverse. Decreasing the image radius by the power lost
in the correction estimate puts its values inside the smaller source
ball. The new exponents depend only on the prescribed powers.
Source: `05-elimination.tex:184–220,495–506,653–668`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Require a common source power and leave a strict margin for
the inverse source ball. -/
def Powers.shrink (p : Powers) (a : ℕ) : Powers :=
  let s := max p.inverseSource (a + 1)
  { p with availableSource := a, inverseSource := s, image := max p.image (s + p.inverseJacobian) }

theorem Powers.shrink_margin (p : Powers) (a : ℕ) : a < (p.shrink a).inverseSource :=
  Nat.lt_of_succ_le (le_max_right p.inverseSource (a + 1))

namespace Layout

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} {L : Layout C e r}
  {time : ℕ → ℕ} {z : ℕ → Space (X.n + e)} {ρ : ℕ → ℝ}
  {order a : ℕ} {p : Powers} {accuracy : Option ℕ}

theorem boundsAt_shrink (h : L.boundsAt time z ρ order p accuracy)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) (le : p.availableSource ≤ a) :
    L.boundsAt time z ρ order (p.shrink a) accuracy := by
  obtain ⟨c, d, b, K, hc, hd, hb, hK, ev⟩ := h
  let b' := min b (d / K)
  have hb' : 0 < b' := lt_min hb (div_pos hd hK)
  refine ⟨c, d, b', K, hc, hd, hb', hK, ?_⟩
  filter_upwards [ev, unit] with i hi hu
  obtain ⟨room, invRoom, forward, reg, norm, B, recs⟩ := hi
  let w := ρ i
  let s := max p.inverseSource (a + 1)
  let t := max p.image (s + p.inverseJacobian)
  let f := L.square (time i)
  have monotone {u v : ℕ} (h : u ≤ v) : w ^ v ≤ w ^ u :=
    pow_le_pow_of_le_one hu.1.le hu.2 h
  have source : ball (z i) (d * w ^ s) ⊆ ball (z i) (d * w ^ p.inverseSource) :=
    ball_subset_ball (mul_le_mul_of_nonneg_left (monotone (le_max_left _ _)) hd.le)
  have image : ball (f (z i)) (b' * w ^ t) ⊆ ball (f (z i)) (b * w ^ p.image) :=
    ball_subset_ball (mul_le_mul (min_le_left _ _) (monotone (le_max_left _ _))
      (pow_nonneg hu.1.le _) hb.le)
  have maps (y : Space (X.n + e)) (hy : y ∈ ball (f (z i)) (b' * w ^ t)) :
      B.inverse y ∈ ball (z i) (d * w ^ s) := by
    have dpos : 0 < w ^ p.inverseJacobian := pow_pos hu.1 _
    have gain : b' * K ≤ d := (le_div_iff₀ hK).mp (min_le_right _ _)
    have dy : ‖y - f (z i)‖ < b' * w ^ t := by rw [← dist_eq_norm]; exact hy
    rw [mem_ball, dist_eq_norm]
    calc ‖B.inverse y - z i‖
        ≤ K * (w ^ p.inverseJacobian)⁻¹ * ‖y - f (z i)‖ := B.correction y (image hy)
      _ < K * (w ^ p.inverseJacobian)⁻¹ * (b' * w ^ t) :=
        mul_lt_mul_of_pos_left dy (mul_pos hK (inv_pos.mpr dpos))
      _ ≤ K * (w ^ p.inverseJacobian)⁻¹ * (b' * w ^ (s + p.inverseJacobian)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (monotone (le_max_right _ _)) hb'.le)
          (mul_pos hK (inv_pos.mpr dpos)).le
      _ = b' * K * w ^ s := by rw [pow_add]; field_simp
      _ ≤ d * w ^ s := mul_le_mul_of_nonneg_right gain (pow_nonneg hu.1.le _)
  let smaller : PowerInverse f (z i) w (d * w ^ s) (b' * w ^ t) K order
      p.inverseJacobian p.inverseDerivative K := {
    inverse := B.inverse
    smooth := B.smooth.mono image
    maps_to := maps
    right_inverse := fun y hy => B.right_inverse y (image hy)
    left_inverse := fun x hx hfx => B.left_inverse x (source hx) (image hfx)
    injective := B.injective.mono source
    correction := fun y hy => B.correction y (image hy)
    derivative_bound := fun j lo high y hy => B.derivative_bound j lo high y (image hy) }
  have cut : ball (z i) (c * w ^ a) ⊆ ball (z i) (c * w ^ p.availableSource) :=
    ball_subset_ball (mul_le_mul_of_nonneg_left (monotone le) hc.le)
  exact ⟨cut.trans room, source.trans invRoom, fun y hy => forward y (cut hy), reg, norm,
    smaller, fun j eq y hy => recs j eq y (image hy)⟩

end Layout

#print axioms Powers.shrink_margin
#print axioms Layout.boundsAt_shrink

end Hilbert16.CleanRoom
