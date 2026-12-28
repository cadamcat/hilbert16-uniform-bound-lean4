import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # Inverse estimates in the smaller transverse scale

When passing from a base width to its positive integer power,
shrink the image ball enough for the correction estimate to
land in the smaller source ball. The loss is fixed before the
accuracy of the center member is chosen.
Source: `05-elimination.tex:184–201,233–252,403–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

def Powers.smallerScale (p : Powers) : Powers :=
  {p with image := max p.image (p.inverseSource + p.inverseJacobian)}

namespace Layout

private theorem scale_cost {s w K : ℝ} (pos : 0 < s) (le : s ≤ w) (hK : 0 < K) (j : ℕ) :
    K * (w ^ j)⁻¹ ≤ K * (s ^ j)⁻¹ :=
  mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos pos j) (pow_le_pow_left₀ pos.le le j)) hK.le

theorem inverse_smaller {n k c a b : ℕ} {f : Space n → Space n} {x : Space n}
    {s w α β K : ℝ} {cost : ℕ → ℕ}
    (B : PowerInverse f x w (α * w ^ a) (β * w ^ b) K k c cost K)
    (pos : 0 < s) (le : s ≤ w) (small : s ≤ 1) (ha : 0 < α) (hb : 0 < β) (hK : 0 < K) :
    Nonempty (PowerInverse f x s (α * s ^ a) (min β (α / K) * s ^ max b (a + c))
      K k c cost K) := by
  have source : ball x (α * s ^ a) ⊆ ball x (α * w ^ a) :=
    ball_subset_ball (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos.le le a) ha.le)
  have image : ball (f x) (min β (α / K) * s ^ max b (a + c)) ⊆ ball (f x) (β * w ^ b) := by
    refine ball_subset_ball (mul_le_mul (min_le_left _ _) ?_ (by positivity) hb.le)
    exact (pow_le_pow_of_le_one pos.le small (le_max_left _ _)).trans (pow_le_pow_left₀ pos.le le b)
  refine ⟨⟨B.inverse, B.smooth.mono image, ?_, fun y hy => B.right_inverse y (image hy),
    fun z hz hy => B.left_inverse z (source hz) (image hy), B.injective.mono source,
    fun y hy => (B.correction y (image hy)).trans
      (mul_le_mul_of_nonneg_right (scale_cost pos le hK _) (norm_nonneg _)),
    fun j hj jk y hy => (B.derivative_bound j hj jk y (image hy)).trans (scale_cost pos le hK _)⟩⟩
  intro y hy
  have error : ‖y - f x‖ < α / K * s ^ (a + c) := by
    rw [← dist_eq_norm]
    exact (mem_ball.mp hy).trans_le (mul_le_mul (min_le_right _ _)
      (pow_le_pow_of_le_one pos.le small (le_max_right _ _)) (by positivity) (by positivity))
  rw [mem_ball, dist_eq_norm]
  calc
    _ ≤ K * (w ^ c)⁻¹ * ‖y - f x‖ := B.correction y (image hy)
    _ ≤ K * (s ^ c)⁻¹ * ‖y - f x‖ :=
      mul_le_mul_of_nonneg_right (scale_cost pos le hK _) (norm_nonneg _)
    _ < K * (s ^ c)⁻¹ * (α / K * s ^ (a + c)) := mul_lt_mul_of_pos_left error (by positivity)
    _ = α * s ^ a := by rw [pow_add]; field_simp

variable {T : Type} {m n k e r order : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} {L : Layout C e r} {p : Powers} {w s : ℕ → ℝ} {accuracy : Option ℕ}

theorem Bounds.smaller_scale (bounds : L.Bounds w order p accuracy)
    (units : ∀ᶠ i in atTop, 0 < s i ∧ s i ≤ w i ∧ s i ≤ 1) :
    L.Bounds s order p.smallerScale none := by
  obtain ⟨σ, α, β, K, hs, ha, hb, hK, ev⟩ := bounds
  refine ⟨σ, α, min β (α / K), K, hs, ha, by positivity, hK, ?_⟩
  filter_upwards [ev, units] with i hi hu
  obtain ⟨pos, le, small⟩ := hu
  obtain ⟨room, localRoom, jets, jac, cost, B, _⟩ := hi
  obtain ⟨D⟩ := inverse_smaller B pos le small ha hb hK
  have sub : ball (L.anchor i) (σ * s i ^ p.availableSource) ⊆
      ball (L.anchor i) (σ * w i ^ p.availableSource) :=
    ball_subset_ball (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos.le le _) hs.le)
  refine ⟨sub.trans room, ?_, ?_, jac, cost.trans (scale_cost pos le hK _), D, fun _ h => nomatch h⟩
  · exact (ball_subset_ball (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos.le le _) ha.le)).trans
      localRoom
  · intro y hy j hj jk
    obtain ⟨first, last⟩ := jets y (sub hy) j hj jk
    exact ⟨first.trans (scale_cost pos le hK _), last.trans (scale_cost pos le hK _)⟩

#print axioms inverse_smaller
#print axioms Bounds.smaller_scale

end Layout
end Hilbert16.CleanRoom
