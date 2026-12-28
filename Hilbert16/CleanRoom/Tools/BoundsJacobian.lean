import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCenter
/-! # The inverse Jacobian of a member from its bounds, and a change of scale

The bounds of a member contain the inverse Jacobian bound at its anchors in
their inverse Jacobian power. An inverse power bound in one scale is one in a
second scale when the first is at least a constant times a power of the second.
Source: `05-elimination.tex:184–201,636–673,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source} {C : Segment X I E}

/-- An inverse power of a scale which is at least a constant times a power of a
second scale is at most a constant times the inverse power of the second. -/
theorem inv_pow_le_of_scale {c η ρ : ℝ} (hc : 0 < c) (hη : 0 < η) {q ℓ : ℕ} (le : c * η ^ q ≤ ρ) :
    (ρ ^ ℓ)⁻¹ ≤ (c ^ ℓ)⁻¹ * (η ^ (q * ℓ))⁻¹ := by
  have pos : 0 < c * η ^ q := mul_pos hc (pow_pos hη q)
  calc (ρ ^ ℓ)⁻¹ ≤ ((c * η ^ q) ^ ℓ)⁻¹ :=
        inv_anti₀ (pow_pos pos ℓ) (pow_le_pow_left₀ pos.le le ℓ)
    _ = (c ^ ℓ)⁻¹ * (η ^ (q * ℓ))⁻¹ := by
        rw [mul_pow, ← pow_mul, mul_inv]

namespace Layout

variable {L : Layout C e r}

/-- The bounds of a member give its inverse Jacobian bound at its anchors. -/
theorem Bounds.jacobianBound {ρ : ℕ → ℝ} {order : ℕ} {powers : Powers} {accuracy : Option ℕ}
    (h : L.Bounds ρ order powers accuracy) : L.JacobianBound id L.anchor ρ powers.inverseJacobian := by
  obtain ⟨_, _, _, K, _, _, _, hK, ev⟩ := h
  exact ⟨K, hK, ev.mono fun _ ha => ⟨ha.2.2.2.1, ha.2.2.2.2.1⟩⟩

/-- An inverse Jacobian bound in one scale is one in a second scale which the
first eventually dominates up to a constant and a power. -/
theorem JacobianBound.of_scale {time : ℕ → ℕ} {point : ℕ → Space (X.n + e)} {ρ η : ℕ → ℝ} {ℓ q : ℕ}
    (h : L.JacobianBound time point ρ ℓ) {c : ℝ} (hc : 0 < c)
    (le : ∀ᶠ i in atTop, 0 < η i ∧ c * η i ^ q ≤ ρ i) : L.JacobianBound time point η (q * ℓ) := by
  obtain ⟨K, hK, ev⟩ := h
  refine ⟨K * (c ^ ℓ)⁻¹, mul_pos hK (inv_pos.mpr (pow_pos hc ℓ)), ?_⟩
  filter_upwards [ev, le] with i hi hl
  refine ⟨hi.1, hi.2.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (inv_pow_le_of_scale hc hl.1 hl.2) hK.le

end Layout

#print axioms inv_pow_le_of_scale
#print axioms Layout.Bounds.jacobianBound
#print axioms Layout.JacobianBound.of_scale

end Hilbert16.CleanRoom
