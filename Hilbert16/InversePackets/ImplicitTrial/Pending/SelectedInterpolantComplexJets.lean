import Mathlib.Analysis.Calculus.Deriv.Mul
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.ComplexPathJet
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Finite complex jets of selected scalar interpolants -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets

open Hilbert16.Blueprint

private theorem complexPathJet_const_mul (c : ℂ) (f : ℂ → ℂ) (a : ℕ) :
    complexPathJet a (fun w => c * f w) = fun w => c * complexPathJet a f w := by
  induction a generalizing f with
  | zero => rfl
  | succ a ih =>
    change complexPathJet a (deriv fun w => c * f w) = _
    rw [deriv_const_mul_field']
    rw [ih (deriv f)]
    rfl

/- Proof sketch. At order zero use the selected interpolant's value_bound.
At a positive order use derivative_bound and the family's amplitude_small.
Rewrite the domain using the selected interpolant's domain identity. Complex
iterated derivatives commute with multiplication by the fixed scalar. One
positive constant larger than both bounds works for every family member and
every requested order. -/
/-- A fixed scalar multiple of the actual selected interpolants has one
bound for all complex derivatives through a prescribed finite order on
every original room contained in their interpolation strips.
Source: 04-calculus.tex:751–786. -/
theorem selected_interpolant_profile_complex_jets
    {m : ℕ} {Q : OrdinaryInterpolationRequest 1 (0 : Space 1)}
    {S : OrdinaryInterpolationScheme Q} {ι : Type}
    (inputs : OrdinaryInterpolationFamilyInput S ι)
    (U : ControlledOrdinaryInterpolants inputs) (c : ℝ)
    (rooms : ι → Bool → Fin m → Set ℂ)
    (room_domain : ∀ i sign band, rooms i sign band ⊆ (U.selected i).test.domain)
    (K : ℕ) (order : K ≤ Q.derivativeOrder + 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ (a : ℕ), a ≤ K → ∀ i sign band z,
      z ∈ rooms i sign band →
        ‖complexPathJet a (fun w => (c : ℂ) * (U.selected i).test.value w 0) z‖ ≤ D := by
  let D : ℝ := 1 + ‖c‖ * S.constant * (1 + S.radius)
  refine ⟨D, ?_, ?_⟩
  · have hc : 0 ≤ ‖c‖ := norm_nonneg c
    have hC : 0 ≤ S.constant := le_of_lt S.constant_positive
    have hR : 0 ≤ S.radius := le_of_lt S.radius_positive
    have hr : 0 ≤ 1 + S.radius := by linarith
    have : 0 ≤ ‖c‖ * S.constant * (1 + S.radius) :=
      mul_nonneg (mul_nonneg hc hC) hr
    linarith
  · intro a ha i sign band z hz
    have hz_dom : z ∈ (U.selected i).test.domain := room_domain i sign band hz
    have hz_strip : z ∈ interpolationStrip Q.width := by
      rw [← (U.selected i).domain]
      exact hz_dom
    have hjet : complexPathJet a (fun w => (c : ℂ) * (U.selected i).test.value w 0) z =
        (c : ℂ) * complexPathJet a (fun w => (U.selected i).test.value w 0) z := by
      rw [complexPathJet_const_mul (c : ℂ) (fun w => (U.selected i).test.value w 0) a]
    rw [hjet, norm_mul, Complex.norm_real c]
    have hbound : ‖complexPathJet a (fun w => (U.selected i).test.value w 0) z‖ ≤
        S.constant * (1 + S.radius) := by
      rcases Nat.eq_zero_or_pos a with rfl | ha_pos
      · change ‖(U.selected i).test.value z 0‖ ≤ _
        have hval := (U.selected i).value_bound z hz_strip
        have hcoord := norm_le_pi_norm ((U.selected i).test.value z) 0
        have h1 : ‖(U.selected i).test.value z 0‖ ≤ S.constant := le_trans hcoord hval
        have hC : 0 ≤ S.constant := le_of_lt S.constant_positive
        have hR : 0 ≤ S.radius := le_of_lt S.radius_positive
        have hr : 0 ≤ S.constant * S.radius := mul_nonneg hC hR
        calc ‖(U.selected i).test.value z 0‖
          _ ≤ S.constant := h1
          _ ≤ S.constant + S.constant * S.radius := by linarith
          _ = S.constant * (1 + S.radius) := by ring
      · have ha_le : a ≤ Q.derivativeOrder + 1 := le_trans ha order
        have hder := (U.selected i).derivative_bound a ha_pos ha_le 0 z hz_strip
        have hampl := inputs.amplitude_small i
        have hC : 0 ≤ S.constant := le_of_lt S.constant_positive
        have h2 : ‖complexPathJet a (fun w => (U.selected i).test.value w 0) z‖ ≤
            S.constant * S.radius := by
          apply le_trans hder
          exact mul_le_mul_of_nonneg_left (le_of_lt hampl) hC
        calc ‖complexPathJet a (fun w => (U.selected i).test.value w 0) z‖
          _ ≤ S.constant * S.radius := h2
          _ ≤ S.constant + S.constant * S.radius := by linarith [S.constant_positive]
          _ = S.constant * (1 + S.radius) := by ring
    have hmul : ‖c‖ * ‖complexPathJet a (fun w => (U.selected i).test.value w 0) z‖ ≤
        ‖c‖ * (S.constant * (1 + S.radius)) :=
      mul_le_mul_of_nonneg_left hbound (norm_nonneg c)
    calc ‖c‖ * ‖complexPathJet a (fun w => (U.selected i).test.value w 0) z‖
      _ ≤ ‖c‖ * (S.constant * (1 + S.radius)) := hmul
      _ = ‖c‖ * S.constant * (1 + S.radius) := by ring
      _ ≤ 1 + ‖c‖ * S.constant * (1 + S.radius) := by linarith
      _ = D := rfl

end Hilbert16.InversePackets
