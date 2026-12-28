import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileCertificates
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileHistories
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.OrdinaryOrder
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.ScalarSlowJets
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The actual scalars of supplied profile histories can be represented at
one finite order without changing their domains or functions, retaining the
family's uniform real-jet and Taylor controls.
Source: 04-calculus.tex:34–42,46–77,746–784. -/
/- Use each stored scalar_controls and the accepted slow-jet helper to
repackage that same scalar at N with ordinaryTest_at_order_exists.
Keep all five returned domain/function/start/width identities.
For each M take the common guarded real and Taylor witnesses at .profile,
with equality rfl. Their max supplies the common positive constant; keep the
same real-jet modulus and transport the estimates along the exact identities. -/
theorem passiveStoredProfileScalars_at_order_exists
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q)
    (V₀ : PacketAvailability P.core P.data.plan)
    (stored : ℕ → PassiveProfileHistory P q r V₀)
    {forward : ℕ → ℝ}
    (realControls : PassiveStoredRealControls P q r V₀
      (fun a => .profile (stored a)) forward)
    (taylorControls : PassiveStoredTaylorControls P q r V₀
      (fun a => .profile (stored a)) forward) (N : ℕ) :
    ∃ scalar : ℕ → OrdinaryTest 1 (0 : Space 1) N,
      (∀ a, (scalar a).domain = (stored a).scalar.domain ∧
        (scalar a).value = (stored a).scalar.value ∧
        (scalar a).real_reference = (stored a).scalar.real_reference ∧
        (scalar a).start = (stored a).scalar.start ∧
        (scalar a).halfWidth = (stored a).scalar.halfWidth) ∧
      ScalarForwardRealControls scalar forward := by
  have hspec : ∀ a : ℕ, ∃ s : OrdinaryTest 1 (0 : Space 1) N,
      s.domain = (stored a).scalar.domain ∧
      s.value = (stored a).scalar.value ∧
      s.real_reference = (stored a).scalar.real_reference ∧
      s.start = (stored a).scalar.start ∧
      s.halfWidth = (stored a).scalar.halfWidth := by
    intro a
    obtain ⟨_, controls⟩ := (stored a).scalar_controls
    have hjets :=
      scalarForwardRealControls_slow_jets (fun _ : Unit => (stored a).scalar) controls ()
    exact ordinaryTest_at_order_exists (stored a).scalar N
      (fun j m hm _hle => hjets j m hm)
  let scalar : ℕ → OrdinaryTest 1 (0 : Space 1) N := fun a => (hspec a).choose
  have hident : ∀ a,
      (scalar a).domain = (stored a).scalar.domain ∧
      (scalar a).value = (stored a).scalar.value ∧
      (scalar a).real_reference = (stored a).scalar.real_reference ∧
      (scalar a).start = (stored a).scalar.start ∧
      (scalar a).halfWidth = (stored a).scalar.halfWidth :=
    fun a => (hspec a).choose_spec
  refine ⟨scalar, hident, ?_⟩
  intro M
  obtain ⟨C_real, mu, hC_real_pos, hreal_bound, hreal_small⟩ := realControls M
  obtain ⟨C_taylor, hC_taylor_pos, htaylor_bound⟩ := taylorControls M
  let C := max C_real C_taylor
  have hC_pos : 0 < C := lt_of_lt_of_le hC_real_pos (le_max_left C_real C_taylor)
  refine ⟨{
    constant := C
    constant_positive := hC_pos
    smallJets := mu
    real_jet_bound := fun i a ha u hu hf => by
      have hu_stored : (u : ℂ) ∈ (stored i).scalar.domain := by
        rw [← (hident i).1]
        exact hu
      have hbound := hreal_bound i (stored i) rfl a ha u hu_stored hf
      have href : (scalar i).real_reference = (stored i).scalar.real_reference :=
        (hident i).2.2.1
      rw [href]
      exact le_trans hbound (le_max_left C_real C_taylor)
    positive_jet_small := fun i a ha hle u hu hf => by
      have hu_stored : (u : ℂ) ∈ (stored i).scalar.domain := by
        rw [← (hident i).1]
        exact hu
      have hsmall := hreal_small i (stored i) rfl a ha hle u hu_stored hf
      have href : (scalar i).real_reference = (stored i).scalar.real_reference :=
        (hident i).2.2.1
      rw [href]
      exact hsmall
    comparison := fun i u v hz hf => by
      have hz_stored : (u : ℂ) + Complex.I * v ∈ (stored i).scalar.domain := by
        rw [← (hident i).1]
        exact hz
      have hcomp := htaylor_bound i (stored i) rfl u v hz_stored hf
      have hval : (scalar i).value = (stored i).scalar.value :=
        (hident i).2.1
      have href : (scalar i).real_reference = (stored i).scalar.real_reference :=
        (hident i).2.2.1
      rw [hval, href]
      refine le_trans hcomp ?_
      exact mul_le_mul_of_nonneg_right (le_max_right C_real C_taylor)
        (pow_nonneg (abs_nonneg v) (M + 1))
  }⟩

end Hilbert16.OrdinaryPacketPackages
