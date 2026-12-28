import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
/-! # Scalar controls on a smaller retained domain -/

noncomputable section
namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

/- At each M choose the old control data. Copy its constant, positivity
and modulus. Rewrite the new global value and real reference to the old
ones; map each new-domain hypothesis through the supplied inclusion.
The finite selecting orders can differ because the functions agree
globally. Nothing is inferred about any newly chosen angular room. -/
/-- Restriction and a new finite selecting order retain the same controls.
Source: 03-separation.tex:91–112; 04-calculus.tex:34–77,746–784. -/
theorem scalarFullRealControls_restrict {ι : Type} {N M : ℕ}
    (scalar : ι → OrdinaryTest 1 (0 : Space 1) N)
    (later : ι → OrdinaryTest 1 (0 : Space 1) M)
    (controls : ScalarFullRealControls scalar)
    (value : ∀ i, (later i).value = (scalar i).value)
    (reference : ∀ i, (later i).real_reference = (scalar i).real_reference)
    (domain : ∀ i, (later i).domain ⊆ (scalar i).domain) :
    ScalarFullRealControls later := by
  intro order
  exact Nonempty.elim (controls order) fun control => ⟨{
    constant := control.constant
    constant_positive := control.constant_positive
    smallJets := control.smallJets
    real_jet_bound := fun i a ha u hu => by
      simpa only [reference i] using
        control.real_jet_bound i a ha u (domain i hu)
    positive_jet_small := fun i a ha hle u hu => by
      simpa only [reference i] using
        control.positive_jet_small i a ha hle u (domain i hu)
    comparison := fun i u v hz => by
      simpa only [value i, reference i] using
        control.comparison i u v (domain i hz)
  }⟩

theorem scalarForwardRealControls_restrict {ι : Type} {N M : ℕ}
    (scalar : ι → OrdinaryTest 1 (0 : Space 1) N)
    (later : ι → OrdinaryTest 1 (0 : Space 1) M)
    {forward : ι → ℝ} (controls : ScalarForwardRealControls scalar forward)
    (value : ∀ i, (later i).value = (scalar i).value)
    (reference : ∀ i, (later i).real_reference = (scalar i).real_reference)
    (domain : ∀ i, (later i).domain ⊆ (scalar i).domain) :
    ScalarForwardRealControls later forward := by
  intro order
  exact Nonempty.elim (controls order) fun control => ⟨{
    constant := control.constant
    constant_positive := control.constant_positive
    smallJets := control.smallJets
    real_jet_bound := fun i a ha u hu hf => by
      simpa only [reference i] using
        control.real_jet_bound i a ha u (domain i hu) hf
    positive_jet_small := fun i a ha hle u hu hf => by
      simpa only [reference i] using
        control.positive_jet_small i a ha hle u (domain i hu) hf
    comparison := fun i u v hz hf => by
      simpa only [value i, reference i] using
        control.comparison i u v (domain i hz) hf
  }⟩

end Hilbert16.OrdinaryPacketPackages
