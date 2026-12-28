import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CanonicalRoom
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.Readiness
/-! # Readiness with the finite Taylor order used for interpolation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Pay the identifying order, retain at least the first jets, and pay the
additional Taylor orders before choosing the family.
Source: 04-calculus.tex:223–231,695–711,729–780. -/
def complexInterpolationReady {C : PacketCore Tag F n b} (D : PacketData C)
    (R Q : PacketRequest m n k b) : Prop :=
  complexSupplyReady D R Q ∧ max D.coherenceOrder 1 + 2 ≤ Q.taylorOrder

/-- Finite request preparation supplies the Taylor floor as well as the
retained angular controls. Source: 04-calculus.tex:223–231,695–711. -/
theorem complexInterpolationReady_exists {C : PacketCore Tag F n b} (D : PacketData C)
    (R : PacketRequest m n k b) : ∃ Q, complexInterpolationReady D R Q := by
  obtain ⟨Q, hQ, _, htaylor, _⟩ :=
    complexSupplyReady_inside_room D R R.ordinary (max D.coherenceOrder 1)
  exact ⟨Q, hQ, htaylor⟩

/-- Further finite refinement retains the already paid Taylor floor.
Source: 03-separation.tex:91–112; 04-calculus.tex:227–231. -/
theorem complexInterpolationReady_enlarge {C : PacketCore Tag F n b} (D : PacketData C)
    (R Q Q' : PacketRequest m n k b) (h : complexInterpolationReady D R Q)
    (href : Q.Refines Q') (hjoins : Q'.retainedJoins = Q.retainedJoins)
    (hbuffers : ∀ p ∈ Q.angularBufferPowers, p ∈ Q'.angularBufferPowers)
    (hsafe : Q'.safeIntervalLength ≤ Q.safeIntervalLength)
    (hcollar : Q.collarWindowConstant ≤ Q'.collarWindowConstant) :
    complexInterpolationReady D R Q' := by
  exact ⟨complexSupplyReady_enlarge D R Q Q' h.1 href hjoins hbuffers hsafe hcollar,
    h.2.trans href.2.2.2.2.2.2.2.2.2.1⟩

/-- Every ready input plan has enough Taylor order for its identifying jets.
Source: 04-calculus.tex:695–711. -/
theorem complexInterpolationReady_taylor {C : PacketCore Tag F n b} (D : PacketData C)
    (R Q : PacketRequest m n k b) (h : complexInterpolationReady D R Q) :
    D.coherenceOrder + 2 ≤ (D.plan Q).working.taylorOrder :=
  (Nat.add_le_add_right (Nat.le_max_left _ _) 2).trans
    (h.2.trans (D.plan Q).refines.2.2.2.2.2.2.2.2.2.1)

/-- The fixed readiness floor pays for first-jet retention even when the
identifying order is zero. Source: 04-calculus.tex:695–713,729–780. -/
theorem complexInterpolationReady_retained_taylor {C : PacketCore Tag F n b}
    (D : PacketData C) (R Q : PacketRequest m n k b) (h : complexInterpolationReady D R Q) :
    max D.coherenceOrder 1 + 2 ≤ (D.plan Q).working.taylorOrder :=
  h.2.trans (D.plan Q).refines.2.2.2.2.2.2.2.2.2.1

end Hilbert16.InversePackets.DatumEstimates
