import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.Request
/-! # Request readiness preserved by enlargement -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A ready request includes the identifying jets and retains the requested
angular controls. Source: 04-calculus.tex:223–229. -/
def complexSupplyReady {C : PacketCore Tag F n b} (D : PacketData C)
    (R Q : PacketRequest m n k b) : Prop :=
  R.Refines Q ∧ Q.retainedJoins = R.retainedJoins ∧
    (∀ p ∈ R.angularBufferPowers, p ∈ Q.angularBufferPowers) ∧
    Q.safeIntervalLength ≤ R.safeIntervalLength ∧
    R.collarWindowConstant ≤ Q.collarWindowConstant ∧ D.coherenceOrder ≤ Q.jetOrder

/-- Raising the identifying jet order produces a ready request before any
family is chosen. Source: 04-calculus.tex:223–229. -/
theorem complexSupplyReady_exists {C : PacketCore Tag F n b} (D : PacketData C)
    (R : PacketRequest m n k b) : ∃ Q, complexSupplyReady D R Q := by
  refine ⟨complexSupplyPreparation D R, ?_, rfl, fun _ hp => hp, le_rfl, le_rfl,
    Nat.le_max_right _ _⟩
  exact ⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl,
    fun _ => le_rfl, fun _ h => h, subset_rfl, Nat.le_max_left _ _,
    le_rfl, le_rfl, subset_rfl, subset_rfl, fun _ h => h⟩

/-- Enlarging finite requests while retaining angular controls preserves
readiness. Source: 03-separation.tex:92–95; 04-calculus.tex:227–229. -/
theorem complexSupplyReady_enlarge {C : PacketCore Tag F n b} (D : PacketData C)
    (R Q Q' : PacketRequest m n k b) (h : complexSupplyReady D R Q)
    (href : Q.Refines Q') (hjoins : Q'.retainedJoins = Q.retainedJoins)
    (hbuffers : ∀ p ∈ Q.angularBufferPowers, p ∈ Q'.angularBufferPowers)
    (hsafe : Q'.safeIntervalLength ≤ Q.safeIntervalLength)
    (hcollar : Q.collarWindowConstant ≤ Q'.collarWindowConstant) :
    complexSupplyReady D R Q' := by
  rcases h with ⟨hR, hj, hb, hs, hc, ho⟩
  exact ⟨hR.trans href,
    hjoins.trans hj, fun p hp => hbuffers p (hb p hp), hsafe.trans hs,
    hc.trans hcollar, ho.trans href.2.2.2.2.2.2.2.2.1⟩

/-- The plan of every ready request has all six finite controls required for
complex continuation. Source: 04-calculus.tex:34–77,223–241. -/
theorem complexSupplyReady_spec {C : PacketCore Tag F n b} (D : PacketData C)
    (R Q : PacketRequest m n k b) (h : complexSupplyReady D R Q) :
    R.Refines (D.plan Q).working ∧
    (D.plan Q).working.retainedJoins = R.retainedJoins ∧
    (∀ p ∈ R.angularBufferPowers, p ∈ (D.plan Q).working.angularBufferPowers) ∧
    (D.plan Q).working.safeIntervalLength ≤ R.safeIntervalLength ∧
    R.collarWindowConstant ≤ (D.plan Q).working.collarWindowConstant ∧
    D.coherenceOrder ≤ (D.plan Q).working.jetOrder := by
  rcases h with ⟨hR, hj, hb, hs, hc, ho⟩
  exact ⟨hR.trans (D.plan Q).refines,
    (D.availability.initial_joins Q).trans hj,
    fun p hp => (D.plan Q).buffer_requests p (hb p hp),
    (D.plan Q).safe_interval.trans hs, hc.trans (D.plan Q).collar_window,
    ho.trans (D.plan Q).refines.2.2.2.2.2.2.2.2.1⟩

end Hilbert16.InversePackets.DatumEstimates
