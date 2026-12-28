import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Plans
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialRoomControls
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialStripData
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileHistories
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
/-! # Synchronized certificates for retained passive histories -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A base family transport together with exact anchor synchronization.
Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:46–77,704–790. -/
def PassiveStoredCertified (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q)
    (V₀ : PacketAvailability P.core P.data.plan)
    (V : PacketAvailability (passiveCore P q r) (passivePlan P r))
    (e : PassiveStoredHistory P q r V₀ ≃ V.History)
    (U₀ : UniformForwardAnchorProduction P.core P.data.plan V₀)
    (R : PacketRequest m (n + q) k (Fin.append b r))
    (S : SelectedHistoryFamily V U₀.rateConstant R) : Prop :=
  U₀.TransportCertificate (V' := V) (fun h => (e.symm h).old) U₀.rateConstant
    (fun Q => U₀.growthBound (passivePushRequest r Q)) R S ∧
  ∀ a : ℕ, (e.symm (S.history a)).anchor =
    ((V₀.state (e.symm (S.history a)).old).family.test ()).workingAnchor

end Hilbert16.OrdinaryPacketPackages

namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Uniform retained controls concern the actual scalar of every profile member,
including families whose selecting scalar orders differ. -/
def PassiveStoredRealControls (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q)
    (V₀ : PacketAvailability P.core P.data.plan)
    (history : ℕ → PassiveStoredHistory P q r V₀) (forward : ℕ → ℝ) : Prop :=
  ∀ M : ℕ, ∃ (C : ℝ) (mu : VanishingModulus), 0 < C ∧
    (∀ a (h : PassiveProfileHistory P q r V₀), history a = .profile h →
      ∀ j, j ≤ M → ∀ u : ℝ, (u : ℂ) ∈ h.scalar.domain → forward a ≤ u →
        ‖realJet j (fun v => (h.scalar.real_reference v 0 : ℂ)) u‖ ≤ C) ∧
    (∀ a (h : PassiveProfileHistory P q r V₀), history a = .profile h →
      ∀ j, 0 < j → j ≤ M → ∀ u : ℝ, (u : ℂ) ∈ h.scalar.domain → forward a ≤ u →
        ‖realJet j (fun v => (h.scalar.real_reference v 0 : ℂ)) u‖ ≤ mu.value u)

/-- Targets are fixed before later finite controls. -/
def PassiveStoredTargetBound (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q)
    (V₀ : PacketAvailability P.core P.data.plan)
    (history : ℕ → PassiveStoredHistory P q r V₀) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ a (h : PassiveProfileHistory P q r V₀),
    history a = .profile h → ‖h.target - Fin.append b r‖ ≤ K

/-- Common Taylor errors on the forward parts of the scalar domains. -/
def PassiveStoredTaylorControls (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q)
    (V₀ : PacketAvailability P.core P.data.plan)
    (history : ℕ → PassiveStoredHistory P q r V₀) (forward : ℕ → ℝ) : Prop :=
  ∀ M : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ a (h : PassiveProfileHistory P q r V₀), history a = .profile h →
      ∀ (u v : ℝ), (u : ℂ) + Complex.I * v ∈ h.scalar.domain → forward a ≤ u →
        ‖h.scalar.value ((u : ℂ) + Complex.I * v) 0 -
            realTaylor M (fun w => (h.scalar.real_reference w 0 : ℂ)) u v‖ ≤
          C * |v| ^ (M + 1)

/-- Coverage is supplied by the producer of the chosen rooms. -/
def PassiveStoredRoomInScalarDomain (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q)
    (V₀ : PacketAvailability P.core P.data.plan)
    (history : ℕ → PassiveStoredHistory P q r V₀)
    (region : ℕ → Bool → Fin m → Set ℂ) : Prop :=
  ∀ a (h : PassiveProfileHistory P q r V₀), history a = .profile h →
    ∀ sign band z, z ∈ region a sign band → z ∈ h.scalar.domain

/-- The chosen scalar strips and one derivative bound concern the current rooms. -/
def PassiveStoredInitialRoomControls (P : RealPacketField Tag F n b)
    (q : ℕ) (r : Space q) (V₀ : PacketAvailability P.core P.data.plan)
    (history : ℕ → PassiveStoredHistory P q r V₀)
    (region : ℕ → Bool → Fin m → Set ℂ) (commonStart : ℕ → ℝ) : Prop :=
  (∀ a (h : PassiveProfileHistory P q r V₀), history a = .profile h →
    PassiveInitialScalarStripData (fun _ : Unit => h.scalar)
      (fun _ sign j => region a sign j) (fun _ => commonStart a)) ∧
  ∃ D : ℝ, ∀ a (h : PassiveProfileHistory P q r V₀), history a = .profile h →
    ∀ sign j z, z ∈ region a sign j → ‖deriv h.scalar.value z‖ ≤ D

/-- Candidate local certificate; this is a design proposition, not an
existence theorem or a replacement of the global transport certificate. -/
def PassiveStoredControlledCertified (P : RealPacketField Tag F n b)
    (q : ℕ) (r : Space q) (V₀ : PacketAvailability P.core P.data.plan)
    (V : PacketAvailability (passiveCore P q r) (passivePlan P r))
    (e : PassiveStoredHistory P q r V₀ ≃ V.History)
    (U₀ : UniformForwardAnchorProduction P.core P.data.plan V₀)
    (R : PacketRequest m (n + q) k (Fin.append b r))
    (S : SelectedHistoryFamily V U₀.rateConstant R) : Prop :=
  PassiveStoredCertified P q r V₀ V e U₀ R S ∧
  PassiveStoredRealControls P q r V₀ (fun a => e.symm (S.history a))
    (fun a => (S.family.test a).geometry.commonStart) ∧
  PassiveStoredTargetBound P q r V₀ (fun a => e.symm (S.history a)) ∧
  PassiveStoredTaylorControls P q r V₀ (fun a => e.symm (S.history a))
    (fun a => (S.family.test a).geometry.commonStart) ∧
  PassiveStoredRoomInScalarDomain P q r V₀ (fun a => e.symm (S.history a))
    (fun a sign j => ((S.family.test a).geometry.room sign j).domain) ∧
  PassiveStoredInitialRoomControls P q r V₀ (fun a => e.symm (S.history a))
    (fun a sign j => ((S.family.test a).geometry.room sign j).domain)
    (fun a => (S.family.test a).geometry.commonStart)

end Hilbert16.OrdinaryPacketPackages
