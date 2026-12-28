import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
/-!
# Common controls of the narrowings of a proxy family (region-local, not frozen)

A proxy family of a coupled family narrows every member's angular geometry. The uniform chain
selects these narrowings as the collars of an earlier child (`UniformChildUpgrade.selected*`), so
it needs one error modulus, one geometry constant and common polylogarithmic and buffer powers for
the narrowed geometries of all members. The proxy construction gives them: the narrowing adds one
raw error to the member's geometry error, raises the buffer power to
`max bufferPower (polylogPower + 1)` and the constant to `max constant (max (4D) (4D·constant/ε_p))`
with one `D` for the family (Separation/InwardSideInstantiation.lean `exists_inward_side_narrowing`,
Separation/InwardRoomWidths.lean `exists_inwardRoom_width_bounds`). The record `CoupledProxyFamily`
does not keep them, so the uniform chain asks for them separately.
Source: 03-separation.tex:321–433,1336–1427 (1358–1360: common sufficiently vertical collars).
-/

noncomputable section

namespace Hilbert16.Separation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The narrowed geometries of a proxy family have one error modulus from the prescribed backstep
before each working anchor on, one geometry constant and common polylogarithmic and buffer
powers.
Source: 03-separation.tex:321–433,1336–1427. -/
def ProxyNarrowingControls {G : CoupledFamily A E p ell} (B : CoupledProxyFamily G) : Prop :=
  ∃ (e : VanishingModulus) (K : ℝ) (N Nb : ℕ), ∀ i,
    (∀ u, (A.test i).workingAnchor - R.backstep ≤ u →
      (B.narrowing i).geometry.error.value u ≤ e.value u) ∧
    (B.narrowing i).geometry.constant ≤ K ∧
    (B.narrowing i).geometry.polylogPower ≤ N ∧
    (B.narrowing i).geometry.bufferPower ≤ Nb

/-- One narrowing keeps its geometry's controls up to one added raw error, a constant `K` and a
buffer power `Nb`: the shape the inward side constructions give
(Separation/InwardSideInstantiation.lean, Separation/FinalSideInstantiation.lean).
Source: 03-separation.tex:413–433. -/
def NarrowingControlledBy {P : FreePath F} {geometry : AngularGeometry P}
    (N : AngularNarrowing geometry p) (rawError : VanishingModulus) (K : ℝ) (Nb : ℕ) : Prop :=
  (∀ u, N.geometry.error.value u ≤ geometry.error.value u + rawError.value u) ∧
    N.geometry.constant ≤ K ∧ N.geometry.polylogPower ≤ geometry.polylogPower ∧
    N.geometry.bufferPower ≤ Nb

end Hilbert16.Separation
