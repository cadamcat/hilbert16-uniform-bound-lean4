import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-
Zero subtrees: member proxy values equal prefix packet values.

Mathematical names only. The family proxy agrees with the family packet on
narrowed domains, and each selected prefix packet agrees with the family
packet everywhere. Hence the family proxy value at a member is the
selected prefix packet value: the member reduction of the preliminary
estimate. Source: 03-separation.tex:1211–1224.
-/
namespace Hilbert16.ZeroTargets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- The family proxy value at a member is the selected prefix packet value. -/
theorem member_proxyValue_eq_prefixPacket {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D} {R : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
    {G : CoupledFamily A E p ell} (selection : SelectedCoupledFamily V G)
    (B : CoupledProxyFamily G) (i : ι) (sign : Bool) (z : ℂ)
    (hq : z ∈ coupledDomain (B.narrowing i).geometry sign p) :
    B.value i z = ((selection.selected i).coupled.packet () sign).value z := by
  have h1 : B.value i z = (G.packet i sign).value z := B.value_on i sign hq
  rw [h1, ← selection.values i sign]

#print axioms member_proxyValue_eq_prefixPacket

/-- The family proxy value at a real domain point is some prefix packet value. -/
theorem memberValue_exists_prefixPacket {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D} {R : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
    {G : CoupledFamily A E p ell} (selection : SelectedCoupledFamily V G)
    (B : CoupledProxyFamily G) (i : ι) (u : ℝ)
    (hz : (((u : ℝ)) : ℂ) ∈ B.domain i) :
    ∃ sign : Bool, B.value i (((u : ℝ)) : ℂ)
      = (((selection.selected i).coupled.packet () sign).value
        (((u : ℝ)) : ℂ)) := by
  have hmem : ∃ sign : Bool, (((u : ℝ)) : ℂ)
      ∈ coupledDomain (B.narrowing i).geometry sign p := hz
  obtain ⟨sign, hq⟩ := hmem
  exact ⟨sign, member_proxyValue_eq_prefixPacket selection B i sign _ hq⟩

#print axioms memberValue_exists_prefixPacket

end Hilbert16.ZeroTargets
