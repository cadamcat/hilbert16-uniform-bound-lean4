import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
import Hilbert16.ZeroTargets.Pending.FirstLeafNormalization
/-!
# One member's first-leaf chain from a uniform chain

The members of the uniform prefix families of one index, the members' earlier upgrades and child
isolations, a terminal isolation of the last member and its normalization form that member's
finite first-leaf chain on its own history.
Source: 03-separation.tex:1065–1116,1211–1299,1288–1326.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- `SamePacketPath` reads only the path and ordinary fields, so along known request equalities it
is invariant under heterogeneous equalities of its two ends. -/
private theorem samePacketPath_of_heq_ends {R₀ R₁ R₂ R₃ : PacketRequest m n k b}
    {T₀ : PacketTest F n b R₀} {T₁ : PacketTest F n b R₁}
    {T₂ : PacketTest F n b R₂} {T₃ : PacketTest F n b R₃}
    (e₀ : R₀ = R₁) (h₀ : HEq T₀ T₁) (h : SamePacketPath T₁ T₂)
    (e₁ : R₃ = R₂) (h₁ : HEq T₃ T₂) : SamePacketPath T₀ T₃ := by
  cases e₀
  cases e₁
  rw [eq_of_heq h₀, eq_of_heq h₁]
  exact h

/-- Heterogeneously equal tests related along known request equalities have comparable working
anchors. -/
private theorem anchor_le_of_heq_ends {R₀ R₁ R₂ R₃ : PacketRequest m n k b}
    {T₀ : PacketTest F n b R₀} {T₁ : PacketTest F n b R₁}
    {T₂ : PacketTest F n b R₂} {T₃ : PacketTest F n b R₃}
    (e₀ : R₀ = R₁) (h₀ : HEq T₀ T₁) (h : T₁.workingAnchor ≤ T₂.workingAnchor)
    (e₁ : R₃ = R₂) (h₁ : HEq T₃ T₂) : T₀.workingAnchor ≤ T₃.workingAnchor := by
  cases e₀
  cases e₁
  rw [eq_of_heq h₀, eq_of_heq h₁]
  exact h

/-- The relations of a member's chain to its history.
Source: 03-separation.tex:1065–1116,1211–1299. -/
theorem uniformChain_member_relations {D : PacketData C} {ν : Retest.FlagExponent m}
    {R : PacketRequest m n k b} {S : ControlledHistoryFamily D R}
    (chain : UniformFirstLeafChain D ν S) (q : ℕ) :
    LaterRequestExtension (D.pathSupply.state (S.history q)).request
        ((chain.node C.firstBand).member q).request ∧
      (∀ p, SamePacketPath ((D.pathSupply.state (S.history q)).family.test ())
        ((chain.node p).member q).test) ∧
      (∀ p, ((D.pathSupply.state (S.history q)).family.test ()).workingAnchor ≤
        ((chain.node p).member q).test.workingAnchor) ∧
      (∀ p, (((chain.node p).member q).evaluation ()).lift =
        ((D.pathSupply.state (S.history q)).evaluation ()).lift) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [S.request q, (chain.node C.firstBand).coupling.selection.request q]
    exact chain.extension
  · intro p
    exact samePacketPath_of_heq_ends (S.request q) (S.tests q) (chain.same_path p q)
      ((chain.node p).coupling.selection.request q)
      ((chain.node p).coupling.selection.tests q)
  · intro p
    obtain ⟨ρ, hρ, hanchor⟩ := chain.anchor p
    exact anchor_le_of_heq_ends (S.request q) (S.tests q) (by rw [hanchor q]; linarith)
      ((chain.node p).coupling.selection.request q)
      ((chain.node p).coupling.selection.tests q)
  · intro p
    rw [(chain.node p).coupling.selection.lifts q, chain.lifts p q, S.lifts q]

/-- A member's finite first-leaf chain from the uniform chain and a terminal isolation of its last
prefix. Source: 03-separation.tex:1065–1116,1211–1299,1288–1326. -/
def uniformChainMember {D : PacketData C} {ν : Retest.FlagExponent m}
    {R : PacketRequest m n k b} {S : ControlledHistoryFamily D R}
    (chain : UniformFirstLeafChain D ν S) (q : ℕ)
    (zero : EarlierTerminalZero ((chain.node (packetLastBand C)).member q)
      (exponentCoordinates m ν (packetLastBand C)))
    (t : TerminalIsolation ((chain.node (packetLastBand C)).member q)
      (exponentCoordinates m ν (packetLastBand C)) (packetLastBand_last C) zero)
    (win : ∀ sign z, z ∈ terminalCoupledDomain t.narrowing.geometry sign (packetLastBand C) →
      t.next.test.InWindow t.next.coupled.bounds.threshold z.re) :
    FirstLeafIsolation D.pathSupply ν (S.history q) where
  node := fun p => (chain.node p).member q
  extension := (uniformChain_member_relations chain q).1
  same_path := (uniformChain_member_relations chain q).2.1
  anchor := (uniformChain_member_relations chain q).2.2.1
  lifts := (uniformChain_member_relations chain q).2.2.2
  earlier := fun p hp => (chain.earlier p hp).upgrades q
  step := fun p hp => chain.step p hp q
  step_next := fun p hp => chain.step_next p hp q
  terminal_earlier := zero
  terminal := t
  normalization := Hilbert16.ZeroTargets.terminal_first_leaf_normalization t win

end Hilbert16.Separation
