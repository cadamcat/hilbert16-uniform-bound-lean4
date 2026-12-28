import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafIsolation.Top.Normalization
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SelectedChainIsolations
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SelectedChainState
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SelectedSuccessorUpgrades
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalEarlierZero
import Hilbert16.PackageProofs.TerminalIsolation.FamilyCut
import Hilbert16.Retest.PrefixSupport
/-!
# Completing the actual finite selected chain

A terminal isolation completes the prescribed chain without changing any
selected node or child isolation. Its normalized value uses the same local
central and logarithmic representatives. Individual terminal isolations
assert no common family bounds or common left edge.
Source: 03-separation.tex:1118–1147,1288–1299,1335–1427.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- The selected common terminal cut starts at or after the recorded
left edge. Every point on it therefore meets the packet threshold.
Source: 03-separation.tex:91–112,1118–1136,1335–1354. -/
theorem leaf_terminal_chain_window {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}
    {G : SelectedCoupledPrefix D.pathSupply p ell} {earlier : EarlierTerminalZero G a}
    (I : TerminalIsolation G a last earlier)
    (M : SelectedCoupledPrefix D.pathSupply p ell) (heq : I.next = M)
    (narrow : HEq I.narrowing
      (Hilbert16.PackageProofs.TerminalIsolation.terminalCut M.test.geometry p last I.left))
    (hl : M.test.workingAnchor ≤ I.left) :
    ∀ sign z, z ∈ terminalCoupledDomain I.narrowing.geometry sign p →
      I.next.test.InWindow I.next.coupled.bounds.threshold z.re := by
  subst M
  intro sign z hz
  obtain ⟨j, _, hj, _⟩ := hz.1
  have hs := hj.1
  rw [I.narrowing.geometry.common_start, eq_of_heq narrow] at hs
  change max I.next.test.geometry.commonStart I.left < z.re at hs
  have hleft := (le_max_right _ _).trans hs.le
  exact ⟨(sub_le_self _ I.next.request.backstep_nonnegative).trans (hl.trans hleft),
    I.far.packet_ready () _ (I.ready_forward _ hleft)⟩

/-- Assemble the given actual nodes, steps and terminal isolation on the
original history, retaining the representative normalization identity on
the selected terminal window. Source: 03-separation.tex:91–112,1118–1147. -/
def leaf_selected_chain_member (ν : Hilbert16.Retest.FlagExponent m)
    (chain : ∀ p, LeafSelectedChainState D ν p)
    (links : ∀ p hp, LeafSelectedChainLink p hp (chain p) (chain ⟨p.val + 1, hp⟩))
    (earlier : ∀ (p : Fin m) (hp : p.val + 1 < m) q,
      EarlierChildrenUpgraded (leafChainNode (chain p) q) (exponentCoordinates m ν p))
    (I : ∀ (p : Fin m) (hp : p.val + 1 < m) q,
      ChildIsolation (leafChainNode (chain p) q) (exponentCoordinates m ν p) (earlier p hp q) hp)
    (matching : ∀ p hp q, HEq (I p hp q).next (leafChainNode (chain ⟨p.val + 1, hp⟩) q))
    (q : ℕ) (h : D.pathSupply.History)
    (extension : LaterRequestExtension (D.pathSupply.state h).request
      (leafChainNode (chain C.firstBand) q).request)
    (path : SamePacketPath ((D.pathSupply.state h).family.test ())
      (leafChainNode (chain C.firstBand) q).test)
    (anchor : ((D.pathSupply.state h).family.test ()).workingAnchor ≤
      (leafChainNode (chain C.firstBand) q).test.workingAnchor)
    (lifts : ((leafChainNode (chain C.firstBand) q).evaluation ()).lift =
      ((D.pathSupply.state h).evaluation ()).lift)
    (zero : EarlierTerminalZero (leafChainNode (chain (packetLastBand C)) q)
      (exponentCoordinates m ν (packetLastBand C)))
    (terminal : TerminalIsolation (leafChainNode (chain (packetLastBand C)) q)
      (exponentCoordinates m ν (packetLastBand C)) (packetLastBand_last C) zero)
    (win : ∀ sign z, z ∈ terminalCoupledDomain terminal.narrowing.geometry sign (packetLastBand C) →
      terminal.next.test.InWindow terminal.next.coupled.bounds.threshold z.re) :
    FirstLeafIsolation D.pathSupply ν h where
  node := fun p => leafChainNode (chain p) q
  extension := extension
  same_path := fun p => leaf_same_path_trans path
    (leaf_selected_chain_node_geometry ν chain links p q).1
  anchor := fun p => anchor.trans (leaf_selected_chain_node_geometry ν chain links p q).2.1
  lifts := fun p => (leaf_selected_chain_node_geometry ν chain links p q).2.2.trans lifts
  earlier := fun p hp => earlier p hp q
  step := fun p hp => I p hp q
  step_next := fun p hp => matching p hp q
  terminal_earlier := zero
  terminal := terminal
  normalization := Hilbert16.PackageProofs.FirstLeafIsolation.terminal_first_leaf_normalization terminal win

/-- Complete each prescribed chain on its original history. The common
intermediate constants and all actual child records remain unchanged; the
terminal theorem is used individually and supplies no uniform terminal bound. -/
theorem leaf_selected_chain_completions (ν : Hilbert16.Retest.FlagExponent m)
    (first : FirstPairedExponent C ν)
    (chain : ∀ p, LeafSelectedChainState D ν p)
    (links : ∀ p hp, LeafSelectedChainLink p hp (chain p) (chain ⟨p.val + 1, hp⟩))
    (earlier : ∀ (p : Fin m) (hp : p.val + 1 < m) q,
      EarlierChildrenUpgraded (leafChainNode (chain p) q) (exponentCoordinates m ν p))
    (I : ∀ (p : Fin m) (hp : p.val + 1 < m) q,
      ChildIsolation (leafChainNode (chain p) q) (exponentCoordinates m ν p) (earlier p hp q) hp)
    (matching : ∀ p hp q, HEq (I p hp q).next (leafChainNode (chain ⟨p.val + 1, hp⟩) q))
    (history : ℕ → D.pathSupply.History)
    (extension : ∀ q, LaterRequestExtension (D.pathSupply.state (history q)).request
      (leafChainNode (chain C.firstBand) q).request)
    (path : ∀ q, SamePacketPath ((D.pathSupply.state (history q)).family.test ())
      (leafChainNode (chain C.firstBand) q).test)
    (anchor : ∀ q, ((D.pathSupply.state (history q)).family.test ()).workingAnchor ≤
      (leafChainNode (chain C.firstBand) q).test.workingAnchor)
    (lifts : ∀ q, ((leafChainNode (chain C.firstBand) q).evaluation ()).lift =
      ((D.pathSupply.state (history q)).evaluation ()).lift) :
    ∃ completed : ∀ q, FirstLeafIsolation D.pathSupply ν (history q),
      (∀ p q, (completed q).node p = leafChainNode (chain p) q) ∧
      ∀ p hp q, HEq ((completed q).step p hp) (I p hp q) := by
  classical
  let zero := fun q => leaf_first_terminal_earlier_zero ν first
    (leafChainNode (chain (packetLastBand C)) q)
  let terminal := fun q => (Packages.separation_terminal_isolation
    (leafChainNode (chain (packetLastBand C)) q)
    (exponentCoordinates m ν (packetLastBand C)) (packetLastBand_last C) (zero q)).some
  choose narrowed win using fun q =>
    Hilbert16.PackageProofs.FirstLeafIsolation.exists_terminal_in_window (terminal q)
  exact ⟨fun q => leaf_selected_chain_member ν chain links earlier I matching q (history q)
    (extension q) (path q) (anchor q) (lifts q) (zero q) (narrowed q) (win q),
    fun _ _ => rfl, fun _ _ _ => HEq.rfl⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
