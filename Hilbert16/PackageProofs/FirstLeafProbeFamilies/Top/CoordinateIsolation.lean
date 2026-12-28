import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafIsolation.Top.Normalization
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CoordinateFamily
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CoordinatePaths
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ExactPrefixFar
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SelectedSuccessorUpgrades
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Complete first-leaf records on the common coordinate states

The selected prefixes and finite child isolations are kept exactly.
At the last coordinate the earlier ordinary coefficients vanish, and the
terminal isolation uses the same selected prefix and its actual multiplier.
Source: 03-separation.tex:1065–1116,1118–1147,1288–1299.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- An earlier exponent in the last coordinate precedes the first paired
leaf and therefore has zero ordinary coefficient on both sides. -/
theorem probe_first_terminal_earlier_zero {ν : Retest.FlagExponent m}
    (first : FirstPairedExponent C ν)
    (M : SelectedCoupledPrefix D.pathSupply (packetLastBand C) (exponentCoordinates m ν)) :
    EarlierTerminalZero M (exponentCoordinates m ν (packetLastBand C)) := by
  intro c hc sign
  let exp := exponentCoordinates m ν
  let p := packetLastBand C
  have hca : c < exp p := Set.mem_Iio.mp hc.2
  have before : ∀ i : Fin m, i < p → (Function.update exp p c) i = exp i := by
    intro i hi
    exact Function.update_of_ne (ne_of_lt hi) _ _
  have strict : (Function.update exp p c) p < exp p := by
    simpa only [Function.update_self] using hca
  have hlt := exponentOfCoordinates_lt_of_first_difference
    (Function.update exp p c) exp p before strict
  have hltν : exponentOfCoordinates m (Function.update exp p c) < ν := by
    simpa only [exp, exponentOfCoordinates_coordinates] using hlt
  exact first.2 sign (exponentOfCoordinates m (Function.update exp p c)) hltν

/-- Assemble full first-leaf records with prescribed terminal isolations.
The common selected prefixes, matching child records, and the actual terminal
values are all retained, including the positive constants at every step. -/
theorem probe_coordinate_chain_isolations_with_terminal
    {ν : Retest.FlagExponent m} (first : FirstPairedExponent C ν)
    {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (X : ∀ p : Fin m, ProbeCoordinateFamily D ν p)
    (steps : ∀ p hp, ProbeCoordinateTransition hp (X p) (X ⟨p.val + 1, hp⟩))
    (extension : LaterRequestExtension R (X C.firstBand).request)
    (root : ∀ q, SamePacketPath (S.family.test q) ((X C.firstBand).family.family.test q) ∧
      (S.family.test q).workingAnchor ≤ ((X C.firstBand).family.family.test q).workingAnchor ∧
      ((X C.firstBand).family.evaluation q).lift = (S.evaluation q).lift)
    (terminalEarlier : ∀ q, EarlierTerminalZero ((X (packetLastBand C)).selected.selected q)
      (exponentCoordinates m ν (packetLastBand C)))
    (terminal : ∀ q, TerminalIsolation ((X (packetLastBand C)).selected.selected q)
      (exponentCoordinates m ν (packetLastBand C)) (packetLastBand_last C) (terminalEarlier q))
    (window : ∀ q sign z,
      z ∈ terminalCoupledDomain (terminal q).narrowing.geometry sign (packetLastBand C) →
      (terminal q).next.test.InWindow (terminal q).next.coupled.bounds.threshold z.re) :
    ∃ chain : ∀ q, FirstLeafIsolation D.pathSupply ν (S.history q),
      (∀ q p, (chain q).node p = (X p).selected.selected q) ∧
      (∀ q, HEq (chain q).terminal (terminal q)) ∧
      ∀ (p : Fin m) (hp : p.val + 1 < m), ∃ Ki ci : ℝ, 0 < Ki ∧ 0 < ci ∧
        ∀ q, ((chain q).step p hp).constant = Ki ∧ ((chain q).step p hp).precision = ci := by
  classical
  have records (p : Fin m) (hp : p.val + 1 < m) :
      ∃ (earlier : ∀ q, EarlierChildrenUpgraded ((X p).selected.selected q)
          (exponentCoordinates m ν p)) (Ki ci : ℝ),
        0 < Ki ∧ 0 < ci ∧ ∀ q,
          ∃ I : ChildIsolation ((X p).selected.selected q) (exponentCoordinates m ν p) (earlier q) hp,
            HEq I.next ((X ⟨p.val + 1, hp⟩).selected.selected q) ∧
              I.constant = Ki ∧ I.precision = ci := by
    obtain ⟨ε, hε, shift, _, _, _, _, _, _, _, _, _, _, _, _, result⟩ := steps p hp
    exact result
  choose earlier Ki ci hKi hci actual using records
  choose I hnext hconstant hprecision using actual
  have links := probe_coordinate_selected_links S X steps root
  let chain : ∀ q, FirstLeafIsolation D.pathSupply ν (S.history q) := fun q => {
    node := fun p => (X p).selected.selected q
    extension := by
      change LaterRequestExtension (D.availability.state (S.history q)).request _
      rw [S.request q, (X C.firstBand).selected.request q]
      exact extension
    same_path := fun p => probe_same_path_trans
      (probe_same_path_of_heq (S.request q) (S.tests q)) (links p q).1
    anchor := fun p => by
      change ((D.availability.state (S.history q)).family.test ()).workingAnchor ≤ _
      rw [probe_test_anchor_of_heq (S.request q) (S.tests q)]
      exact (links p q).2.1
    lifts := fun p => (links p q).2.2.trans (S.lifts q).symm
    earlier := fun p hp => earlier p hp q
    step := fun p hp => I p hp q
    step_next := fun p hp => hnext p hp q
    terminal_earlier := terminalEarlier q
    terminal := terminal q
    normalization := Hilbert16.PackageProofs.FirstLeafIsolation.terminal_first_leaf_normalization (terminal q) (window q) }
  exact ⟨chain, fun _ _ => rfl, fun _ => HEq.rfl, fun p hp =>
    ⟨Ki p hp, ci p hp, hKi p hp, hci p hp, fun q => ⟨hconstant p hp q, hprecision p hp q⟩⟩⟩

/-- The original terminal construction supplies the last record on each
actual common selected node. No family bound on these terminal records is
asserted; their initial prefixes and every finite child step are retained. -/
theorem probe_coordinate_chain_isolations
    {ν : Retest.FlagExponent m} (first : FirstPairedExponent C ν)
    {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (X : ∀ p : Fin m, ProbeCoordinateFamily D ν p)
    (steps : ∀ p hp, ProbeCoordinateTransition hp (X p) (X ⟨p.val + 1, hp⟩))
    (extension : LaterRequestExtension R (X C.firstBand).request)
    (root : ∀ q, SamePacketPath (S.family.test q) ((X C.firstBand).family.family.test q) ∧
      (S.family.test q).workingAnchor ≤ ((X C.firstBand).family.family.test q).workingAnchor ∧
      ((X C.firstBand).family.evaluation q).lift = (S.evaluation q).lift) :
    ∃ chain : ∀ q, FirstLeafIsolation D.pathSupply ν (S.history q),
      (∀ q p, (chain q).node p = (X p).selected.selected q) ∧
      ∀ (p : Fin m) (hp : p.val + 1 < m), ∃ Ki ci : ℝ, 0 < Ki ∧ 0 < ci ∧
        ∀ q, ((chain q).step p hp).constant = Ki ∧ ((chain q).step p hp).precision = ci := by
  classical
  let terminalEarlier : ∀ q, EarlierTerminalZero ((X (packetLastBand C)).selected.selected q)
      (exponentCoordinates m ν (packetLastBand C)) :=
    fun q => probe_first_terminal_earlier_zero first ((X (packetLastBand C)).selected.selected q)
  let terminal := fun q => (Packages.separation_terminal_isolation
    ((X (packetLastBand C)).selected.selected q) (exponentCoordinates m ν (packetLastBand C))
    (packetLastBand_last C) (terminalEarlier q)).some
  choose admitted window using fun q =>
    Hilbert16.PackageProofs.FirstLeafIsolation.exists_terminal_in_window (terminal q)
  obtain ⟨chain, nodes, _, constants⟩ := probe_coordinate_chain_isolations_with_terminal
    first S X steps extension root terminalEarlier admitted window
  exact ⟨chain, nodes, constants⟩

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
