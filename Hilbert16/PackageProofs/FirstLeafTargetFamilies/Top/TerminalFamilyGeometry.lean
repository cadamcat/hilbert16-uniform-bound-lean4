import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativeTestTransport
import Hilbert16.PackageProofs.TerminalIsolation.FamilyCut
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Geometry
/-!
# Common geometry on the prescribed terminal records

The actual last-collar narrowing keeps every quantitative angular constant.
Exact selected tests then retain the original family's common controls.
Source: 02-flags.tex:581–634; 03-separation.tex:1226–1238,1335–1392.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint Hilbert16.PackageProofs.TerminalIsolation
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

theorem leaf_test_geometry_numbers_of_heq {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (hR : R = R') (hT : HEq T T') :
    T.geometry.constant = T'.geometry.constant ∧
    T.geometry.sideWeight = T'.geometry.sideWeight ∧
    T.geometry.polylogPower = T'.geometry.polylogPower ∧
    T.geometry.bufferPower = T'.geometry.bufferPower ∧
    T.geometry.epsilon = T'.geometry.epsilon ∧ T.geometry.error = T'.geometry.error ∧
    T.geometry.commonStart = T'.geometry.commonStart := by
  cases hR
  cases eq_of_heq hT
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem leaf_terminal_family_geometry {R : PacketRequest m n k b} {p : Fin m} {ell : Space m}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    {G : CoupledFamily S.family S.evaluation p ell} (P : SelectedCoupledFamily D.pathSupply G)
    (parent : ℕ → SelectedCoupledPrefix D.pathSupply p ell) (a : ℝ) (last : p.val + 1 = m)
    (earlier : ∀ q, EarlierTerminalZero (parent q) a)
    (I : ∀ q, TerminalIsolation (parent q) a last (earlier q))
    (next : ∀ q, (I q).next = P.selected q)
    (narrow : ∀ q, HEq (I q).narrowing
      (terminalCut (P.selected q).test.geometry p last (I q).left)) :
    ∀ q, (I q).narrowing.geometry.constant ≤ S.family.commonBound ∧
      (I q).narrowing.geometry.sideWeight ≤ S.controls.sideWeight ∧
      (I q).narrowing.geometry.polylogPower ≤ S.controls.polylogPower ∧
      (I q).narrowing.geometry.bufferPower ≤ S.controls.bufferPower ∧
      (∀ j, (I q).narrowing.geometry.epsilon j = S.controls.epsilon j) ∧
      ∀ u, (I q).narrowing.geometry.commonStart < u →
        (I q).narrowing.geometry.error.value u ≤ S.family.geometry_error.value u := by
  intro q
  have hn := narrow q
  rw [← next q] at hn
  rw [eq_of_heq hn]
  change (I q).next.test.geometry.constant ≤ S.family.commonBound ∧
    (I q).next.test.geometry.sideWeight ≤ S.controls.sideWeight ∧
    (I q).next.test.geometry.polylogPower ≤ S.controls.polylogPower ∧
    (I q).next.test.geometry.bufferPower ≤ S.controls.bufferPower ∧
    (∀ j, (I q).next.test.geometry.epsilon j = S.controls.epsilon j) ∧
    ∀ u, max (I q).next.test.geometry.commonStart (I q).left < u →
      (I q).next.test.geometry.error.value u ≤ S.family.geometry_error.value u
  rw [next q]
  obtain ⟨hc, hw, hp, hb, he, herr, hcs⟩ :=
    leaf_test_geometry_numbers_of_heq (P.request q) (P.tests q)
  rw [hc, hw, hp, hb, he, herr, hcs]
  exact ⟨S.family.geometry_bound q, S.controls.side_weight_bound q,
    S.controls.polylog_bound q, S.controls.buffer_bound q,
    S.controls.epsilon_fixed q, fun u hu =>
      S.family.geometry_error_bound q u ((S.family.test q).cut_lt_of_commonStart_lt
        (lt_of_le_of_lt (le_max_left _ _) hu)).le⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
