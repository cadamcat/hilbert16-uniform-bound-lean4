import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.FreeRuleAvailability
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.Pending.UniformChildStep
import Hilbert16.Separation.Pending.UniformMovedColumns
import Hilbert16.Separation.Pending.UniformUpgradeTransport
import Hilbert16.Separation.ProxyNarrowingControls
import Hilbert16.Separation.SourceEnvelopePackage
import Hilbert16.Separation.SourceRatiosPackage
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
import Hilbert16.Separation.WeightedMaximumPackage
import Hilbert16.ZeroTargets.PrelimPackage
import Hilbert16.ZeroTargets.SubtreePrelim
/-!
# The uniform upgrade of one earlier zero child

Isolate the zero child `c` along the family (the uniform child transition), run the family-level
zero-subtree preliminary, weighted maximum and upgrade on the new family over `ℕ`, and transport
the upgrade to every member with common constants.
Source: 03-separation.tex:901–907,1065–1092,1240–1256,1336–1427.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Upgrade an earlier child on the actual selected next prefix family.
Source: 03-separation.tex:901 to 907, 1065–1092, 1240–1256, 1336–1427. -/
theorem exists_uniform_child_upgrade_of_step (D : PacketData C)
    {p : Fin m} {ell : Space m} (P : UniformPrefixFamily D p ell) (c : ℝ) (hp : p.val + 1 < m)
    (below : UniformEarlierUpgrades P c)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c))
    (P' : UniformPrefixFamily D ⟨p.val + 1, hp⟩ (Function.update ell p c))
    (I : ∀ q, ChildIsolation (P.member q) c (below.upgrades q) hp)
    (hnext : ∀ q, (I q).next = P'.member q) :
    ∃ Uchild : UniformChildUpgrade P c,
      ∀ q, (Uchild.upgrade q).contourHistory = P'.source.history q ∧
        (Uchild.upgrade q).contourLevel = ⟨p.val + 1, hp⟩ := by
  have prelim : ∀ B' : CoupledProxyFamily P'.coupling.coupled,
      PreliminaryCoupledDecay P'.coupling.coupled B' :=
    fun B' => Packages.separation_zero_subtree_preliminary_proof D D.pathSupply P'.coupling.coupled
      P'.coupling.selection P'.coupling.control B'
      (ZeroTargets.coupledSubtreeZero_of_child_zero zero)
  obtain ⟨R₁, A, E, G, Q, B, growth, L, hpaths, htransfer, hupgrade_back⟩ :=
    exists_uniform_moved_columns P' (Nat.succ_pos _)
  let S := (Packages.separation_source_envelope_proof G Q).some
  let ratios := (Packages.separation_source_ratios_proof G Q S B growth).some
  let W := (Packages.separation_weighted_maximum_proof G Q S B growth ratios L (htransfer prelim)).some
  have path_eq : ∀ {req₁ req₂ : PacketRequest m n k b}
      {t₁ : PacketTest F n b req₁} {t₂ : PacketTest F n b req₂},
      req₁ = req₂ → HEq t₁ t₂ → t₁.path = t₂.path := by
    intro req₁ req₂ t₁ t₂ hreq htests
    cases hreq
    exact congrArg (fun T => T.path) (eq_of_heq htests)
  have hrule : A.PrecedingFreeRules ⟨p.val + 1, hp⟩ := by
    intro q hp' t ht
    obtain ⟨seq, q_node, backstep, tuning, hnode⟩ :=
      (D.pathSupply.free_rules (P'.coupling.selection.selected q).history).exists_freeNodeRule t
    have hpath₁ : (P'.coupling.selection.selected q).test.path = (P'.source.family.test q).path :=
      path_eq (P'.coupling.selection.request q) (P'.coupling.selection.tests q)
    have hpath₂ : (A.test q).path = (P'.coupling.selection.selected q).test.path := by
      rw [hpaths q, ← hpath₁]
    exact ⟨seq, q_node, backstep, tuning, hpath₂ ▸ hnode⟩
  let upgrade := (ZeroTargets.precedingUpgrade_of_weighted G Q S B growth ratios L W hrule).some
  obtain ⟨B', hB', hn, ⟨up⟩⟩ := hupgrade_back upgrade
  exact exists_uniform_upgrade_transport_withDonor P c hp below P' I hnext B' hB' hn up zero

/-- The earlier-child upgrade exposes the next prefix family that supplies its contours.
Source: 03-separation.tex:901 to 907, 1065–1092, 1240–1256, 1336–1427. -/
theorem exists_uniform_child_upgrade_withDonor (D : PacketData C) (successors : PacketSuccessorFamilies D)
    {p : Fin m} {ell : Space m} (P : UniformPrefixFamily D p ell) (c : ℝ) (hp : p.val + 1 < m)
    (below : UniformEarlierUpgrades P c)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c))
    (hfits : ∀ ε (hε : 0 < ε),
      OrdinaryRoomFits C P.request (childRequestAt C P.request p ell c ε hε) ∧
      BackgroundRoomFits C P.request (childRequestAt C P.request p ell c ε hε)) :
    ∃ Uchild : UniformChildUpgrade P c,
      ∃ P' : UniformPrefixFamily D ⟨p.val + 1, hp⟩ (Function.update ell p c),
        ∀ q, (Uchild.upgrade q).contourHistory = P'.source.history q ∧
          (Uchild.upgrade q).contourLevel = ⟨p.val + 1, hp⟩ := by
  obtain ⟨P', I, hnext, -⟩ := exists_uniform_child_step D successors P c hp below hfits
  obtain ⟨Uchild, hdonor⟩ := exists_uniform_child_upgrade_of_step D P c hp below zero P' I hnext
  exact ⟨Uchild, P', hdonor⟩

/-- An earlier zero child is upgraded along a uniform prefix family with common constants, once the
family's room fits every child request at it.
Source: 03-separation.tex:901 to 907, 1065–1092, 1146–1162, 1240–1256, 1336–1427. -/
theorem exists_uniform_child_upgrade (D : PacketData C) (successors : PacketSuccessorFamilies D)
    {p : Fin m} {ell : Space m} (P : UniformPrefixFamily D p ell) (c : ℝ) (hp : p.val + 1 < m)
    (below : UniformEarlierUpgrades P c)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c))
    (hfits : ∀ ε (hε : 0 < ε),
      OrdinaryRoomFits C P.request (childRequestAt C P.request p ell c ε hε) ∧
      BackgroundRoomFits C P.request (childRequestAt C P.request p ell c ε hε)) :
    Nonempty (UniformChildUpgrade P c) := by
  obtain ⟨Uchild, _, _⟩ := exists_uniform_child_upgrade_withDonor D successors P c hp below zero hfits
  exact ⟨Uchild⟩

end Hilbert16.Separation
