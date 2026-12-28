import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CoordinateFamily
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CoordinateFold
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ExactPrefixFar
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SelectedSuccessorUpgrades
import Hilbert16.Retest.PrefixSupport
/-!
# Geometric links along common coordinate families

Finite induction retains the original path, its lifts, and the order of
working anchors through every selected coordinate.
Source: 03-separation.tex:91–112,1288–1299,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- The common successor equations propagate the seed path, anchors and
lifts through the entire finite sequence of coordinate families. -/
theorem probe_coordinate_family_links
    {ν : Retest.FlagExponent m} {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (X : ∀ p : Fin m, ProbeCoordinateFamily D ν p)
    (steps : ∀ p hp, ProbeCoordinateTransition hp (X p) (X ⟨p.val + 1, hp⟩))
    (root : ∀ q, SamePacketPath (S.family.test q) ((X C.firstBand).family.family.test q) ∧
      (S.family.test q).workingAnchor ≤ ((X C.firstBand).family.family.test q).workingAnchor ∧
      ((X C.firstBand).family.evaluation q).lift = (S.evaluation q).lift) :
    ∀ p q, SamePacketPath (S.family.test q) ((X p).family.family.test q) ∧
      (S.family.test q).workingAnchor ≤ ((X p).family.family.test q).workingAnchor ∧
      ((X p).family.evaluation q).lift = (S.evaluation q).lift := by
  have linksAt : ∀ i (hi : i < m) q,
      SamePacketPath (S.family.test q) ((X ⟨i, hi⟩).family.family.test q) ∧
      (S.family.test q).workingAnchor ≤ ((X ⟨i, hi⟩).family.family.test q).workingAnchor ∧
      ((X ⟨i, hi⟩).family.evaluation q).lift = (S.evaluation q).lift := by
    intro i
    induction i with
    | zero =>
      intro hi q
      have hroot : (⟨0, hi⟩ : Fin m) = C.firstBand := Fin.ext C.firstBand_zero.symm
      rw [hroot]
      exact root q
    | succ i ih =>
      intro hi q
      have hip : i < m := by omega
      let p : Fin m := ⟨i, hip⟩
      have hp : p.val + 1 < m := by simpa [p] using hi
      obtain ⟨ε, hε, shift, hshift, _, _, _, hrel, _⟩ := steps p hp
      have previous := ih hip q
      refine ⟨probe_same_path_trans previous.1 (hrel q).1, ?_,
        (hrel q).2.2.1.trans previous.2.2⟩
      rw [(hrel q).2.1]
      exact previous.2.1.trans (le_add_of_nonneg_right hshift)
  exact fun p q => linksAt p.val p.isLt q

/-- The actual selected prefixes inherit all three geometric links from
their common families, using their original test and lift equations. -/
theorem probe_coordinate_selected_links
    {ν : Retest.FlagExponent m} {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (X : ∀ p : Fin m, ProbeCoordinateFamily D ν p)
    (steps : ∀ p hp, ProbeCoordinateTransition hp (X p) (X ⟨p.val + 1, hp⟩))
    (root : ∀ q, SamePacketPath (S.family.test q) ((X C.firstBand).family.family.test q) ∧
      (S.family.test q).workingAnchor ≤ ((X C.firstBand).family.family.test q).workingAnchor ∧
      ((X C.firstBand).family.evaluation q).lift = (S.evaluation q).lift) :
    ∀ p q, SamePacketPath (S.family.test q) ((X p).selected.selected q).test ∧
      (S.family.test q).workingAnchor ≤ ((X p).selected.selected q).test.workingAnchor ∧
      (((X p).selected.selected q).evaluation ()).lift = (S.evaluation q).lift := by
  have links := probe_coordinate_family_links S X steps root
  intro p q
  refine ⟨probe_same_path_trans (links p q).1
    (probe_same_path_symm (probe_same_path_of_heq ((X p).selected.request q)
      ((X p).selected.tests q))), ?_, ((X p).selected.lifts q).trans (links p q).2.2⟩
  rw [probe_test_anchor_of_heq ((X p).selected.request q) ((X p).selected.tests q)]
  exact (links p q).2.1

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
