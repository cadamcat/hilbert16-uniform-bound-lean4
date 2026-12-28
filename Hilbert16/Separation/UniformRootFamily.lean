import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.Pending.UniformRootCoupling
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-!
# The uniform first-band prefixes of a controlled family

The successor family at the first-band request carries the family-level first-band coupling.
Source: 03-separation.tex:1211–1224,1288–1299,1335–1354.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Along a controlled family certified by the production, without retained joins, whose paths
are anchored at its working anchors, the certified successor family at the first-band request (at
the common shift threshold `ρ ≥ 0` chosen with the reached request, which pays the backstep the refinement adds) carries a uniform family of
first-band prefixes with coefficients `exponentCoordinates`, on the same paths and lifts, its
anchors moved by `ρ`, with its ordinary room inside the family's.
Source: 03-separation.tex:1211–1224,1288–1299,1335–1354. -/
theorem exists_uniform_root_family (D : PacketData C) (ν : Retest.FlagExponent m)
    (successors : PacketSuccessorFamilies D) (R : PacketRequest m n k b)
    (S : ControlledHistoryFamily D R) (hS : D.uniform_forward_anchors.certified R S)
    (no_joins : R.retainedJoins = ∅)
    (anchored : ∀ q, (S.family.test q).path.anchor = (S.family.test q).workingAnchor)
    (rootItems : ∀ U, PacketRequest.NewItemDomain C R
      (firstLeafRootRequest F R (exponentCoordinates m ν)) U → closure R.ordinary.larger ⊆ U) :
    ∃ (P : UniformPrefixFamily D C.firstBand (exponentCoordinates m ν)) (ρ : ℝ), 0 ≤ ρ ∧
      LaterRequestExtension R P.request ∧ P.request.ordinary.larger ⊆ R.ordinary.larger ∧
      ∀ q, SamePacketPath (S.family.test q) (P.source.family.test q) ∧
        (P.source.family.test q).workingAnchor = (S.family.test q).workingAnchor + ρ ∧
        (P.source.evaluation q).lift = (S.evaluation q).lift := by
  obtain ⟨R'', hrefine, hext, -, hjoins, hwin, hfamily⟩ :=
    successors R S hS (firstLeafRootRequest F R (exponentCoordinates m ν))
      (firstLeafRootRequest_extension F R _) (HeldDemandsKept.of_joinless no_joins)
      (firstLeafRootRequest_ordinary F R _) (firstLeafRootRequest_roomFits R _ rootItems)
      (firstLeafRootRequest_backgroundFits R _)
  obtain ⟨ρ, hρ0, -, hfamily⟩ := hfamily
  obtain ⟨S₁, hexact, _, hrel, _, hclock, _, hcert⟩ := hfamily ρ le_rfl
  have hanchor : ∀ q, (S₁.family.test q).workingAnchor = (S.family.test q).workingAnchor + ρ :=
    fun q => (hrel q).2.1
  have hoffset : ∀ q, (S₁.family.test q).workingAnchor ≤ (S₁.family.test q).path.anchor + ρ := by
    intro q
    have hpath := (hrel q).1.2.2.2.2.1
    linarith [hanchor q, anchored q]
  obtain ⟨Pc⟩ := exists_uniform_root_coupling hrefine
    (hjoins.trans ((firstLeafRootRequest_joins F R _).trans no_joins)) S₁ hexact hclock ⟨ρ, hoffset⟩
  exact ⟨⟨R'', S₁, Pc, (le_max_right _ _).trans hwin, hclock, ⟨ρ, hoffset⟩, hcert⟩, ρ, hρ0, hext,
    refines_ordinary_larger hext.1,
    fun q => ⟨(hrel q).1, hanchor q, (hrel q).2.2.1⟩⟩

end Hilbert16.Separation
