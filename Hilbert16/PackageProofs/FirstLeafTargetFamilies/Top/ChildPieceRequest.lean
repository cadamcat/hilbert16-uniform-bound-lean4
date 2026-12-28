import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildItems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildPieceValues
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildRequest
import Hilbert16.Retest.PrefixSupport
/-!
# Requested raw labels for the actual new child pieces

Earlier prefixes survive the coordinate update. The new outer label is
the explicitly requested child. Thus the original finite child request
supplies every raw label needed by the next coupled prefix.
Source: 03-separation.tex:91–112,1065–1116.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Every raw label for the new child coupling is supplied by the old
coupling's requested labels or by its actual finite child demand. -/
theorem leaf_child_request_raw_labels (C : PacketCore Tag F n b)
    (ν : Hilbert16.Retest.FlagExponent m) (R : PacketRequest m n k b)
    (p : Fin m) (hp : p.val + 1 < m) (a ε : ℝ) (hε : 0 < ε)
    {R' : PacketRequest m n k b}
    (href : (leafChildRequest C (exponentCoordinates m ν) R p a ε hε).Refines R')
    (raw : ∀ sign j, j ≤ p →
      (sign, ⟨j.castSucc, prefixCoefficients (exponentCoordinates m ν) j⟩) ∈ R.labels) :
    ∀ sign j, j ≤ (⟨p.val + 1, hp⟩ : Fin m) →
      (sign, ⟨j.castSucc, prefixCoefficients
        (Function.update (exponentCoordinates m ν) p a) j⟩) ∈ R'.labels := by
  intro sign j hj
  by_cases hbefore : j ≤ p
  · rw [leaf_prefix_update_before (exponentCoordinates m ν) p a j hbefore]
    exact href.1 (Finset.mem_union_left _ (raw sign j hbefore))
  · have heq : j = (⟨p.val + 1, hp⟩ : Fin m) := by
      apply Fin.ext
      change j.val = p.val + 1
      change j.val ≤ p.val + 1 at hj
      change ¬j.val ≤ p.val at hbefore
      omega
    subst j
    rw [leaf_child_updated_label (exponentCoordinates m ν) p hp a]
    exact href.1 (leafChildRequest_contains C (exponentCoordinates m ν) R p a ε hε sign).1

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
