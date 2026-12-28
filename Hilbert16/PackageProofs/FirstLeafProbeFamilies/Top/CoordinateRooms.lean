import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CoordinateFamily
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CoordinateFold
import Hilbert16.Retest.PrefixSupport
/-!
# The common ordinary room through finite coordinate induction

Every finite extension shrinks its ordinary room. Thus the room chosen
before the families still supports the last coordinate's coefficients.
Source: 03-separation.tex:91–98,1094–1099,1288–1299,1335–1354.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- Every selected coordinate stays in the original common ordinary room. -/
theorem probe_coordinate_room_subset
    {ν : Retest.FlagExponent m} (X : ∀ p : Fin m, ProbeCoordinateFamily D ν p)
    (steps : ∀ p hp, ProbeCoordinateTransition hp (X p) (X ⟨p.val + 1, hp⟩))
    {U : Set (ComplexSpace n)} (root : (X C.firstBand).request.ordinary.larger ⊆ U) :
    ∀ p, (X p).request.ordinary.larger ⊆ U := by
  have roomAt : ∀ i (hi : i < m), (X ⟨i, hi⟩).request.ordinary.larger ⊆ U := by
    intro i
    induction i with
    | zero =>
      intro hi
      have hroot : (⟨0, hi⟩ : Fin m) = C.firstBand := Fin.ext C.firstBand_zero.symm
      rw [hroot]
      exact root
    | succ i ih =>
      intro hi
      have hip : i < m := by omega
      let p : Fin m := ⟨i, hip⟩
      have hp : p.val + 1 < m := by simpa [p] using hi
      obtain ⟨ε, hε, shift, _, _, hext, _⟩ := steps p hp
      rcases hext.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hlarge, _⟩
      exact hlarge.trans (ih hip)
  exact fun p => roomAt p.val p.isLt

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
