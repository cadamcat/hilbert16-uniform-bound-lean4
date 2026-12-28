import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.PhysicalSelectedBounds
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.UnboundedVisible
/-! # The root of the leading monomial on a selected literal copy -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {U V : Endpoint source}

/-- Both the scalar samples and the leading monomial root of a unit
on identical calculated fields read the selected old samples. -/
theorem SelectedFields.center_unit {t : ℕ → ℕ} (sel : U.SelectedFields V t) (ht : StrictMono t)
    (i : Fin (U.d+1)) (nz : ¬ (U.slots i).core.tree.array.IsZero) (unit : U.UnitAt i) (l : ℕ) :
    ∃ (j : Fin (V.d+1)) (nz' : ¬ (V.slots j).core.tree.array.IsZero),
      HEq j i ∧ V.UnitAt j ∧ V.samples j = U.samples i ∘ t ∧
      InductionCases.centerScale V j nz' l = InductionCases.centerScale U i nz l ∘ t := by
  obtain ⟨j,same,unit'⟩ := unit.selected_fields ht sel
  obtain ⟨B,H,rfl,_,read,_⟩ := sel
  have eq : j = i := eq_of_heq same
  subst j
  refine ⟨i,nz,HEq.rfl,unit',?_,?_⟩
  · funext a
    change (U.slots i).value (B.point a) = (U.slots i).value (U.anchors.point (t a))
    rw [read]
    rfl
  · funext a
    unfold InductionCases.centerScale Endpoint.leadingSize
    change _ = (U.field.monomial (U.firstExponent i nz) (U.anchors.point (t a))) ^
      (1 / (2 * (l : ℝ)))
    change (U.field.monomial (U.firstExponent i nz) (B.point a)) ^ (1 / (2 * (l : ℝ))) = _
    rw [read]
    rfl

#print axioms SelectedFields.center_unit

end Hilbert16.CleanRoom.Endpoint
