import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.ComparedHistorySolve
import Hilbert16.CleanRoom.Tools.ComparedHistoryStore
import Hilbert16.CleanRoom.Tools.ComparedInputComposition
import Hilbert16.CleanRoom.Tools.SelectedFieldsComposition
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.StageCommonAlong
/-! # Selecting the two ends of a corresponding calculation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {U U' U'' V V' V'' : Endpoint source}

/-- The selected copy of a corresponding stage preserves its literal
new fields and the comparison with the old field on common inputs. -/
theorem ComparedFieldsAt.select {x : ℕ → Space (U.n+U.k)} {t s : ℕ → ℕ}
    (cmp : U.ComparedFieldsAt U' x t) (sel : U'.SelectedFields U'' s) :
    U.ComparedFieldsAt U'' (x ∘ s) (t ∘ s) := by
  obtain ⟨Tag,Z,B,H,rfl,free,points,clock,common⟩ := cmp
  obtain ⟨B',H',rfl,free',points',clock'⟩ := sel
  refine ⟨Tag,Z,B',H',rfl,free'.trans free,?_,?_,common⟩
  · change B'.point = B.point ∘ s at points'
    rw [points',points]
  · rw [clock',clock]
    rfl

/-- Replaying the same new fields and exactly the same new input map
on a selected clock preserves their common-regime comparison with
the old calculated input map. -/
theorem InputMapsAlong.selectedCopies {h : U.Earlier V} {g : U'.Earlier V'}
    {g' : U''.Earlier V''} {t s : ℕ → ℕ} (cmp : InputMapsAlong h g)
    (first : U'.SelectedFields U'' t) (last : V'.SelectedFields V'' s)
    (map : HEq (U''.inputAt V'' g') (U'.inputAt V' g)) : InputMapsAlong h g' := by
  obtain ⟨A',H',rfl,_,_,_⟩ := first
  obtain ⟨B',K',rfl,_,_,_⟩ := last
  obtain ⟨e,d,cmp⟩ := cmp
  refine ⟨e,d,?_⟩
  intro W
  rw [eq_of_heq map]
  exact cmp W

#print axioms ComparedFieldsAt.select
#print axioms InputMapsAlong.selectedCopies

end Hilbert16.CleanRoom.Endpoint
