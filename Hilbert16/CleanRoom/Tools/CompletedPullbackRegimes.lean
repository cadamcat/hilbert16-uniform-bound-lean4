import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RestrictionRegimePullback
/-! # A common regime on all completed pullback points -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- The actual input maps of all chronological prefixes can be tested
on one further cofinal selection of the completed regime. Each
pullback is a genuine regime of its own fixed fields. -/
theorem common_pullback_regimes (E : Endpoint source) (W : PacketRegimeWitness E.field.core) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ j ≤ E.path.length,
      RegimeAt (E.atStep j).field.core ((E.atStep j).inputAt E (E.atStep_earlier j) ∘ W.point ∘ t) := by
  have choose (l : ℕ) (hl : l ≤ E.path.length) :
      ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ j ≤ l,
        RegimeAt (E.atStep j).field.core ((E.atStep j).inputAt E (E.atStep_earlier j) ∘ W.point ∘ t) := by
    induction l with
    | zero =>
      obtain ⟨t,ht,reg⟩ := E.regime_pullback_at W 0 hl
      refine ⟨t,ht,fun j hj => ?_⟩
      obtain rfl : j=0 := by omega
      exact reg
    | succ l ih =>
      obtain ⟨t,ht,earlier⟩ := ih (by omega)
      obtain ⟨s,hs,last⟩ := E.regime_pullback_at (reindex W t ht) (l+1) hl
      refine ⟨t ∘ s,ht.comp hs,fun j hj => ?_⟩
      by_cases le : j ≤ l
      · obtain ⟨B,hB⟩ := earlier j le
        exact ⟨reindex B s hs,congrArg (· ∘ s) hB⟩
      · obtain rfl : j=l+1 := by omega
        exact last
  exact choose E.path.length le_rfl

#print axioms common_pullback_regimes

end Hilbert16.CleanRoom.Endpoint
