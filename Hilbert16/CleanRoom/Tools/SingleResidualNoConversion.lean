import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Tools.AffineInsertionShape
import Hilbert16.CleanRoom.Tools.SingleResidualTrace
import Hilbert16.FlagSequences.Extensions
import Hilbert16.FlagSequences.LogarithmInsertion
/-! Once the ordinary residual is introduced, there are no remaining
unprotected free nodes. The rest of the saturation is a selection
and introduces no additional ordinary or scale slots. Source:
`02-flags.tex:159–188`, `05-elimination.tex:138–155`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FlagSequences.SingleResidualTrace

open Hilbert16.Blueprint

variable {m k n : ℕ} {F : FlagSignature m k} {A : OrdinaryFlag F n}

/-- A trace with no current free residual contains no conversion.
Both retained coordinate maps are surjective. -/
theorem noConversion {E : RetainingExtension A} {start : Option (Fin k)}
    {last : Option (Fin E.freeCount)} (trace : SingleResidualTrace start E last) :
    start = none → last = none ∧ Function.Surjective E.oldNode ∧ Function.Surjective E.retainedOrdinary := by
  induction trace with
  | refl A start => exact fun h => ⟨h,fun j => ⟨j,rfl⟩,fun j => ⟨j,rfl⟩⟩
  | restrict A start s hs => exact fun h => ⟨h,fun j => ⟨j,rfl⟩,fun j => ⟨j,rfl⟩⟩
  | bounded I shape all => intro h; cases h
  | free I shape child fresh only => intro h; cases h
  | trans first second ihBefore ihAfter =>
    intro h
    obtain ⟨middle,nodes,ordinary⟩ := ihBefore h
    obtain ⟨last,nodes',ordinary'⟩ := ihAfter middle
    exact ⟨last,nodes'.comp nodes,ordinary'.comp ordinary⟩

#print axioms noConversion

end Hilbert16.FlagSequences.SingleResidualTrace
