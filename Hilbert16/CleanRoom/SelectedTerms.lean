import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.CleanRoom.SymbolTerms
import Hilbert16.CleanRoom.ScaleTerms
/-! # Finite operands for the selected independent derivative -/

noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.LocalElimination
open Hilbert16.RetestCompatibility.DerivativePassive

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b)

/-- Descend through the flag. At a dependent index, the symbol
calculation uses precisely the tails already selected at later
indices. Source: `04-calculus.tex:356–390`. -/
theorem AtlasTerms.owning_tail (D : PacketData C) (i : Fin m)
    (slot : ComplexDerivativeSlot (n+k)) :
    AtlasTerms C (retainedOwningTail C D i slot).atlas := by
  by_cases free : i ∈ Set.range F.freeNode
  · rw [retainedOwningTail_free C D i slot free]
    exact AtlasTerms.selectedFree C D i slot free
  · have hi := dependent_has_next i free
    rw [retainedOwningTail_dependent C D i slot hi free]
    apply AtlasTerms.dependent C D i hi slot (fun q _ s => retainedOwningTail C D q s)
      (SeriesTerms.scale_series C D i hi) (retainedLaterSources C D i hi slot) _ free
    intro q hq
    exact AtlasTerms.owning_tail D q slot
termination_by m - i.val
decreasing_by
  have le : i.val + 1 ≤ q.val := Fin.le_iff_val_le_val.mp hq
  have := i.isLt
  have := q.isLt
  omega

/-- At each label fix a finite list before choosing the path and
the two determinations. The keys have the depth of that label.
Source: `04-calculus.tex:95–109,245–268,356–402`. -/
theorem selected_derivative_terms (law : ComplexDatumLaw C) (i : ComplexDerivativeSlot (n+k)) :
    AtlasTerms C (complexDerivative C law i).toPacketAtlas :=
  derivative_terms C law i fun j => AtlasTerms.owning_tail C law.choose j i

end Hilbert16.CleanRoom.Calculation
