import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.CleanRoom.Calculus.ScheduledRetainedEntry
import Hilbert16.CleanRoom.Calculus.ScheduledSymbolFixed
/-! # Entering prefixes at the selected unknown-coordinate slots

The symbol requests contain no domain uses. The main prefix condition
therefore follows from the listed labels and transitions alone.
Source: `03-separation.tex:132–147,191–205,1207–1255`,
`04-calculus.tex:141–158,356–402,1010–1075`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OwningSymbols
open Hilbert16.RetestCompatibility.DerivativePassive Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u}

theorem contextSymbols_keepsEntry (S : RealSquarePacketSystem P) : SymbolKeepsEntry (contextSymbols S) := by
  apply SymbolPreparationKeeps.entry
  apply symbolPreparation_of_retained
  intro i x im L Q left right _ noUses kept _
  let slot := unknownDerivativeSlot n k x im
  let T := (retainedOwningTail S.context S.contextData i slot).toPacketTailCore
  have receipts : T.HeldWithZeros := (retainedOwningTail_receipts S.context S.contextData i slot).1
  have main (j : Fin m) (hj : j ∈ L.retainedJoins) : HeldMainEntryPrefixesAt j L Q := by
    intro j' mem
    have eq : j' = j := Finset.mem_singleton.mp mem
    subst j'
    obtain ⟨labels, _, transitions⟩ := kept.entries j hj
    exact ⟨labels, fun u used => by simp [noUses] at used, transitions⟩
  have uses : ∀ u ∈ Q.domainUses, u.backgroundNode = none := by simp [noUses]
  have items := receipts.covered left right uses kept.wordsItems (fun j hj _ => main j hj)
  apply prepared_symbol_items
  refine ⟨items, ?_⟩
  intro j joined
  have hj : j ∈ L.retainedJoins := (T.demand_loose L left).retainedJoins ▸ joined
  exact receipts.entries left right uses kept.wordsItems items j hj (main j hj) (kept.entries j hj)

end Hilbert16.CleanRoom.Series
