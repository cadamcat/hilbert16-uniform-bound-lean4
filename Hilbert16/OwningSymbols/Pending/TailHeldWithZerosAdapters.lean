import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.AncestorsAnnounced
import Hilbert16.OwningSymbols.ChildAncestorProjectionCheck
import Hilbert16.OwningSymbols.FiniteRequestHeld
import Hilbert16.OwningSymbols.Pending.BandHeldRead
import Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes
import Hilbert16.OwningSymbols.Pending.BandTailHeldEntries
import Hilbert16.OwningSymbols.Pending.BandTailHeldWithZeros
import Hilbert16.OwningSymbols.Tails
import Hilbert16.OwningSymbols.WordsItemsKept
/-! # Held preparation on a finite request with reserved zeros

Source: 03-separation.tex:132–147 and 04-calculus.tex:141–158,280–304.
-/

set_option autoImplicit false

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint
open private OwnedEntryPrefixesAt.monoEarlier from Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
  {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}

/-- A preparation already preserving its own held requests also preserves
them with the same core's zero items available. -/
theorem PacketTailCore.HeldRequestLaws.withFixedZeros {T : PacketTailCore C D p π g}
    (laws : T.HeldRequestLaws) : T.HeldWithZeros := by
  refine ⟨?_, ?_, ?_, laws.terminal, ?_⟩
  · intro L R hL hR onlyMain kept announced
    exact heldItemsCovered_refine_left (withZeros_refines C _) rfl
      (laws.covered hL hR onlyMain kept announced)
  · intro L R hL hR onlyMain kept _ j joined main input
    exact OwnedEntryPrefixesAt.monoEarlier (laws.entriesAt hL hR onlyMain kept joined main input)
      (withZeros_refines C _)
  · intro R hR l mem earlier
    exact (not_lt_of_ge (laws.labels R hR l mem) earlier).elim
  · intro R hR u mem earlier
    exact Or.inr (laws.earlierUses R hR u mem earlier)

/-- The owning-symbol request begins without explicit uses. Its preparation
passes both guards with the fixed reservation on the earlier side. -/
theorem PacketTailCore.HeldWithZeros.of_emptyUses {T : PacketTailCore C D p π g}
    (laws : T.HeldWithZeros) {L R : PacketRequest m n k b}
    (hL : PrefixTailRequest p π L) (hR : PrefixTailRequest p π R)
    (empty : R.domainUses = []) (kept : WordsItemsKept L R)
    (input : HeldOwnedEntryPrefixes L R) :
    HeldItemsCovered (withZeros C (T.demand L hL)) (T.demand R hR) ∧
      HeldOwnedEntryPrefixes (withZeros C (T.demand L hL)) (T.demand R hR) := by
  have noUse (u : PacketDomainUse m) (used : u ∈ R.domainUses) : False :=
    List.not_mem_nil (empty ▸ used)
  have onlyMain : ∀ u ∈ R.domainUses, u.backgroundNode = none :=
    fun u used => (noUse u used).elim
  have main (j : Fin m) (joined : j ∈ L.retainedJoins) : HeldMainEntryPrefixesAt j L R := by
    intro a chosen
    have same := Finset.mem_singleton.mp chosen
    subst a
    exact ⟨(input j joined).1, fun u used _ _ _ => (noUse u used).elim, (input j joined).2.2⟩
  have covered := laws.covered hL hR onlyMain kept (fun j joined _ => main j joined)
  refine ⟨covered, ?_⟩
  intro j joined
  have earlier : j ∈ L.retainedJoins := (T.demand_loose L hL).retainedJoins ▸ joined
  exact laws.entries hL hR onlyMain kept covered j earlier (main j earlier) (input j earlier)

#print axioms PacketTailCore.HeldRequestLaws.withFixedZeros
#print axioms PacketTailCore.HeldWithZeros.of_emptyUses

end Hilbert16.OwningSymbols
