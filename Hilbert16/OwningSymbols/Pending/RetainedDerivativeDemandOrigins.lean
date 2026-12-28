import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.DerivAtlasDef
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.Pending.BandTailHeldWithZeros
import Hilbert16.OwningSymbols.Pending.BandTerminalOrigins
import Hilbert16.OwningSymbols.Pending.BandUseOrigins
import Hilbert16.OwningSymbols.Pending.DerivRequests
import Hilbert16.OwningSymbols.Pending.RetainedOperandOrigins
import Hilbert16.OwningSymbols.SymbolConversion
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
/-! # Origins of the finite derivative demand

Source: 03-separation.tex:132–147 and 04-calculus.tex:141–158,280–304,356–402.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
  {g : Bool → LiftedFunction Tag (n + k)}

/-- The selected derivative demand inherits its earlier item and terminal
origins from its actual prepared operands. -/
theorem derivLeafDemand_itemOrigins (T : PacketTailCore C D p π g)
    (slot : ComplexDerivativeSlot (n + k)) (σ : ∀ q : Fin m, p ≤ q → SymbolTail C D q slot)
    (tail : T.HeldWithZeros) (symbols : ∀ q h, (σ q h).toPacketTailCore.HeldWithZeros)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) :
    let A := derivLeafDemand T slot (fun q h => (σ q h).toSymbol) R hR
    (∀ l ∈ A.labels, l.2.1.val < p.val → l ∈ fixedZeroLabels m) ∧
      TerminalLabelsFrom R A ∧
      (∀ u ∈ A.domainUses, u.owner < p → u ∈ fixedZeroUses C ∨
        ∃ v ∈ R.domainUses, v.owner = u.owner ∧ v.region = u.region) := by
  let S := fun q h => (σ q h).toSymbol
  let V := symAtlas T.atlas S
  let spec := derivRequestSpec T.atlas V p π slot
  let good (W : PacketRequest m n k b) : Prop :=
    (∀ l ∈ W.labels, l.2.1.val < p.val → l ∈ fixedZeroLabels m) ∧
      TerminalLabelsFrom R W ∧
      (∀ u ∈ W.domainUses, u.owner < p → u ∈ fixedZeroUses C ∨
        ∃ v ∈ R.domainUses, v.owner = u.owner ∧ v.region = u.region)
  have merge {X Y : PacketRequest m n k b} (left : good X) (right : good Y) : good (unionReq X Y) := by
    refine ⟨?_, ?_, ?_⟩
    · intro l used earlier
      exact (Finset.mem_union.mp used).elim (fun old => left.1 l old earlier) (fun new => right.1 l new earlier)
    · intro ⟨l, used, terminal⟩
      exact (Finset.mem_union.mp used).elim (fun old => left.2.1 ⟨l, old, terminal⟩)
        (fun new => right.2.1 ⟨l, new, terminal⟩)
    · intro u used earlier
      exact (List.mem_append.mp used).elim (fun old => left.2.2 u old earlier) (fun new => right.2.2 u new earlier)
  have original : good (tailRequested p π R) :=
    ⟨fun l mem earlier => (not_lt_of_ge (tailRequested_labelsAtOrAfter hR l mem) earlier).elim,
      tailRequested_terminalLabelsFrom p π R, fun u used _ => Or.inr ⟨u, used, rfl, rfl⟩⟩
  have transportOrigin {W : PacketRequest m n k b} (origin : EarlierUsesFrom p R W)
      {u : PacketDomainUse m} (earlier : u.owner < p)
      (source : ∃ v ∈ W.domainUses, v.owner = u.owner ∧ v.region = u.region) :
      ∃ v ∈ R.domainUses, v.owner = u.owner ∧ v.region = u.region := by
    obtain ⟨v, paid, sameOwner, sameRegion⟩ := source
    obtain ⟨w, used, owner, region⟩ := origin v paid (sameOwner.symm ▸ earlier)
    exact ⟨w, used, owner.trans sameOwner, region.trans sameRegion⟩
  have tailDemand : good (derivTailDemand T slot S R hR) := by
    let W := derivTailRequest T.atlas V p π slot R
    have valid := spec.tail R hR
    refine ⟨tail.earlierLabels W valid, ?_, ?_⟩
    · exact fun terminal => derivTailRequest_terminalLabelsFrom T.atlas V slot (tail.terminal W valid terminal)
    · intro u used earlier
      exact (tail.earlierUses W valid u used earlier).imp id
        (transportOrigin (derivTailRequest_earlierUsesFrom T.atlas V slot hR) earlier)
  have symbolDemand (q : {q : Fin m // q ∈ bandsFrom p}) : good (symbolDemandAt T slot S R q) := by
    have after := mem_bandsFrom q.2
    let W := derivSymbolRequest T.atlas V p π q.1 R
    have valid := TailRequest.toPrefix (spec.symbol q.1 after R)
    have laws := symbols q.1 after
    refine ⟨?_, ?_, ?_⟩
    · intro l used earlier
      exact laws.earlierLabels W valid l used (earlier.trans_le (Fin.le_iff_val_le_val.mp after))
    · exact fun terminal => derivSymbolRequest_terminalLabelsFrom T.atlas V (laws.terminal W valid terminal)
    · intro u used earlier
      exact (laws.earlierUses W valid u used (earlier.trans_le after)).imp id
        (transportOrigin (derivSymbolRequest_earlierUsesFrom T.atlas V after) earlier)
  have folded (qs : List {q : Fin m // q ∈ bandsFrom p}) :
      good (qs.foldr (fun q acc => unionReq (symbolDemandAt T slot S R q) acc) (tailRequested p π R)) := by
    induction qs with
    | nil => exact original
    | cons q qs ih => exact merge (symbolDemand q) ih
  exact merge (merge original tailDemand) (folded (bandsFrom p).attach.toList)

#print axioms derivLeafDemand_itemOrigins

end Hilbert16.OwningSymbols
