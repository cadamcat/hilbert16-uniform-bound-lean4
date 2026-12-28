import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.ScheduledEarlierFactors
import Hilbert16.CleanRoom.Calculus.ScheduledEntryRestriction
import Hilbert16.CleanRoom.Calculus.ScheduledFactorCoverage
import Hilbert16.CleanRoom.Calculus.ScheduledSelectedEntry
import Hilbert16.CleanRoom.Calculus.ScheduledSymbolParent
import Hilbert16.CleanRoom.Calculus.ScheduledSymbolParentEntry
import Hilbert16.CleanRoom.Calculus.ScheduledSymbolRequestEntry
import Hilbert16.CleanRoom.Calculus.ScheduledSymbolReserve
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedTailRequests
import Hilbert16.CleanRoom.OwningArrays
/-! # Payment of the retained symbol demands at a solved member

Only the requests with no domain uses and the fixed initial word
are needed from each symbol preparation. Its old request has no
transition. The finite parent and the actual tail are both paid
by the same reservation at the earlier label.
Source: `03-separation.tex:132–147,191–205,1207–1255`,
`04-calculus.tex:95–109,356–402,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {Tag : Type} {m q n k : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {symbols : OwningDerivativeSymbols S.context} {C : PacketCore Tag F (n + q) (Fin.append b u)}
  {clean : Bool} {T T₀ T₁ : Finset (OldItem m q)} {r d : ℕ}
  {β : Option (Fin m) → Bool → Fin m → OldItem m q → ℝ} {bands : List (Bool × Fin m)}

local notation "Idx" => Fin m × Fin q × Bool
local notation "Request" => PacketRequest m (n + q) k (Fin.append b u)

/-- The single-band part of the preparation law used at the symbol
slot. Both inputs have the same derivative words. -/
def SymbolKeepsEntry (symbols : OwningDerivativeSymbols S.context) : Prop :=
  ∀ (a : Idx) (U V : Request) (left : TailRequest a.1 U) (right : TailRequest a.1 V) (p : ℕ),
    0 < p → p < m → a.1.val ≤ p → U.retainedJoins = entryJoin m p →
    U.domainUses = [] → V.domainUses = [] → V.normalizations = ∅ → U.derivatives = V.derivatives →
    (entryItems V).AtEntry U p → (∀ t ∈ V.transitions, p ≤ t.band.val) →
    let s := symbols a.1 (unknownDerivativeSlot n k a.2.1 a.2.2)
    (entryItems (s.demand V right)).AtEntry (withSymbolZeros S.context (s.demand U left)) p

variable {N : ℕ} {c : Space N} {Q : PacketRequest m N k c}

theorem symbolParent_pay (keeps : SymbolKeepsEntry symbols)
    (root : (symbolRootSet symbols C clean).In Q) (held : (symbolParentSet symbols C clean (T₀ ∪ T₁) r).In Q)
    (pos : 0 < r) (small : r < m)
    (a : Idx) (V : Request) (valid : TailRequest a.1 V)
    (empty : V.domainUses = []) (norms : V.normalizations = ∅)
    (words : (symbolParentRequest symbols C clean (T₀ ∪ T₁) r a.1 a.2.1 a.2.2).derivatives = V.derivatives)
    (covered : (entryItems V).AtEntry (symbolParentRequest symbols C clean (T₀ ∪ T₁) r a.1 a.2.1 a.2.2)
      (max r a.1.val))
    (later : ∀ t ∈ V.transitions, max r a.1.val ≤ t.band.val) :
    (entryItems ((symbols a.1 (unknownDerivativeSlot n k a.2.1 a.2.2)).demand V valid)).AtEntry Q r := by
  let L := symbolParent_tail symbols C clean (T₀ ∪ T₁) r a.1 a.2.1 a.2.2
  have source := keeps a _ V L valid (max r a.1.val) (pos.trans_le (le_max_left _ a.1.val))
    (max_lt small a.1.isLt) (le_max_right _ _) rfl rfl empty norms words covered later
  refine (symbol_reserve root held a).atEntry (le_max_left _ _) source ?_
  intro t mem
  obtain ⟨z, hz, eq, _⟩ := (symbols a.1 (unknownDerivativeSlot n k a.2.1 a.2.2)).demand_transitions
    _ _ valid valid t mem
  rw [← eq]
  exact later z hz

theorem symbolTail_payment (keeps : SymbolKeepsEntry symbols)
    (root : (symbolRootSet symbols C clean).In Q) (held : (symbolParentSet symbols C clean (T₀ ∪ T₁) r).In Q)
    (pos : 0 < r) (small : r < m) (h : ProjectsInto T r T₀ T₁)
    (later : ∀ a ∈ bands, r ≤ a.2.val) (β : Option (Fin m) → Bool → Fin m → OldItem m q → ℝ)
    (a : Idx) :
    (entryItems (symbolTailDemand symbols C clean β T bands a)).AtEntry Q r :=
  symbolParent_pay keeps root held pos small a _
    (symbolTailRequest_tail symbols C clean β T bands 0 a.1 a.2.1 a.2.2) rfl rfl rfl
    (symbolRequest_entry symbols C clean a.1 a.2.1 a.2.2 h small β bands)
    (symbolRequest_later a.1 a.2.1 a.2.2 later)

theorem symbolAncestor_payment (keeps : SymbolKeepsEntry symbols)
    (root : (symbolRootSet symbols C clean).In Q) (held : (symbolParentSet symbols C clean (T₀ ∪ T₁) r).In Q)
    (pos : 0 < r) (small : r < m) (h : ProjectsInto T r T₀ T₁) (lt : r < d)
    (a : Idx) :
    (entryItems (symbolParentDemand symbols C clean (T₀ ∪ T) d a)).AtEntry Q r :=
  symbolParent_pay keeps root held pos small a _
    (symbolParent_tail symbols C clean (T₀ ∪ T) d a.1 a.2.1 a.2.2) rfl rfl rfl
    (symbolParent_entry symbols C clean a.1 a.2.1 a.2.2 h small lt) (fun _ mem => (List.not_mem_nil mem).elim)

#print axioms symbolParent_pay
#print axioms symbolTail_payment
#print axioms symbolAncestor_payment

end Hilbert16.CleanRoom.Series
