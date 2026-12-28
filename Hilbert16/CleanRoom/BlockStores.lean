import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.AssignedInstructions
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaStep
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InstructionMatch
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.MatchSyntax
import Hilbert16.CleanRoom.MatchedRows
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PlacedCalls
import Hilbert16.CleanRoom.PositionSlice
import Hilbert16.CleanRoom.PositionStore
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SelectedPositions
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StableSlice
import Hilbert16.CleanRoom.StableStep
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.Retest.PrefixSupport
/-! # The stores between insertion and the square solve

The number and order of stores are fixed by the old
calculation. The new expressions have the indices of
the actual slots available when they are formed.
Source: `05-elimination.tex:264–281,310–332,528–573`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r order accuracy pw a s : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E W Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier E} {slot τ : ℕ → ℕ}

def blockStores (R : LiftRequest X I L) (h : I.Earlier E) (W : Endpoint source)
    (slot : ℕ → ℕ) (pw order accuracy a s : ℕ) (extra : List AnalyticProfile) : Prop :=
  ∃ tail : E.Earlier W,
    W.path.length = E.path.length + s ∧
    (∀ i < s, ∃ f : PacketFormula (E.d + i + 1) E.n E.m E.k,
      W.instructions[E.path.length + i]? = some (.absorb f)) ∧
    (∀ {O : Endpoint source} (dim : I.k = O.k),
      O.StableThrough E (fun j => Fin.cast dim (R.retention.free j))
        (R.ambientReferenceTransverse ∘ I.indexAt E h) pw →
      O.StableThrough W (fun j => Fin.cast dim (R.retention.free j))
        (R.ambientReferenceTransverse ∘ I.indexAt W (h.trans tail)) pw) ∧
    ∀ {Z : Endpoint source} (V : Segment X I Z), W.Earlier Z →
      (∀ U : Endpoint source, E.Earlier U → U.Earlier W → R.continuation V U pw) →
      ∀ σ : ℕ → ℕ, (∀ l ≤ (D.atStep (a + s)).d, σ l = slot l) →
        R.matchedRows V σ pw order accuracy extra
          (D.positions a s) (Z.positions E.path.length s)

theorem blockStores.empty (R : LiftRequest X I L) (h : I.Earlier E) (slot : ℕ → ℕ)
    (pw order accuracy a : ℕ) :
    R.blockStores h E slot pw order accuracy a 0 [] :=
  ⟨.inl rfl, rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim, fun _ stable => stable,
    fun _ _ _ _ _ => matchedRows.empty rfl⟩

set_option maxHeartbeats 2300000 in
theorem blockStores.append {extra : List AnalyticProfile}
    (prior : R.blockStores h W slot pw order accuracy a s [])
    (step : W.Earlier Z) (kept : W.AnchorsKept Z step)
    (positive : ∀ᶠ i in atTop, 0 < (R.ambientReferenceTransverse ∘ I.indexAt W (h.trans prior.choose)) i)
    {q : Position source (D.n + D.k)}
    (one : D.positions (a + s) 1 = [q]) (before : q.before = D.atStep (a + s))
    (size : (D.atStep (a + (s + 1))).d = q.before.d + 1)
    {f : q.before.Expression} (store : q.instruction = .absorb f)
    {g : W.Expression} (added : Z.instructions = W.instructions ++ [.absorb g])
    (typed : ∃ v : PacketFormula (E.d + s + 1) E.n E.m E.k, Instruction.absorb g = .absorb v)
    (agree : ∀ l ≤ q.before.d, τ l = slot l) (last : τ (q.before.d + 1) = W.d + 1)
    {p : CommonInputs q.before W R.mode.fresh} (keep : p.retains)
    (calls : R.placedCalls extra f g)
    (uses : ∀ {P : Endpoint source} (F : Segment X I P), R.continuation F W pw →
      ∀ σ : ℕ → ℕ, (∀ l ≤ q.before.d + 1, σ l = τ l) →
        R.matchedFormula F σ pw order accuracy p f g
          {γ | γ ∈ (f.exposed q.before.instructions).exponents ∧
            exponentOfCoordinates q.before.m γ < 0}) :
    R.blockStores h Z τ pw order accuracy a (s + 1) extra := by
  obtain ⟨tail, length, stores, stable, matches'⟩ := prior
  have count := Endpoint.one_step_length added
  have atLast : Z.instructions[W.path.length]? = some (.absorb g) := by
    rw [added, ← show W.instructions.length = W.path.length from List.length_map _,
      List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  refine ⟨tail.trans step, by omega, ?_, ?_, ?_⟩
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt | rfl
    · obtain ⟨v, eq⟩ := stores i lt
      exact ⟨v, (step.instruction_at eq).1⟩
    · obtain ⟨v, eq⟩ := typed
      exact ⟨v, by rw [← length, atLast, eq]⟩
  · intro O dim previous U init final hk
    have result : O.StableThrough W (fun j => Fin.cast dim (R.retention.free j))
        (R.ambientReferenceTransverse ∘ I.indexAt W (h.trans tail)) pw := stable dim previous
    rw [Endpoint.indexAt_trans (h.trans tail) step]
    exact result.extend_kept kept count.le positive init final hk
  · intro P V next through σ same
    have previous := matches' V (step.trans next)
      (fun U first endU => through U first (endU.trans step)) σ (by
        intro l hl
        rw [← before] at hl
        exact (same l (by rw [size]; omega)).trans (agree l hl))
    obtain ⟨w, item, ins, atW⟩ := next.position_one atLast
    rw [step.atStep_length] at atW
    rw [D.positions_split, P.positions_split, one, ← length, item]
    rw [size] at same
    have path : q ∈ D.path := (D.positions_sublist (a + s) 1).subset (by rw [one]; exact List.mem_cons_self)
    have link : R.instructionMatch V σ pw order accuracy q w :=
      instructionMatch.of_store keep store atW ins
        ((same _ le_rfl).trans last) (uses V (through W tail step) σ same)
    exact previous.append (matchedRows.store link path store atW ins calls)

#print axioms blockStores.empty
#print axioms blockStores.append

end Hilbert16.CleanRoom.LiftRequest
