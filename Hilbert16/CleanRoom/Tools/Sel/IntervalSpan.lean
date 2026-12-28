import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InstructionMatch
import Hilbert16.CleanRoom.IntervalSpan
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.MatchedRows
import Hilbert16.CleanRoom.PositionSlice
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.BlockStores
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
import Hilbert16.CleanRoom.Tools.Sel.MatchedRows
import Hilbert16.CleanRoom.Tools.SelCovers
/-! # The assigned comparisons between two instruction positions, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–281,310–332,439–493`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw a s t : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E W Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {extra : List AnalyticProfile} {h : I.Earlier E} {slot τ : ℕ → ℕ}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

def intervalSpanSel (R : LiftRequest X I L) (fr : Fin kF → Fin X.k) (h : I.Earlier E) (W : Endpoint source)
    (slot : ℕ → ℕ) (pw order accuracy a s : ℕ) (extra : List AnalyticProfile) : Prop :=
  ∃ tail : E.Earlier W,
    W.path.length = E.path.length + s ∧
    (∀ {O : Endpoint source} (dim : I.k = O.k),
      O.StableThrough E (fun j => Fin.cast dim (R.retention.free (fr j)))
        (R.ambientReferenceTransverse ∘ I.indexAt E h) pw →
      O.StableThrough W (fun j => Fin.cast dim (R.retention.free (fr j)))
        (R.ambientReferenceTransverse ∘ I.indexAt W (h.trans tail)) pw) ∧
    ∀ {P : Endpoint source} (V : Segment X I P), W.Earlier P →
      (∀ U : Endpoint source, E.Earlier U → U.Earlier W → R.continuationSel fr V U pw) →
      ∀ σ : ℕ → ℕ, (∀ l ≤ (D.atStep (a + s)).d, σ l = slot l) →
        R.matchedRowsSel fr V σ pw order accuracy extra
          ((D.positions a s).filter Position.storeOrSolve) (P.positions E.path.length s)

theorem blockStoresSel.span (stores : R.blockStoresSel fr h W slot pw order accuracy a s extra) :
    R.intervalSpanSel fr h W slot pw order accuracy a s extra := by
  obtain ⟨step, length, _, stable, pairs⟩ := stores
  refine ⟨step, length, stable, ?_⟩
  intro P V later through σ agree
  exact (pairs V later through σ agree).active

theorem intervalSpanSel.append
    (one : R.intervalSpanSel fr h W slot pw order accuracy a s extra)
    (two : R.intervalSpanSel fr (h.trans one.choose) Z τ pw order accuracy (a + s) t [])
    (kept : ∀ i ≤ (D.atStep (a + s)).d, τ i = slot i)
    (size : (D.atStep (a + s)).d ≤ (D.atStep (a + s + t)).d) :
    R.intervalSpanSel fr h Z τ pw order accuracy a (s + t) extra := by
  obtain ⟨first, length, stable, pairs⟩ := one
  obtain ⟨second, length', stable', pairs'⟩ := two
  refine ⟨first.trans second, by omega, ?_, ?_⟩
  · intro O dim prev
    exact stable' dim (stable dim prev)
  intro P V tail through σ agree
  rw [← Nat.add_assoc] at agree
  have left := pairs V (second.trans tail)
    (fun U start finish => through U start (finish.trans second)) σ
    (fun i hi => (agree i (hi.trans size)).trans (kept i hi))
  have right := pairs' V tail (fun U start finish => through U (first.trans start) finish) σ agree
  rw [D.positions_split, P.positions_split, List.filter_append, ← length]
  exact left.append_plain right

theorem intervalSpanSel.moves
    {q l : ℕ} {u : Space q} {b c : Space l} {M : Space l ≃L[ℝ] Space l}
    (passive : D.instructions[a]? = some (.passive u))
    (swap : D.instructions[a + 1]? = some (.affine b c M))
    (step : E.Earlier W)
    {l' : ℕ} {b' c' : Space l'} {M' : Space l' ≃L[ℝ] Space l'}
    (added : W.instructions = E.instructions ++ [.passive u, .affine b' c' M'])
    (stable : ∀ {O : Endpoint source} (dim : I.k = O.k),
      O.StableThrough E (fun j => Fin.cast dim (R.retention.free (fr j)))
        (R.ambientReferenceTransverse ∘ I.indexAt E h) pw →
      O.StableThrough W (fun j => Fin.cast dim (R.retention.free (fr j)))
        (R.ambientReferenceTransverse ∘ I.indexAt W (h.trans step)) pw) :
    R.intervalSpanSel fr h W slot pw order accuracy a 2 [] := by
  have length := congrArg List.length added
  simp only [Endpoint.instructions, List.length_map, List.length_append, List.length_cons,
    List.length_nil] at length
  refine ⟨step, length, stable, ?_⟩
  intro P V tail through σ agree
  obtain ⟨u₀, one, first, _⟩ := Endpoint.positions_one passive
  obtain ⟨v, two, last, _⟩ := Endpoint.positions_one swap
  have empty : (D.positions a 2).filter Position.storeOrSolve = [] := by
    rw [D.positions_split _ 1 1, one, two]
    simp [Position.storeOrSolve, first, last]
  have atFirst : W.instructions[E.path.length]? = some (.passive u) := by
    rw [added, ← show E.instructions.length = E.path.length from List.length_map _,
      List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have atLast : W.instructions[E.path.length + 1]? = some (.affine b' c' M') := by
    rw [added, ← show E.instructions.length = E.path.length from List.length_map _,
      List.getElem?_append_right (Nat.le_succ _),
      show E.instructions.length.succ - E.instructions.length = 1 by omega]
    rfl
  obtain ⟨p, enter, h₁, _⟩ := tail.position_one atFirst
  obtain ⟨q, exit, h₂, _⟩ := tail.position_one atLast
  rw [empty]
  apply matchedRowsSel.empty
  rw [P.positions_split _ 1 1, enter, exit, List.flatMap_append]
  simp only [List.flatMap_cons, List.flatMap_nil, p.no_sites (by rw [h₁]; rfl),
    q.no_sites (by rw [h₂]; rfl), List.nil_append]

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.blockStoresSel.span
#print axioms Hilbert16.CleanRoom.LiftRequest.intervalSpanSel.append
#print axioms Hilbert16.CleanRoom.LiftRequest.intervalSpanSel.moves
