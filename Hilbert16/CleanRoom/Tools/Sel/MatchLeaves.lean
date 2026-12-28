import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.CallMatch
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.DivisorSite
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.MatchLeaves
import Hilbert16.CleanRoom.MatchedSublist
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.CallMatch
import Hilbert16.CleanRoom.Tools.Sel.MatchSyntax
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.Retest.PrefixSupport
/-! # The corresponding leaves of a store, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–281,283–317`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {p : CommonInputs U E R.mode.fresh} {V : Segment X I Z} {slot : ℕ → ℕ}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem matchedFormulaSel.base {i : Fin (U.d + 1)} {j : Fin (E.d + 1)}
    (assigned : slot i.val = j.val) :
    R.matchedFormulaSel fr V slot pw order accuracy p (.base i) (.base j) ∅ := by
  refine ⟨⟨.base assigned⟩, matchedSublist.nil _ _, ?_, fun _ h => False.elim h⟩
  intro l read _
  change i.val = l at read
  rw [← read, assigned]
  rfl

theorem matchedFormulaSel.ordinary (i : Fin U.n) :
    R.matchedFormulaSel fr V slot pw order accuracy p (.ordinary i) (.ordinary (p.ordinary i)) ∅ :=
  ⟨⟨.ordinary i⟩, matchedSublist.nil _ _, fun _ h => False.elim h, fun _ h => False.elim h⟩

theorem matchedFormulaSel.const (c : ℝ) :
    R.matchedFormulaSel fr V slot pw order accuracy p (.const c) (.const c) ∅ :=
  ⟨⟨.const c⟩, matchedSublist.nil _ _, fun _ h => False.elim h, fun _ h => False.elim h⟩

theorem matchedFormulaSel.whole {γ : Space U.m} {v : E.Expression}
    (nonneg : 0 ≤ exponentOfCoordinates U.m γ)
    (op : Nonempty (R.OperandSel fr V slot R.ambientReferenceTransverse pw order accuracy p
      (.monomial γ) v)) :
    R.matchedFormulaSel fr V slot pw order accuracy p (.monomial γ) v {γ} := by
  refine ⟨op, matchedSublist.nil _ _, fun _ h => False.elim h, ?_⟩
  intro ν hν neg
  obtain rfl := Set.mem_singleton_iff.mp hν
  exact (not_lt_of_ge nonneg neg).elim

theorem matchedFormulaSel.inverted {γ : Space U.m} {δ : Space E.m} {H : E.Expression}
    (correct : R.correctsSel fr V R.ambientReferenceTransverse pw order accuracy p γ δ H) :
    R.matchedFormulaSel fr V slot pw order accuracy p (.monomial γ) (.mul H (.monomial δ)) {γ} := by
  refine ⟨⟨.corrected correct⟩, matchedSublist.nil _ _, fun _ h => False.elim h, ?_⟩
  intro ν hν _
  obtain rfl := Set.mem_singleton_iff.mp hν
  exact ⟨δ, H, Or.inl List.mem_cons_self, correct⟩

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.matchedFormulaSel.base
#print axioms Hilbert16.CleanRoom.LiftRequest.matchedFormulaSel.ordinary
#print axioms Hilbert16.CleanRoom.LiftRequest.matchedFormulaSel.const
#print axioms Hilbert16.CleanRoom.LiftRequest.matchedFormulaSel.whole
#print axioms Hilbert16.CleanRoom.LiftRequest.matchedFormulaSel.inverted
