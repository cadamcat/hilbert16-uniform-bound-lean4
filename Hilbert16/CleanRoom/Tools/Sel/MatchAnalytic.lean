import Hilbert16.Blueprint.Controls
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
import Hilbert16.CleanRoom.MatchAnalytic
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
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.Retest.PrefixSupport
/-! # The corresponding operands of an analytic expression, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–281,310–332,452–493`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw s : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {p : CommonInputs U E R.mode.fresh} {V : Segment X I Z} {slot : ℕ → ℕ}
  {G : ComplexSpace s → ℂ} {O : Set (ComplexSpace s)}
  {fs : Fin s → U.Expression} {gs : Fin s → E.Expression} {S : Fin s → Set (Space U.m)}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem matchedFormulaSel.analytic
    (args : ∀ i, R.matchedFormulaSel fr V slot pw order accuracy p (fs i) (gs i) (S i))
    (exactCall : R.compareArgumentsSel fr V R.ambientReferenceTransverse pw order accuracy
      ⟨U, ⟨s, G, O, fs⟩⟩ ⟨E, ⟨s, G, O, gs⟩⟩ (OrderIso.refl _).toOrderEmbedding)
    (matchCall : R.callMatchSel fr V U E pw order accuracy ⟨s, G, O, fs⟩ ⟨s, G, O, gs⟩) :
    R.matchedFormulaSel fr V slot pw order accuracy p (.analytic s G O fs) (.analytic s G O gs)
      (⋃ i, S i) := by
  refine ⟨⟨.analytic _ exactCall (fun i => (args i).1.some)⟩, ?_, ?_, ?_⟩
  · exact (matchedSublist.family (fun i => (fs i).calls) (fun i => (gs i).calls)
      (fun i => (args i).2.1)).append (matchedSublist.singleton matchCall)
  · intro j read unnamed
    obtain ⟨i, hi⟩ := read
    exact ⟨i, (args i).2.2.1 j hi unnamed⟩
  · intro γ mem neg
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp mem
    refine (args i).factor (z := .analytic s G O gs) ?_ γ hi neg
    intro x hx
    exact List.mem_cons_of_mem _ (List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, hx⟩)

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.matchedFormulaSel.analytic
