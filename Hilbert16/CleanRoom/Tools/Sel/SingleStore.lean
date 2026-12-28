import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExecutedStore
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PlacedCalls
import Hilbert16.CleanRoom.PositionSlice
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseExponents
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SingleStore
import Hilbert16.CleanRoom.SlotOrder
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AssignedAt
import Hilbert16.CleanRoom.Tools.Sel.AssignedSlots
import Hilbert16.CleanRoom.Tools.Sel.AssignedStore
import Hilbert16.CleanRoom.Tools.Sel.BlockStores
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
import Hilbert16.CleanRoom.Tools.Sel.MatchSyntax
import Hilbert16.CleanRoom.Tools.Sel.SlotOrder
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.Retest.PrefixSupport
/-! # A single store at a given instruction index, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–281,310–332,439–493`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw a : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U W : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {extra : List AnalyticProfile} {h : I.Earlier E} {slot τ : ℕ → ℕ} {f : U.Expression} {g : E.Expression}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem blockStoresSel.single (step : E.Earlier W) (kept : E.AnchorsKept W step)
    (positive : ∀ᶠ i in atTop, 0 < (R.ambientReferenceTransverse ∘ I.indexAt E h) i)
    (before : D.atStep a = U) (read : D.instructions[a]? = some (.absorb f))
    (size : (D.atStep (a + 1)).d = U.d + 1)
    (added : W.instructions = E.instructions ++ [.absorb g])
    (agree : ∀ l ≤ U.d, τ l = slot l) (last : τ (U.d + 1) = E.d + 1)
    {p : CommonInputs U E R.mode.fresh} (keep : p.retains)
    (calls : R.placedCalls extra f g)
    (uses : ∀ {P : Endpoint source} (F : Segment X I P), R.continuationSel fr F E pw →
      ∀ σ : ℕ → ℕ, (∀ l ≤ U.d, σ l = slot l) →
        R.matchedFormulaSel fr F σ pw order accuracy p f g
          {γ | γ ∈ (f.exposed U.instructions).exponents ∧
            exponentOfCoordinates U.m γ < 0}) :
    R.blockStoresSel fr h W τ pw order accuracy a 1 extra := by
  obtain ⟨q, single, item, atStep, _⟩ := Endpoint.positions_one read
  have eq := atStep.trans before
  clear before
  subst U
  refine (blockStoresSel.empty R h slot pw order accuracy a).append step kept positive single
    atStep size item added ⟨g, rfl⟩ agree last keep calls ?_
  intro P F remain σ same
  exact uses F remain σ (fun l hl => (same _ (Nat.le_succ_of_le hl)).trans (agree l hl))

variable {time : ℕ → ℕ} {B budget depth : ℕ} {hk : I.k = E.k}
  {old : J.Earlier U} {after : U.Earlier D}
  {p : CommonInputs U E R.mode.fresh} {proj : CommonInputs J I 1}

set_option maxHeartbeats 2600000 in

theorem assignedAtSel.write (calculus : Packages.FormulaPacketClosure source)
    (prev : R.assignedAtSel fr h hk old after p proj time slot pw B budget depth)
    (before : D.atStep a = U) (read : D.instructions[a]? = some (.absorb f))
    (admW : Stage.wellFormed E.slots E.anchors g)
    (okW : (E.history.packet g).isSome) (posW : ((E.history.packet g).get okW).Positive)
    (canW : Stage.canStore E.slots E.anchors g okW)
    {small : ℕ} (le : small ≤ budget)
    (charged : R.coveredFormula g)
    (values_sel : R.pairedValuesSel fr h hk p pw B small (U.history.value f) (E.history.value g))
    (calls : R.placedCalls extra f g)
    (uses : ∀ {P : Endpoint source} (F : Segment X I P), R.continuationSel fr F E pw →
      ∀ σ : ℕ → ℕ, (∀ l ≤ U.d, σ l = slot l) →
        R.matchedFormulaSel fr F σ pw order accuracy p f g
          {γ | γ ∈ (f.exposed U.instructions).exponents ∧
            exponentOfCoordinates U.m γ < 0}) :
    let W := (E.history.absorb g admW okW posW canW).endpoint
    let step := (E.history.storeSegment g admW okW posW canW).earlier
    let U' := D.atStep (a + 1)
    ∃ (τ : ℕ → ℕ), (∀ l ≤ U.d, τ l = slot l) ∧ τ (U.d + 1) = E.d + 1 ∧
      U'.d = U.d + 1 ∧ R.blockStoresSel fr h W τ pw order accuracy a 1 extra ∧
      ∃ (old' : J.Earlier U') (after' : U'.Earlier D) (p' : CommonInputs U' W R.mode.fresh),
        R.assignedAtSel fr (h.trans step) hk old' after' p' proj (time ∘ E.indexAt W step)
          τ pw B small depth := by
  have first := D.each_store _ _ read
  rw [before] at first
  obtain ⟨adm, ok, pos, can, next⟩ := first f rfl
  have size : (D.atStep (a + 1)).d = U.d + 1 := by rw [← next]; rfl
  have later := D.atStep_earlier (a + 1)
  rw [← next] at later
  obtain ⟨τ, strict, agree, last⟩ := extend_slots prev.mono (prev.assigned.bound prev.stored)
  let W := (E.history.absorb g admW okW posW canW).endpoint
  let step := (E.history.storeSegment g admW okW posW canW).earlier
  have positive := prev.row.2.2.2.2.2.2.1.mono fun _ hi => hi.1
  refine ⟨τ, agree, last, size, blockStoresSel.single step
    (E.history.absorb_anchorsKept g admW okW posW canW step) positive before read size
    (E.history.absorb_instructions g admW okW posW canW) agree last prev.row.2.2.1 calls uses, ?_⟩
  rw [← next]
  exact ⟨_, later, _, assignedAtSel.append U.history E.history f adm ok pos can g admW okW posW
    canW (after := later) calculus le prev strict agree last charged values_sel⟩

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.blockStoresSel.single
#print axioms Hilbert16.CleanRoom.LiftRequest.assignedAtSel.write
