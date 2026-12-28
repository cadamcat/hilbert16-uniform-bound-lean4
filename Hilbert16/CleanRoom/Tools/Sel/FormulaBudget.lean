import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorSets
import Hilbert16.CleanRoom.FormulaBudget
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.BothEstimates
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
import Hilbert16.CleanRoom.Tools.SelCovers
/-! # The finite jet request of a fixed old expression, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–281,309–317,452–461`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw B : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {f g : U.Expression} {S T' : Set (Space U.m)}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

def finiteRequestSel (R : LiftRequest X I L) (fr : Fin kF → Fin X.k) (U : Endpoint source) (pw B order accuracy : ℕ)
    (f : U.Expression) (S : Set (Space U.m)) : Prop :=
  ∀ o ≥ order, ∃ height ≥ o, ∀ b : ℕ, ∃ loss cost : ℕ,
    ∀ a ≥ accuracy, 1 ≤ a → Stage.wellFormed U.slots U.anchors f →
    ∀ {E : Endpoint source} {h : I.Earlier E} {dim : I.k = E.k}
      {p : CommonInputs U E R.mode.fresh} {time : ℕ → ℕ} {slot : ℕ → ℕ},
      Packages.FormulaPacketClosure source → R.openingEquation h time → R.testInputsSel fr h dim p pw →
      ∀ o' ≥ height, ∀ a' ≥ a + cost, ∀ mark : Space U.m → Set (Space U.m),
        (∀ i, R.evaluatesSel fr h dim p slot pw B order accuracy o' a' 0 (.base i) ∅) →
        (∀ γ ∈ S, R.evaluatesSel fr h dim p slot pw B order accuracy o' a' b (.monomial γ) (mark γ)) →
        R.evaluatesSel fr h dim p slot pw B order accuracy o a loss f (factorSets mark S)

namespace finiteRequestSel

theorem base (i : Fin (U.d + 1)) : R.finiteRequestSel fr U pw B order accuracy (.base i) ∅ := by
  intro o _
  refine ⟨o, le_rfl, fun _ => ⟨0, 0, ?_⟩⟩
  intro a _ _ _ E h dim p time slot calc₀ eq test o' ho a' ha mark inputs _
  rw [factorSets.empty]
  exact (inputs i).weaken calc₀ eq test ho ha le_rfl

theorem ordinary (i : Fin U.n) : R.finiteRequestSel fr U pw B order accuracy (.ordinary i) ∅ := by
  intro o _
  refine ⟨o, le_rfl, fun _ => ⟨0, 0, ?_⟩⟩
  intro a _ _ _ E h dim p time slot calc₀ eq test _ _ _ _ mark _ _
  rw [factorSets.empty]
  exact evaluatesSel.ordinary calc₀ eq test i

theorem const (c : ℝ) : R.finiteRequestSel fr U pw B order accuracy (.const c) ∅ := by
  intro o _
  refine ⟨o, le_rfl, fun _ => ⟨0, 0, ?_⟩⟩
  intro a _ _ _ E h dim p time slot calc₀ eq test _ _ _ _ mark _ _
  rw [factorSets.empty]
  exact evaluatesSel.const calc₀ eq test c

theorem monomial (γ : Space U.m) : R.finiteRequestSel fr U pw B order accuracy (.monomial γ) {γ} := by
  intro o _
  refine ⟨o, le_rfl, fun b => ⟨b, 0, ?_⟩⟩
  intro a _ _ _ E h dim p time slot calc₀ eq test o' ho a' ha mark _ charges
  rw [factorSets.single]
  exact (charges γ (Set.mem_singleton _)).weaken calc₀ eq test ho ha le_rfl

theorem add (left : R.finiteRequestSel fr U pw B order accuracy f S)
    (right : R.finiteRequestSel fr U pw B order accuracy g T') :
    R.finiteRequestSel fr U pw B order accuracy (.add f g) (S ∪ T') := by
  intro o ho
  obtain ⟨n, hn, l⟩ := left o ho
  obtain ⟨m, hm, r⟩ := right o ho
  refine ⟨max n m, by omega, fun b => ?_⟩
  obtain ⟨x, i, l⟩ := l b
  obtain ⟨y, j, r⟩ := r b
  refine ⟨max x y, max i j, ?_⟩
  intro a ha one valid E h dim p time slot calc₀ eq test o' high a' paid mark inputs charges
  rw [factorSets.union]
  exact evaluatesSel.add calc₀ eq test
    (l a ha one valid.1 calc₀ eq test o' (by omega) a' (by omega) mark inputs (fun γ hγ => charges γ (.inl hγ)))
    (r a ha one valid.2 calc₀ eq test o' (by omega) a' (by omega) mark inputs (fun γ hγ => charges γ (.inr hγ)))

theorem mul (sep : separated f g) (left : R.finiteRequestSel fr U pw B order accuracy f S)
    (right : R.finiteRequestSel fr U pw B order accuracy g T') :
    R.finiteRequestSel fr U pw B order accuracy (.mul f g) (S ∪ T') := by
  intro o ho
  obtain ⟨n, hn, l⟩ := left o ho
  obtain ⟨m, hm, r⟩ := right o ho
  refine ⟨max n m, by omega, fun b => ?_⟩
  obtain ⟨x, i, l⟩ := l b
  obtain ⟨y, j, r⟩ := r b
  refine ⟨x + y, max x y + max i j, ?_⟩
  intro a ha one valid E h dim p time slot calc₀ eq test o' high a' paid mark inputs charges
  rw [factorSets.union]
  exact evaluatesSel.mul calc₀ eq test sep
    (l (a + max x y) (by omega) (by omega) valid.1 calc₀ eq test o' (by omega) a' (by omega)
      mark inputs (fun γ hγ => charges γ (.inl hγ)))
    (r (a + max x y) (by omega) (by omega) valid.2 calc₀ eq test o' (by omega) a' (by omega)
      mark inputs (fun γ hγ => charges γ (.inr hγ)))

end finiteRequestSel

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.finiteRequestSel.base
#print axioms Hilbert16.CleanRoom.LiftRequest.finiteRequestSel.ordinary
#print axioms Hilbert16.CleanRoom.LiftRequest.finiteRequestSel.const
#print axioms Hilbert16.CleanRoom.LiftRequest.finiteRequestSel.monomial
#print axioms Hilbert16.CleanRoom.LiftRequest.finiteRequestSel.add
#print axioms Hilbert16.CleanRoom.LiftRequest.finiteRequestSel.mul
