import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.CallEvaluation
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaStep
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.BothArithmetic
import Hilbert16.CleanRoom.Tools.Sel.BothCoordinate
import Hilbert16.CleanRoom.Tools.Sel.BothEstimates
import Hilbert16.CleanRoom.Tools.Sel.CallEvaluation
import Hilbert16.CleanRoom.Tools.Sel.CompareAdmit
import Hilbert16.CleanRoom.Tools.Sel.GeneratorRoom
import Hilbert16.CleanRoom.Tools.Sel.HitRoom
import Hilbert16.CleanRoom.Tools.Sel.MatchLeaves
import Hilbert16.CleanRoom.Tools.Sel.MatchSyntax
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.UnitComparison
/-! # A formula in a partial Taylor calculation, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–332,383–400,425–435,439–493`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw B o a b₁ b₂ : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {p : CommonInputs U E R.mode.fresh} {V : Segment X I Z} {slot : ℕ → ℕ}
  {time : ℕ → ℕ} {h : I.Earlier E} {dim : I.k = E.k}
  {f g : U.Expression} {S T' : Set (Space U.m)}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

/-- A continuation of a lift whose stable slice holds only the chosen family of
the free inputs of the base. -/
def continuationSel (R : LiftRequest X I L) (fr : Fin kF → Fin X.k) (V : Segment X I Z) (E : Endpoint source)
    (pw : ℕ) : Prop :=
  (∃ t, R.orderedThrough V t) ∧ E.Earlier Z ∧
  ∃ (W : Endpoint source) (hk : I.k = W.k), I.Earlier W ∧ W.Earlier E ∧
    W.StableThrough Z (fun j => Fin.cast hk (V.retention.free (fr j)))
      (V.hitScale R.ambientReferenceTransverse) pw

def evaluatesSel (R : LiftRequest X I L) (fr : Fin kF → Fin X.k) (h : I.Earlier E) (dim : I.k = E.k)
    (p : CommonInputs U E R.mode.fresh) (slot : ℕ → ℕ) (pw B order accuracy o a loss : ℕ)
    (f : U.Expression) (S : Set (Space U.m)) : Prop :=
  ∃ g : E.Expression, (Stage.wellFormed E.slots E.anchors g ∧ R.coveredFormula g ∧ R.carriesCalls h f g) ∧
    R.bothEstimatesSel fr h dim p pw B o a loss (U.history.value f) (E.history.value g) ∧
    ∀ {Z : Endpoint source} (V : Segment X I Z), R.continuationSel fr V E pw →
      ∀ τ : ℕ → ℕ, (∀ j ≤ U.d, τ j = slot j) → R.matchedFormulaSel fr V τ pw order accuracy p f g S

variable (calculus : Packages.FormulaPacketClosure source)
  (equation : R.openingEquation h time) (test : R.testInputsSel fr h dim p pw)

theorem evaluatesSel.base {i : Fin (U.d + 1)} {j : Fin (E.d + 1)} (same : slot i.val = j.val)
    (both : R.bothEstimatesSel fr h dim p pw B o a 0 (U.slots i).value (E.slots j).value) :
    R.evaluatesSel fr h dim p slot pw B order accuracy o a 0 (.base i) ∅ :=
  ⟨.base j, ⟨trivial, coveredFormula.base, carriesCalls.empty rfl rfl⟩, both, fun _ _ _ eq =>
    matchedFormulaSel.base ((eq i.val (Nat.le_of_lt_succ i.isLt)).trans same)⟩

include calculus equation test

theorem evaluatesSel.weaken {o' a' l : ℕ} (prev : R.evaluatesSel fr h dim p slot pw B order accuracy o a b₁ f S)
    (ho : o' ≤ o) (ha : a' ≤ a) (hl : b₁ ≤ l) :
    R.evaluatesSel fr h dim p slot pw B order accuracy o' a' l f S := by
  obtain ⟨v, valid, both, uses⟩ := prev
  exact ⟨v, valid, both.weaken calculus equation test ho ha hl, uses⟩

theorem evaluatesSel.ordinary (i : Fin U.n) :
    R.evaluatesSel fr h dim p slot pw B order accuracy o a 0 (.ordinary i) ∅ :=
  ⟨.ordinary (p.ordinary i), ⟨trivial, coveredFormula.ordinary, carriesCalls.empty rfl rfl⟩, bothEstimatesSel.coordinate calculus equation test i,
    fun _ _ _ _ => matchedFormulaSel.ordinary _⟩

theorem evaluatesSel.const (c : ℝ) :
    R.evaluatesSel fr h dim p slot pw B order accuracy o a 0 (.const c) ∅ :=
  ⟨.const c, ⟨trivial, coveredFormula.const, carriesCalls.empty rfl rfl⟩, bothEstimatesSel.const calculus equation test c, fun _ _ _ _ => matchedFormulaSel.const c⟩

theorem evaluatesSel.add (left : R.evaluatesSel fr h dim p slot pw B order accuracy o a b₁ f S)
    (right : R.evaluatesSel fr h dim p slot pw B order accuracy o a b₂ g T') :
    R.evaluatesSel fr h dim p slot pw B order accuracy o a (max b₁ b₂) (.add f g) (S ∪ T') := by
  obtain ⟨v, av, cmp, use⟩ := left
  obtain ⟨z, az, cmp', use'⟩ := right
  exact ⟨.add v z, ⟨⟨av.1, az.1⟩, av.2.1.add az.2.1, av.2.2.add az.2.2⟩, cmp.add calculus equation test cmp',
    fun V hv τ eq => (use V hv τ eq).add (use' V hv τ eq)⟩

theorem evaluatesSel.mul (sep : separated f g)
    (left : R.evaluatesSel fr h dim p slot pw B order accuracy o (a + max b₁ b₂) b₁ f S)
    (right : R.evaluatesSel fr h dim p slot pw B order accuracy o (a + max b₁ b₂) b₂ g T') :
    R.evaluatesSel fr h dim p slot pw B order accuracy o a (b₁ + b₂) (.mul f g) (S ∪ T') := by
  obtain ⟨v, av, cmp, use⟩ := left
  obtain ⟨z, az, cmp', use'⟩ := right
  exact ⟨.mul v z, ⟨⟨av.1, az.1⟩, av.2.1.mul az.2.1, av.2.2.mul az.2.2⟩, cmp.mul calculus equation test cmp',
    fun V hv τ eq => matchedFormulaSel.mul sep (use V hv τ eq) (use' V hv τ eq)⟩

theorem evaluatesSel.deriv (i : Fin U.n) (prev : R.evaluatesSel fr h dim p slot pw B order accuracy (o + 1) a b₁ f S) :
    R.evaluatesSel fr h dim p slot pw B order accuracy o a b₁ (.deriv i f) S := by
  obtain ⟨v, valid, both, uses⟩ := prev
  have cmp := both.differentiate calculus equation test (Fin.castAdd U.k i)
  rw [CommonInputs.position, Fin.addCases_left] at cmp
  exact ⟨.deriv (p.ordinary i) v, ⟨valid.1, valid.2.1.deriv _, valid.2.2.deriv⟩, cmp, fun V hv τ eq => (uses V hv τ eq).deriv i⟩

theorem evaluatesSel.freeDeriv (i : Fin U.k)
    (prev : R.evaluatesSel fr h dim p slot pw B order accuracy (o + 1) a b₁ f S) :
    R.evaluatesSel fr h dim p slot pw B order accuracy o a b₁ (.freeDeriv i f) S := by
  obtain ⟨v, valid, both, uses⟩ := prev
  have cmp := both.differentiate calculus equation test (Fin.natAdd U.n i)
  rw [CommonInputs.position, Fin.addCases_right] at cmp
  exact ⟨.freeDeriv (Fin.cast p.free.symm i) v, ⟨valid.1, valid.2.1.freeDeriv _, valid.2.2.freeDeriv⟩, cmp,
    fun V hv τ eq => (uses V hv τ eq).freeDeriv i⟩

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.evaluatesSel.base
#print axioms Hilbert16.CleanRoom.LiftRequest.evaluatesSel.weaken
#print axioms Hilbert16.CleanRoom.LiftRequest.evaluatesSel.ordinary
#print axioms Hilbert16.CleanRoom.LiftRequest.evaluatesSel.const
#print axioms Hilbert16.CleanRoom.LiftRequest.evaluatesSel.add
#print axioms Hilbert16.CleanRoom.LiftRequest.evaluatesSel.mul
#print axioms Hilbert16.CleanRoom.LiftRequest.evaluatesSel.deriv
#print axioms Hilbert16.CleanRoom.LiftRequest.evaluatesSel.freeDeriv
