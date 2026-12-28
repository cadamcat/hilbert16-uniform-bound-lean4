import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.BothArithmetic
import Hilbert16.CleanRoom.BothCoordinate
import Hilbert16.CleanRoom.BothEstimates
import Hilbert16.CleanRoom.CallEvaluation
import Hilbert16.CleanRoom.ChargedFormula
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.MatchLeaves
import Hilbert16.CleanRoom.MatchSyntax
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
import Hilbert16.CleanRoom.UnitComparison
/-! # A formula in a partial Taylor calculation

Construct the expression on the actual independent inputs
of the current position. It is the same expression for the
two error estimates and for the comparison at every later
hit. The global slot assignment may grow at later positions
but must agree on every index already present.
Source: `05-elimination.tex:264–332,383–400,425–435,439–493`. -/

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

def continuation (R : LiftRequest X I L) (V : Segment X I Z) (E : Endpoint source) (pw : ℕ) : Prop :=
  (∃ t, R.orderedThrough V t) ∧ E.Earlier Z ∧
  ∃ (W : Endpoint source) (hk : I.k = W.k), I.Earlier W ∧ W.Earlier E ∧
    W.StableThrough Z (fun j => Fin.cast hk (V.retention.free j))
      (V.hitScale R.ambientReferenceTransverse) pw

def evaluates (R : LiftRequest X I L) (h : I.Earlier E) (dim : I.k = E.k)
    (p : CommonInputs U E R.mode.fresh) (slot : ℕ → ℕ) (pw B order accuracy o a loss : ℕ)
    (f : U.Expression) (S : Set (Space U.m)) : Prop :=
  ∃ g : E.Expression, (Stage.wellFormed E.slots E.anchors g ∧ R.coveredFormula g ∧ R.carriesCalls h f g) ∧
    R.bothEstimates h dim p pw B o a loss (U.history.value f) (E.history.value g) ∧
    ∀ {Z : Endpoint source} (V : Segment X I Z), R.continuation V E pw →
      ∀ τ : ℕ → ℕ, (∀ j ≤ U.d, τ j = slot j) → R.matchedFormula V τ pw order accuracy p f g S

variable (calculus : Packages.FormulaPacketClosure source)
  (equation : R.openingEquation h time) (test : R.testInputs h dim p pw)

theorem evaluates.base {i : Fin (U.d + 1)} {j : Fin (E.d + 1)} (same : slot i.val = j.val)
    (both : R.bothEstimates h dim p pw B o a 0 (U.slots i).value (E.slots j).value) :
    R.evaluates h dim p slot pw B order accuracy o a 0 (.base i) ∅ :=
  ⟨.base j, ⟨trivial, coveredFormula.base, carriesCalls.empty rfl rfl⟩, both, fun _ _ _ eq =>
    matchedFormula.base ((eq i.val (Nat.le_of_lt_succ i.isLt)).trans same)⟩

include calculus equation test

theorem evaluates.weaken {o' a' l : ℕ} (prev : R.evaluates h dim p slot pw B order accuracy o a b₁ f S)
    (ho : o' ≤ o) (ha : a' ≤ a) (hl : b₁ ≤ l) :
    R.evaluates h dim p slot pw B order accuracy o' a' l f S := by
  obtain ⟨v, valid, both, uses⟩ := prev
  exact ⟨v, valid, both.weaken calculus equation test ho ha hl, uses⟩

theorem evaluates.ordinary (i : Fin U.n) :
    R.evaluates h dim p slot pw B order accuracy o a 0 (.ordinary i) ∅ :=
  ⟨.ordinary (p.ordinary i), ⟨trivial, coveredFormula.ordinary, carriesCalls.empty rfl rfl⟩, bothEstimates.coordinate calculus equation test i,
    fun _ _ _ _ => matchedFormula.ordinary _⟩

theorem evaluates.const (c : ℝ) :
    R.evaluates h dim p slot pw B order accuracy o a 0 (.const c) ∅ :=
  ⟨.const c, ⟨trivial, coveredFormula.const, carriesCalls.empty rfl rfl⟩, bothEstimates.const calculus equation test c, fun _ _ _ _ => matchedFormula.const c⟩

theorem evaluates.add (left : R.evaluates h dim p slot pw B order accuracy o a b₁ f S)
    (right : R.evaluates h dim p slot pw B order accuracy o a b₂ g T') :
    R.evaluates h dim p slot pw B order accuracy o a (max b₁ b₂) (.add f g) (S ∪ T') := by
  obtain ⟨v, av, cmp, use⟩ := left
  obtain ⟨z, az, cmp', use'⟩ := right
  exact ⟨.add v z, ⟨⟨av.1, az.1⟩, av.2.1.add az.2.1, av.2.2.add az.2.2⟩, cmp.add calculus equation test cmp',
    fun V hv τ eq => (use V hv τ eq).add (use' V hv τ eq)⟩

theorem evaluates.mul (sep : separated f g)
    (left : R.evaluates h dim p slot pw B order accuracy o (a + max b₁ b₂) b₁ f S)
    (right : R.evaluates h dim p slot pw B order accuracy o (a + max b₁ b₂) b₂ g T') :
    R.evaluates h dim p slot pw B order accuracy o a (b₁ + b₂) (.mul f g) (S ∪ T') := by
  obtain ⟨v, av, cmp, use⟩ := left
  obtain ⟨z, az, cmp', use'⟩ := right
  exact ⟨.mul v z, ⟨⟨av.1, az.1⟩, av.2.1.mul az.2.1, av.2.2.mul az.2.2⟩, cmp.mul calculus equation test cmp',
    fun V hv τ eq => matchedFormula.mul sep (use V hv τ eq) (use' V hv τ eq)⟩

theorem evaluates.deriv (i : Fin U.n) (prev : R.evaluates h dim p slot pw B order accuracy (o + 1) a b₁ f S) :
    R.evaluates h dim p slot pw B order accuracy o a b₁ (.deriv i f) S := by
  obtain ⟨v, valid, both, uses⟩ := prev
  have cmp := both.differentiate calculus equation test (Fin.castAdd U.k i)
  rw [CommonInputs.position, Fin.addCases_left] at cmp
  exact ⟨.deriv (p.ordinary i) v, ⟨valid.1, valid.2.1.deriv _, valid.2.2.deriv⟩, cmp, fun V hv τ eq => (uses V hv τ eq).deriv i⟩

theorem evaluates.freeDeriv (i : Fin U.k)
    (prev : R.evaluates h dim p slot pw B order accuracy (o + 1) a b₁ f S) :
    R.evaluates h dim p slot pw B order accuracy o a b₁ (.freeDeriv i f) S := by
  obtain ⟨v, valid, both, uses⟩ := prev
  have cmp := both.differentiate calculus equation test (Fin.natAdd U.n i)
  rw [CommonInputs.position, Fin.addCases_right] at cmp
  exact ⟨.freeDeriv (Fin.cast p.free.symm i) v, ⟨valid.1, valid.2.1.freeDeriv _, valid.2.2.freeDeriv⟩, cmp,
    fun V hv τ eq => (uses V hv τ eq).freeDeriv i⟩

#print axioms evaluates.base
#print axioms evaluates.weaken
#print axioms evaluates.ordinary
#print axioms evaluates.const
#print axioms evaluates.add
#print axioms evaluates.mul
#print axioms evaluates.deriv
#print axioms evaluates.freeDeriv

end Hilbert16.CleanRoom.LiftRequest
