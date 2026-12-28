import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.CallDepth
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Consumers
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.TrialBlock
/-! # Independent argument comparisons in a Taylor lift -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U W : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r}

namespace CommonInputs

variable {extra : ℕ} (p q : CommonInputs U W extra)

/-- The same insertion at every prefix, including the independent
trial unknown. This is the coordinate map dual to projection. -/
def position (i : Fin (U.n + U.k)) : Fin (W.n + W.k) :=
  Fin.addCases (fun j => Fin.castAdd W.k (p.ordinary j))
    (fun j => Fin.natAdd W.n (Fin.cast p.free.symm j)) i

theorem project_position (x : Space (W.n + W.k)) (i : Fin (U.n + U.k)) :
    p.project x i = x (p.position i) := by
  induction i using Fin.addCases <;>
    simp [project, position]

theorem position_val (h : p.retains) (i : Fin (U.n + U.k)) :
    (p.position i).val = extra + i.val := by
  induction i using Fin.addCases with
  | left j => simpa [position] using h j
  | right j =>
    simp only [position, Fin.addCases_right, Fin.val_natAdd, Fin.val_cast]
    rw [p.count]
    omega

/-- Two comparisons on the same pair of stages cannot choose
different embeddings. Source: `05-elimination.tex:241–245,319–332`. -/
theorem project_unique (hp : p.retains) (hq : q.retains) :
    p.project = q.project := by
  funext x i
  rw [project_position, project_position]
  exact congrArg x (Fin.ext ((p.position_val hp i).trans (q.position_val hq i).symm))

end CommonInputs

namespace LiftRequest

variable (R : LiftRequest X I L)

/-- Accuracy on an actual ordinary neighborhood, at the free
coordinates of each selected input. The width on the right is
evaluated at this very input with its current backgrounds.
Source: `05-elimination.tex:439–493`. -/
def OrdinaryComparison {Z : Type} [NormedAddCommGroup Z]
    (p : CommonInputs U W R.mode.fresh) (accuracy : ℕ)
    (f : Space (U.n + U.k) → Z) (g : Space (W.n + W.k) → Z) : Prop :=
  ∃ (h : I.Earlier W) (r K : ℝ), 0 < r ∧ 0 < K ∧
  ∀ᶠ a in atTop, ∀ x : Space (W.n + W.k),
    dist (W.field.ordinaryInput x) W.b < r →
    W.field.freeInput x = W.field.freeInput (W.anchors.point a) →
    let y := I.inputAt W h x
    let width := R.width.current I y ^ R.mode.power
    x ∈ W.field.core.realDomain ∧ p.project x ∈ U.field.core.realDomain ∧
    y ∈ I.field.core.realDomain ∧ 0 < width ∧
    ‖g x - f (p.project x)‖ ≤ K * width ^ accuracy

/-- Preserve the actual function on each smaller evaluation room. A passive argument
may be inserted, for instance in an affine log remainder with zero
coefficient for the added coordinate. The requested derivatives
are taken with the old free coordinates fixed.
Source: `05-elimination.tex:264–281,310–332,439–493`. -/
def compareArguments (V : Segment X I E) (ρ : ℕ → ℝ) (power order accuracy : ℕ)
    (s t : AnalyticSite source) (σ : Fin s.call.arity ↪o Fin t.call.arity) : Prop :=
  let U := s.before
  let W := t.before
  ∃ (p : CommonInputs U W R.mode.fresh) (_h : I.Earlier W) (suffix : W.Earlier E),
    p.retains ∧ s.ordinaryRoom ∧ t.ordinaryRoom ∧
    (∀ z ∈ t.call.room, t.call.eval z = s.call.eval (z ∘ σ)) ∧
    MapsTo (fun z => z ∘ σ) t.call.room s.call.room ∧
    R.OrdinaryComparison p accuracy s.values (fun x => t.values x ∘ σ) ∧
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
    ∀ᶠ a in atTop, ∀ x ∈ V.boxAt W (V.hitAt W suffix a) (c * V.hitScale ρ a ^ power),
      x ∈ W.field.core.realDomain ∧ p.project x ∈ U.field.core.realDomain ∧
      t.values x ∈ t.call.room ∧ s.values (p.project x) ∈ s.call.room ∧
      ∀ j, j ≤ order →
        ‖iteratedFDeriv ℝ j (fun z =>
          t.values (V.freezeAt W (V.hitAt W suffix a) z) ∘ σ - s.values (p.project (V.freezeAt W (V.hitAt W suffix a) z))) x‖ ≤
          K * V.hitScale ρ a ^ accuracy

/-- The operation contributing an argument comparison is either
the operation itself or one of its actual independent partials.
Only differentiations above this occurrence count. The operand
derivation fixes which of these operations is used at each
individual leaf of the expansion.
Source: `05-elimination.tex:264–281,310–317,452–461`. -/
def compareSite (V : Segment X I E) (ρ : ℕ → ℝ) (power order accuracy depth : ℕ)
    (s t : AnalyticSite source) : Prop :=
  ∃ word : List (Fin s.call.arity), word.length ≤ depth ∧
    ∃ σ, R.compareArguments V ρ power order accuracy (s.differentiated word) t σ

theorem compareSite_zero (V : Segment X I E) (ρ : ℕ → ℝ) (power order accuracy : ℕ)
    (s t : AnalyticSite source) :
    R.compareSite V ρ power order accuracy 0 s t ↔
      ∃ σ, R.compareArguments V ρ power order accuracy s t σ := by
  constructor
  · rintro ⟨word,depth,paid⟩
    have eq := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero depth)
    subst word
    exact paid
  · exact fun paid => ⟨[],le_rfl,paid⟩

theorem compareSite_partial (V : Segment X I E) (ρ : ℕ → ℝ) (power order accuracy : ℕ)
    (s t : AnalyticSite source) (i : Fin s.call.arity)
    (paid : ∃ σ, R.compareArguments V ρ power order accuracy (s.differentiated [i]) t σ) :
    R.compareSite V ρ power order accuracy 1 s t :=
  ⟨[i],le_rfl,paid⟩

/-- Match old arguments in chronological order. The derivative
of a nullary operation can disappear with its empty sum. All
actual calls, including any extra Taylor and chain-rule terms,
must pass their own ordinary-room test.
Source: `05-elimination.tex:264–332,408–418,475–493`. -/
def compareCalls (V : Segment X I E) (ρ : ℕ → ℝ) (N : ℕ → ℕ)
    (order accuracy : ℕ) : Prop :=
  (∀ a, ∀ t ∈ V.sites a, t.ordinaryRoom) ∧
  ∀ i ≤ C.shape.length,
    ∃ targets : List (Position source (E.n + E.k) × AnalyticSite source),
      targets.Sublist (V.occurrences (V.shape.length - C.shape.length + i)) ∧
      List.Forall₂ (fun old new => C.retainsUses V old.1.1 new.1 ∧
        R.compareSite V ρ (N i) order accuracy old.2 old.1.2 new.2)
        ((C.orderedCalls i).filter fun old => decide (old.2 = 0 ∨ 0 < old.1.2.call.arity)) targets

#print axioms compareSite_zero
#print axioms compareSite_partial

/-- The selected trial equation is compared on ordinary boxes
before solving it, with its last coordinate still independent.
Source: `05-elimination.tex:319–332,475–493`. -/
def ordinaryEquation (U W : Endpoint source) (accuracy : ℕ)
    {q d d' : ℕ} (idx : Fin q → Fin (d+1)) (idx' : Fin q → Fin (d'+1)) : Prop :=
  ∃ (p : CommonInputs U W R.mode.fresh) (hu : d = U.d) (hw : d' = W.d),
    p.retains ∧ R.OrdinaryComparison p accuracy (U.equations idx hu) (W.equations idx' hw)

#print axioms compareCalls
#print axioms ordinaryEquation

end LiftRequest
end Hilbert16.CleanRoom
