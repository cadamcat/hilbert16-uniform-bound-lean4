import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.JetLifts.PrimitiveOrder
import Hilbert16.Blueprint.Matching.JetLifts.UsedCalls
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceBackedDivergentGraph.AssemblyDefs
import Hilbert16.TerminalRecords.TerminalFiniteKernelRegimes
/-! # Substitution of finitely requested independent terminal jets -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.SourceBackedGraph
open Set Hilbert16.Blueprint Hilbert16.TerminalRecords

variable {B D count calls N : ℕ} {P : Fin count → PrimitiveCall B}
  {Q : Fin calls → PrimitiveCall D}

/-- Replace primitive jets after all independent derivatives have been formed. -/
def substitute (embed : Fin B ↪ Fin D)
    (jet : ∀ j, List (Fin (P j).argumentCount) → TerminalExpression Q) :
    TerminalExpression P → TerminalExpression Q
  | .constant c => .constant c
  | .coordinate j => .coordinate (embed j)
  | .primitive j word => jet j word
  | .affineExponential c a => .affineExponential c (extendCoeff embed a)
  | .rationalPower j q => .rationalPower (embed j) q
  | .add f g => .add (substitute embed jet f) (substitute embed jet g)
  | .mul f g => .mul (substitute embed jet f) (substitute embed jet g)
  | .inv f => .inv (substitute embed jet f)
  | .analytic a op args => .analytic a op (fun k => substitute embed jet (args k))

/-- The finite call support and order bound are sufficient for exact
substitution, including every inverse and analytic argument guard.
Source: 10-terminal.tex:890–945; 11-counting.tex:704–778. -/
theorem substitute_correct (embed : Fin B ↪ Fin D)
    (jet : ∀ j, List (Fin (P j).argumentCount) → TerminalExpression Q)
    (done : Finset (Fin count)) (z : Space D)
    (jets : ∀ j ∈ done, ∀ word, word.length ≤ N →
      (jet j word).RegularAt z ∧ (jet j word).eval z =
        independentJet word (P j).primitive.kernel.transfer
          ((P j).arguments (fun i => z (embed i))))
    (e : TerminalExpression P) (used : e.usedCalls ⊆ done)
    (order : e.primitiveOrder ≤ N) (regular : e.RegularAt (fun i => z (embed i))) :
    (substitute embed jet e).RegularAt z ∧
      (substitute embed jet e).eval z = e.eval (fun i => z (embed i)) := by
  induction e with
  | constant c => exact ⟨trivial, rfl⟩
  | coordinate j => exact ⟨trivial, rfl⟩
  | primitive j word => exact jets j (used (Finset.mem_singleton_self j)) word order
  | affineExponential c a =>
    refine ⟨trivial, ?_⟩
    change Real.exp (c + ∑ k, extendCoeff embed a k * z k) = _
    rw [extendCoeff_identity]
    rfl
  | rationalPower j q => exact ⟨regular, rfl⟩
  | add f g ihf ihg =>
    obtain ⟨rf, ef⟩ := ihf (Finset.Subset.trans Finset.subset_union_left used)
      ((Nat.le_max_left _ _).trans order) regular.1
    obtain ⟨rg, eg⟩ := ihg (Finset.Subset.trans Finset.subset_union_right used)
      ((Nat.le_max_right _ _).trans order) regular.2
    exact ⟨⟨rf, rg⟩, congrArg₂ (· + ·) ef eg⟩
  | mul f g ihf ihg =>
    obtain ⟨rf, ef⟩ := ihf (Finset.Subset.trans Finset.subset_union_left used)
      ((Nat.le_max_left _ _).trans order) regular.1
    obtain ⟨rg, eg⟩ := ihg (Finset.Subset.trans Finset.subset_union_right used)
      ((Nat.le_max_right _ _).trans order) regular.2
    exact ⟨⟨rf, rg⟩, congrArg₂ (· * ·) ef eg⟩
  | inv f ih =>
    obtain ⟨rf, ef⟩ := ih used order regular.1
    exact ⟨⟨rf, by rw [ef]; exact regular.2⟩, congrArg Inv.inv ef⟩
  | analytic arity op args ih =>
    have each (k : Fin arity) := ih k
      (fun j hj => used (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hj⟩))
      ((Finset.le_sup (Finset.mem_univ k)).trans order) (regular.1 k)
    have values : (fun k => (substitute embed jet (args k)).eval z) =
        (fun k => (args k).eval (fun i => z (embed i))) := funext fun k => (each k).2
    exact ⟨⟨fun k => (each k).1, by rw [values]; exact regular.2⟩,
      congrArg op.value values⟩

/-- Forget the old empty final block when substituting the generated syntax. -/
def oldSlots (D : ℕ) : Fin (D+0) ↪ Fin D := (finCongr (Nat.add_zero D)).toEmbedding

theorem oldSlots_append {D k : ℕ} (x : Space D) (y : Space k) :
    (fun i => Fin.append x y (((oldSlots D).trans (Fin.castAddEmb k)) i)) =
      Fin.append x (0 : Space 0) := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => Fin.elim0 j) i
  simp only [Function.Embedding.trans_apply, Fin.castAddEmb_apply, Fin.append_left]
  rfl

end Hilbert16.RawPackets.SourceBackedGraph
