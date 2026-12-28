import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.BoundedKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OrdinaryKernelJets
/-! # Removing bounded kernel calls from exact terminal expressions -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Replace each independent kernel jet by an ordinary operation on its
same argument slots. The new expression has no primitive calls.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:780–836. -/
def terminalWithoutPrimitiveCalls {D calls : ℕ} {P : Fin calls → PrimitiveCall D}
    (op : ∀ j, List (Fin (P j).argumentCount) → BoundedAnalyticOperation (P j).argumentCount) :
    TerminalExpression P → TerminalExpression (Fin.elim0 : Fin 0 → PrimitiveCall D)
  | .constant c => .constant c
  | .coordinate i => .coordinate i
  | .primitive j word => .analytic (P j).argumentCount (op j word)
      (fun i => .coordinate ((P j).slot i))
  | .affineExponential c coefficient => .affineExponential c coefficient
  | .rationalPower i exponent => .rationalPower i exponent
  | .add f g => .add (terminalWithoutPrimitiveCalls op f) (terminalWithoutPrimitiveCalls op g)
  | .mul f g => .mul (terminalWithoutPrimitiveCalls op f) (terminalWithoutPrimitiveCalls op g)
  | .inv f => .inv (terminalWithoutPrimitiveCalls op f)
  | .analytic a operation args => .analytic a operation
      (fun i => terminalWithoutPrimitiveCalls op (args i))

/-- The replacement is exact on the independent old and new regular domains.
It does not assume any argument graph identity.
Source: 10-terminal.tex:890–945; 11-counting.tex:752–778. -/
theorem terminalWithoutPrimitiveCalls_identity {D calls : ℕ} {P : Fin calls → PrimitiveCall D}
    (op : ∀ j, List (Fin (P j).argumentCount) → BoundedAnalyticOperation (P j).argumentCount)
    (identity : ∀ j word x,
      x ∈ Metric.ball (op j word).center (op j word).radius ∩ (P j).primitive.kernel.domain →
        (op j word).value x = independentJet word (P j).primitive.kernel.transfer x)
    (e : TerminalExpression P) (x : Space D) :
    e.RegularAt x → (terminalWithoutPrimitiveCalls op e).RegularAt x →
      (terminalWithoutPrimitiveCalls op e).eval x = e.eval x := by
  induction e with
  | constant c => intros; rfl
  | coordinate i => intros; rfl
  | primitive j word =>
      intro hold hnew
      exact identity j word ((P j).arguments x) ⟨hnew.2, hold⟩
  | affineExponential c coefficient => intros; rfl
  | rationalPower i exponent => intros; rfl
  | add f g ihf ihg =>
      intro hold hnew
      exact congrArg₂ (· + ·) (ihf hold.1 hnew.1) (ihg hold.2 hnew.2)
  | mul f g ihf ihg =>
      intro hold hnew
      exact congrArg₂ (· * ·) (ihf hold.1 hnew.1) (ihg hold.2 hnew.2)
  | inv f ih =>
      intro hold hnew
      exact congrArg Inv.inv (ih hold.1 hnew.1)
  | analytic a operation args ih =>
      intro hold hnew
      apply congrArg operation.value
      funext i
      exact ih i (hold.1 i) (hnew.1 i)

/-- Only the finitely many jets in an expression need simultaneous admission.
Each independent word may have its own initial tail; no common tail over all
words or derivative orders is asserted.
Source: 10-terminal.tex:890–945; 11-counting.tex:704–778,780–836. -/
theorem terminalWithoutPrimitiveCalls_eventually_regular {D calls : ℕ}
    {P : Fin calls → PrimitiveCall D}
    (op : ∀ j, List (Fin (P j).argumentCount) → BoundedAnalyticOperation (P j).argumentCount)
    (identity : ∀ j word x,
      x ∈ Metric.ball (op j word).center (op j word).radius ∩ (P j).primitive.kernel.domain →
        (op j word).value x = independentJet word (P j).primitive.kernel.transfer x)
    (sequence : ℕ → Space D)
    (admitted : ∀ j word, ∀ᶠ q in atTop,
      (P j).arguments (sequence q) ∈ Metric.ball (op j word).center (op j word).radius)
    (e : TerminalExpression P) :
    (∀ q, e.RegularAt (sequence q)) →
      ∀ᶠ q in atTop, (terminalWithoutPrimitiveCalls op e).RegularAt (sequence q) := by
  induction e with
  | constant c => exact fun _ => Eventually.of_forall fun _ => trivial
  | coordinate i => exact fun _ => Eventually.of_forall fun _ => trivial
  | primitive j word =>
      intro _
      exact (admitted j word).mono fun _ h => ⟨fun _ => trivial, h⟩
  | affineExponential c coefficient => exact fun _ => Eventually.of_forall fun _ => trivial
  | rationalPower i exponent => exact fun h => Eventually.of_forall h
  | add f g ihf ihg =>
      intro hold
      exact (ihf (fun q => (hold q).1)).and (ihg (fun q => (hold q).2))
  | mul f g ihf ihg =>
      intro hold
      exact (ihf (fun q => (hold q).1)).and (ihg (fun q => (hold q).2))
  | inv f ih =>
      intro hold
      filter_upwards [ih (fun q => (hold q).1)] with q hq
      refine ⟨hq, ?_⟩
      rw [terminalWithoutPrimitiveCalls_identity op identity f (sequence q) (hold q).1 hq]
      exact (hold q).2
  | analytic a operation args ih =>
      intro hold
      have hargs : ∀ᶠ q in atTop, ∀ i,
          (terminalWithoutPrimitiveCalls op (args i)).RegularAt (sequence q) :=
        eventually_all.mpr fun i => ih i (fun q => (hold q).1 i)
      filter_upwards [hargs] with q hq
      refine ⟨hq, ?_⟩
      have heq : (fun i => (terminalWithoutPrimitiveCalls op (args i)).eval (sequence q)) =
          (fun i => (args i).eval (sequence q)) := by
        funext i
        exact terminalWithoutPrimitiveCalls_identity op identity (args i) (sequence q)
          ((hold q).1 i) (hq i)
      change (fun i => (terminalWithoutPrimitiveCalls op (args i)).eval (sequence q)) ∈ _
      rw [heq]
      exact (hold q).2

/-- A bounded corner eliminates all its retained primitive factors by exact
ordinary analytic operations at the actual argument limits. The same choice
works for every finite expression, with its own eventual admitted tail.
Source: 10-terminal.tex:948–1029; 11-counting.tex:724–836. -/
theorem boundedKernelCorner_without_primitive_calls {a : ℕ} {K : ScalarKernel a}
    {words : Finset (List (Fin a))} {R : KernelJetRewriting K words}
    {sequence : ℕ → Space (a + R.extra)} (C : BoundedKernelCorner R sequence) :
    ∃ op : ∀ j, List (Fin (R.call j).argumentCount) →
        BoundedAnalyticOperation (R.call j).argumentCount,
      (∀ j word, (op j word).center = (R.call j).arguments C.limit) ∧
      ∀ e : TerminalExpression R.call,
        (∀ x, e.RegularAt x → (terminalWithoutPrimitiveCalls op e).RegularAt x →
          (terminalWithoutPrimitiveCalls op e).eval x = e.eval x) ∧
        ((∀ q, e.RegularAt (sequence q)) →
          ∀ᶠ q in atTop, (terminalWithoutPrimitiveCalls op e).RegularAt (sequence q)) := by
  classical
  choose op hcenter hidentity hlim htail using boundedKernelCorner_ordinary_jet_operations C
  refine ⟨op, hcenter, fun e => ⟨?_, ?_⟩⟩
  · exact terminalWithoutPrimitiveCalls_identity op hidentity e
  · exact terminalWithoutPrimitiveCalls_eventually_regular op hidentity sequence htail e

end Hilbert16.RawPackets
