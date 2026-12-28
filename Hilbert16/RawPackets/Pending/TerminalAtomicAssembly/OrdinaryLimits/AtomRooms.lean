import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.ExpressionGraphDefs
/-! # Recentered analytic rooms for finite ordinary atoms -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.TerminalAtomicAssembly
open Set Filter Hilbert16.Blueprint Hilbert16.RawPacketCovers
open scoped Topology

/-- The bounded argument dimension of an ordinary atom. Other atoms need no
bounded arguments. -/
def ordinaryArity {D calls : ℕ} {P : Fin calls → PrimitiveCall D} : TerminalAtom P → ℕ
  | .ordinaryAnalytic a _ _ => a
  | _ => 0

def ordinaryCenter {D calls : ℕ} {P : Fin calls → PrimitiveCall D} :
    (atom : TerminalAtom P) → Space (ordinaryArity atom)
  | .ordinaryAnalytic _ op _ => op.center
  | _ => 0

def ordinaryRadius {D calls : ℕ} {P : Fin calls → PrimitiveCall D} : TerminalAtom P → ℝ
  | .ordinaryAnalytic _ op _ => op.radius
  | _ => 1

def ordinaryArguments {D calls : ℕ} {P : Fin calls → PrimitiveCall D} :
    (atom : TerminalAtom P) → Space D → Space (ordinaryArity atom)
  | .ordinaryAnalytic _ _ slot => fun z j => z (slot j)
  | _ => fun _ => 0

/-- Actual regular arguments lie in the closed admitted ball. -/
theorem ordinaryArguments_mem {D calls : ℕ} {P : Fin calls → PrimitiveCall D}
    (atom : TerminalAtom P) {z : Space D} (hz : atom.RegularAt z) :
    ordinaryArguments atom z ∈ Metric.closedBall (ordinaryCenter atom) (ordinaryRadius atom) := by
  cases atom with
  | ordinaryAnalytic a op slot => exact Metric.ball_subset_closedBall hz.2
  | coordinate j => exact Metric.mem_closedBall_self zero_le_one
  | primitive j word => exact Metric.mem_closedBall_self zero_le_one
  | affineExponential c coefficient => exact Metric.mem_closedBall_self zero_le_one

/-- A ball centered at a point of the old closed admitted ball still has
analytic room inside the old doubled ball.
Source: 10-terminal.tex:973–987; 11-counting.tex:768–789. -/
def recenterOperation {a : ℕ} (op : BoundedAnalyticOperation a) (limit : Space a)
    (hlimit : limit ∈ Metric.closedBall op.center op.radius) : BoundedAnalyticOperation a where
  center := limit
  radius := op.radius / 4
  radius_positive := by linarith [op.radius_positive]
  value := op.value
  analytic := op.analytic.mono fun x hx => by
    have hx' := Metric.mem_ball.mp hx
    have hl := Metric.mem_closedBall.mp hlimit
    apply Metric.mem_ball.mpr
    calc dist x op.center ≤ dist x limit + dist limit op.center := dist_triangle _ _ _
         _ < 2 * op.radius := by linarith [op.radius_positive]

/-- Recenter only the ordinary operations, keeping their values and slots. -/
def recenterAtom {D calls : ℕ} {P : Fin calls → PrimitiveCall D}
    (atom : TerminalAtom P) (limit : Space (ordinaryArity atom))
    (hlimit : limit ∈ Metric.closedBall (ordinaryCenter atom) (ordinaryRadius atom)) :
    TerminalAtom P :=
  match atom with
  | .ordinaryAnalytic a op slot => .ordinaryAnalytic a (recenterOperation op limit hlimit) slot
  | .coordinate j => .coordinate j
  | .primitive j word => .primitive j word
  | .affineExponential c coefficient => .affineExponential c coefficient

theorem recenterAtom_eval {D calls : ℕ} {P : Fin calls → PrimitiveCall D}
    (atom : TerminalAtom P) (limit : Space (ordinaryArity atom))
    (hlimit : limit ∈ Metric.closedBall (ordinaryCenter atom) (ordinaryRadius atom))
    (z : Space D) : (recenterAtom atom limit hlimit).eval z = atom.eval z := by
  cases atom <;> rfl

/-- The full regular domain of an atom is open. -/
theorem atom_regular_open {D calls : ℕ} {P : Fin calls → PrimitiveCall D}
    (atom : TerminalAtom P) : IsOpen {z | atom.RegularAt z} := by
  cases atom with
  | coordinate j => exact isOpen_univ
  | affineExponential c coefficient => exact isOpen_univ
  | primitive j word =>
    exact (P j).primitive.kernel.domain_open.preimage
      (continuous_pi fun i => continuous_apply ((P j).slot i))
  | ordinaryAnalytic a op slot =>
    have heq : {z : Space D | (TerminalAtom.ordinaryAnalytic a op slot : TerminalAtom P).RegularAt z} =
        (fun z j => z (slot j)) ⁻¹' Metric.ball op.center op.radius := by
      ext z
      simp [TerminalAtom.RegularAt, TerminalAtom.expression, TerminalExpression.RegularAt, TerminalExpression.eval]
    rw [heq]
    exact Metric.isOpen_ball.preimage (continuous_pi fun j => continuous_apply (slot j))

/-- Convergence to the selected center admits a tail in the new small ball.
No tail common to infinitely many operations is asserted. -/
theorem recenterAtom_eventually_regular {D calls : ℕ} {P : Fin calls → PrimitiveCall D}
    (atom : TerminalAtom P) (limit : Space (ordinaryArity atom))
    (hlimit : limit ∈ Metric.closedBall (ordinaryCenter atom) (ordinaryRadius atom))
    (z : ℕ → Space D) (hz : ∀ q, atom.RegularAt (z q))
    (converges : Tendsto (fun q => ordinaryArguments atom (z q)) atTop (𝓝 limit)) :
    ∀ᶠ q in atTop, (recenterAtom atom limit hlimit).RegularAt (z q) := by
  cases atom with
  | coordinate j => exact Eventually.of_forall hz
  | primitive j word => exact Eventually.of_forall hz
  | affineExponential c coefficient => exact Eventually.of_forall hz
  | ordinaryAnalytic a op slot =>
    have hball : ∀ᶠ q in atTop, ordinaryArguments (.ordinaryAnalytic a op slot : TerminalAtom P)
        (z q) ∈ Metric.ball limit (op.radius / 4) :=
      converges (Metric.ball_mem_nhds limit (by linarith [op.radius_positive]))
    exact hball.mono fun q hq => ⟨fun _ => trivial, hq⟩

/-- The same argument sequence has its selected limit strictly inside the
recentered admitted ball. -/
theorem recenterAtom_limits {D calls : ℕ} {P : Fin calls → PrimitiveCall D}
    (atom : TerminalAtom P) (limit : Space (ordinaryArity atom))
    (hlimit : limit ∈ Metric.closedBall (ordinaryCenter atom) (ordinaryRadius atom))
    (z : ℕ → Space D)
    (converges : Tendsto (fun q => ordinaryArguments atom (z q)) atTop (𝓝 limit)) :
    match recenterAtom atom limit hlimit with
    | .ordinaryAnalytic a op slot => ∃ point : Space a,
        point ∈ Metric.ball op.center op.radius ∧
          Tendsto (fun q j => z q (slot j)) atTop (𝓝 point)
    | _ => True := by
  cases atom with
  | coordinate j => trivial
  | primitive j word => trivial
  | affineExponential c coefficient => trivial
  | ordinaryAnalytic a op slot =>
    exact ⟨limit, Metric.mem_ball_self (by change 0 < op.radius / 4; linarith [op.radius_positive]), converges⟩

end Hilbert16.RawPackets.TerminalAtomicAssembly
