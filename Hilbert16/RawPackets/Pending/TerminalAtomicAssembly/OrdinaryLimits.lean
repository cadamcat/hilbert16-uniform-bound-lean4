import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.ExpressionGraphDefs
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.OrdinaryLimits.AtomRooms
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.OrdinaryLimits.Selection
/-! # Strict limiting rooms for the actual finite ordinary atom tuples -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.TerminalAtomicAssembly
open Set Filter Hilbert16.Blueprint
open scoped Topology

/- Select limits of the finitely many bounded ordinary argument tuples.
Each old smaller ball has closure in its doubled analytic ball. Recenter
there, shrink the independent graph domain by the new strict balls and
select one tail. Keep the old branch, call indices and polynomial identities. -/
/-- Ordinary atoms can be recentered at their actual finite limits after
one common subsequence. The same graph branch and original calls survive;
only the open base may shrink around that subsequence.
Source: 10-terminal.tex:973–1029; 11-counting.tex:768–789,838–871. -/
theorem ordinary_atom_limits_exists {d calls rows extra : ℕ}
    {P : Fin calls → PrimitiveCall d} {expression : Fin rows → TerminalExpression P}
    {U : Set (Space d)} (A : ExpressionGraph P expression U extra)
    (sequence : ℕ → Space d) (admitted : ∀ q, sequence q ∈ A.graph.base) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ B : ExpressionGraph P expression U extra,
        B.graph.branch = A.graph.branch ∧ B.graph.base ⊆ A.graph.base ∧
        (∀ q, sequence (σ q) ∈ B.graph.base) ∧ B.OrdinaryLimits (sequence ∘ σ) := by
  classical
  let z : ℕ → Space (d + extra) :=
    fun q => Fin.append (sequence q) (A.graph.branch (sequence q))
  have regular (q : ℕ) (i : Fin A.atomCount) : (A.atom i).RegularAt (z q) :=
    A.atom_regular _ (A.graph.tied _ (admitted q)).1 i
  obtain ⟨σ, hσ, limit, hlimit, converges⟩ := select_ordinary_arguments A.atom z regular
  let atom := fun i => recenterAtom (A.atom i) (limit i) (hlimit i)
  have heval (x : Space (d + extra)) (i : Fin A.atomCount) :
      (atom i).eval x = (A.atom i).eval x := recenterAtom_eval _ _ _ x
  let room : Set (Space (d + extra)) :=
    A.graph.ambient ∩ ⋂ i, {x | (atom i).RegularAt x}
  have hroom : IsOpen room := A.graph.ambient_open.inter
    (isOpen_iInter_of_finite fun i => atom_regular_open (atom i))
  let lift : Space d → Space (d + extra) := fun x => Fin.append x (A.graph.branch x)
  have hlift : ContinuousOn lift A.graph.base := by
    apply continuousOn_pi.mpr
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [lift] using (continuous_apply j : Continuous (fun x : Space d => x j)).continuousOn
    · simpa [lift] using (continuousOn_pi.mp A.graph.branch_analytic.continuousOn) j
  have hregular : ∀ᶠ q in atTop, ∀ i, (atom i).RegularAt (z (σ q)) :=
    eventually_all.mpr fun i => recenterAtom_eventually_regular (A.atom i) (limit i)
      (hlimit i) (z ∘ σ) (fun q => regular (σ q) i) (converges i)
  have htail : ∀ᶠ q in atTop, z (σ q) ∈ room := by
    filter_upwards [hregular] with q hq
    exact ⟨(A.graph.tied _ (admitted (σ q))).1, Set.mem_iInter.mpr hq⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  let graph : RegularGraph d extra := {
    base := A.graph.base ∩ lift ⁻¹' room
    base_open := hlift.isOpen_inter_preimage A.graph.base_open hroom
    branch := A.graph.branch
    branch_analytic := A.graph.branch_analytic.mono fun _ hx => hx.1
    equation := A.graph.equation
    ambient := room
    ambient_open := hroom
    equation_analytic := A.graph.equation_analytic.mono fun _ hx => hx.1
    tied := fun x hx => ⟨hx.2, (A.graph.tied x hx.1).2⟩
    regular := fun x hx => A.graph.regular x hx.1
    unique := fun x hx y hy hzero => A.graph.unique x hx.1 y hy.1 hzero }
  let B : ExpressionGraph P expression U extra := {
    graph := graph
    base_subset := fun x hx => A.base_subset hx.1
    ambient_base := fun x hx => A.ambient_base x hx.1
    atomCount := A.atomCount
    atom := atom
    atom_regular := fun x hx i => Set.mem_iInter.mp hx.2 i
    value := A.value
    value_identity := by
      intro x hx i
      change (A.value i).eval (fun j => (atom j).eval (Fin.append x (A.graph.branch x))) = _
      simp_rw [heval]
      exact A.value_identity x hx.1 i
    equation := A.equation
    equation_identity := by
      intro x hx i
      change (A.equation i).eval (fun j => (atom j).eval x) = A.graph.equation x i
      simp_rw [heval]
      exact A.equation_identity x hx.1 i }
  refine ⟨fun q => σ (q + N), fun i j hij => hσ (Nat.add_lt_add_right hij N),
    B, rfl, (fun _ hx => hx.1), ?_, ?_⟩
  · intro q
    exact ⟨admitted _, hN (q + N) (Nat.le_add_left N q)⟩
  · intro i
    have limits := recenterAtom_limits (A.atom i) (limit i) (hlimit i)
      (fun q => z (σ (q + N))) ((converges i).comp (tendsto_add_atTop_nat N))
    dsimp only [B, graph, atom, z, Function.comp_def] at limits ⊢
    cases ha : recenterAtom (A.atom i) (limit i) (hlimit i) <;>
      simpa only [ha] using limits

end Hilbert16.RawPackets.TerminalAtomicAssembly
