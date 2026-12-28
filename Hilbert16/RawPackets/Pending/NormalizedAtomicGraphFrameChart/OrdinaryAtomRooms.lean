import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.FlagSequences.ExtensionTransport
import Hilbert16.FlagSequences.Extensions
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.OrdinaryLimits
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.ReducedMap
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Strict ordinary rooms for the actual analytic atoms -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- An analytic atom retains one linear ordinary argument tuple whose
entire room lies in the original strict analytic ball. -/
def AtomOrdinaryArguments {d calls : ℕ} {P : Fin calls → PrimitiveCall d}
    {input : ℕ → Space d} (D : LinearFlagReduction input) (E : RetainingExtension D.flag)
    (C : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit)
    (A : RawPacketCovers.TerminalAtom P) (O : Set (Space E.ordinaryCount)) : Prop :=
  match A with
  | .ordinaryAnalytic arity op slot =>
      ∃ args : Space E.ordinaryCount →L[ℝ] Space arity,
        (∀ x, args (fun j => x (Fin.castAdd E.freeCount j)) =
          fun j => retainedAffineMap D E C x (slot j)) ∧
        ∀ t ∈ O, args t ∈ Metric.ball op.center op.radius
  | _ => True

/-- The strict limiting room of an actual ordinary analytic atom pulls
back to an open room at the same ordinary chart point.
Source: 11-counting.tex:838–871. -/
theorem atom_ordinary_arguments_room {d calls : ℕ} {P : Fin calls → PrimitiveCall d}
    {input : ℕ → Space d} (D : LinearFlagReduction input) (E : RetainingExtension D.flag)
    (C : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit)
    (hhit : ∀ q, retainedAffineMap D E C (C.reference q) =
      input (D.subsequence (E.subsequence q)))
    (A : RawPacketCovers.TerminalAtom P)
    (hlimit : match A with
      | .ordinaryAnalytic arity op slot =>
          ∃ limit : Space arity, limit ∈ Metric.ball op.center op.radius ∧
            Tendsto (fun q j => input q (slot j)) atTop (𝓝 limit)
      | _ => True) :
    ∃ O : Set (Space E.ordinaryCount), IsOpen O ∧ E.flag.ordinaryLimit ∈ O ∧
      AtomOrdinaryArguments D E C A O := by
  cases A with
  | coordinate => exact ⟨univ, isOpen_univ, mem_univ _, trivial⟩
  | primitive => exact ⟨univ, isOpen_univ, mem_univ _, trivial⟩
  | affineExponential => exact ⟨univ, isOpen_univ, mem_univ _, trivial⟩
  | ordinaryAnalytic arity op slot =>
    obtain ⟨limit, hinside, hconverges⟩ := hlimit
    obtain ⟨args, hidentity, hpoint⟩ := retainedAffineMap_ordinary_arguments_limit D E C hhit
      (ordinaryCoordinateProjection slot) limit hconverges
    refine ⟨args ⁻¹' Metric.ball op.center op.radius,
      Metric.isOpen_ball.preimage args.continuous, ?_, args,
      (fun x => (hidentity x).symm), fun _ ht => ht⟩
    change args E.flag.ordinaryLimit ∈ Metric.ball op.center op.radius
    rwa [hpoint]

/-- Shrinking a room retains the same ordinary call factor. -/
theorem CallOrdinaryArguments.mono {d : ℕ} {input : ℕ → Space d}
    {D : LinearFlagReduction input} {E : RetainingExtension D.flag}
    {C : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit}
    {P : PrimitiveCall d} {R : TerminalCallSequenceRegime P input}
    {O U : Set (Space E.ordinaryCount)} (h : CallOrdinaryArguments D E C R O)
    (hsub : U ⊆ O) : CallOrdinaryArguments D E C R U := by
  obtain ⟨args, hidentity, hroom⟩ := h
  exact ⟨args, hidentity, fun t ht => hroom t (hsub ht)⟩

/-- Shrinking a room retains the same ordinary atom factor. -/
theorem AtomOrdinaryArguments.mono {d calls : ℕ} {P : Fin calls → PrimitiveCall d}
    {input : ℕ → Space d} {D : LinearFlagReduction input} {E : RetainingExtension D.flag}
    {C : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit}
    {A : RawPacketCovers.TerminalAtom P} {O U : Set (Space E.ordinaryCount)}
    (h : AtomOrdinaryArguments D E C A O) (hsub : U ⊆ O) :
    AtomOrdinaryArguments D E C A U := by
  cases A with
  | ordinaryAnalytic arity op slot =>
    obtain ⟨args, hidentity, hroom⟩ := h
    exact ⟨args, hidentity, fun t ht => hroom t (hsub ht)⟩
  | _ => trivial

/-- All actual call and analytic atom arguments share one fixed ordinary
neighborhood, with their exact independent-input factorizations retained.
Source: 11-counting.tex:838–871. -/
theorem normalized_graph_ordinary_room
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    (N : NormalizedTerminalAtomicGraph G sequence)
    (D : LinearFlagReduction (terminalGraphSequence N.graph)) (E : RetainingExtension D.flag)
    (C : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit)
    (hhit : ∀ q, retainedAffineMap D E C (C.reference q) =
      terminalGraphSequence N.graph (D.subsequence (E.subsequence q))) :
    ∃ O : Set (Space E.ordinaryCount), IsOpen O ∧ E.flag.ordinaryLimit ∈ O ∧
      (∀ j, CallOrdinaryArguments D E C (N.calls j) O) ∧
      ∀ i, AtomOrdinaryArguments D E C (N.presentation.atom i) O := by
  classical
  have hc := fun j => call_ordinary_arguments_room D E C hhit (N.calls j)
  have ha := fun i => atom_ordinary_arguments_room D E C hhit
    (N.presentation.atom i) (by
      cases hA : N.presentation.atom i <;> simpa only [hA] using N.ordinary_limits i)
  choose V hV hbV hcV using hc
  choose W hW hbW haW using ha
  refine ⟨(⋂ j, V j) ∩ ⋂ i, W i,
    (isOpen_iInter_of_finite hV).inter (isOpen_iInter_of_finite hW),
    ⟨mem_iInter.mpr hbV, mem_iInter.mpr hbW⟩, ?_, ?_⟩
  · exact fun j => (hcV j).mono (fun _ ht => mem_iInter.mp ht.1 j)
  · exact fun i => (haW i).mono (fun _ ht => mem_iInter.mp ht.2 i)

end Hilbert16.RawPackets
