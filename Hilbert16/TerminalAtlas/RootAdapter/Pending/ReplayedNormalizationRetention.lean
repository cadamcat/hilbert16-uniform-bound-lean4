import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketLateralCentralFormula
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetainedRootValues
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.PolynomialCore
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Tools.PassivePolynomialTerminal
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PassiveMonomialTerminal
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ReplayedNormalization
/-! # Retaining the selected normalized residuals

The normalized operands on the expanded chart keep the old real values
and signed terminal arrays when the selected unshifted residuals do.
Source: `04-calculus.tex:1107–1137`, `11-counting.tex:864–894`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Joint

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open Hilbert16.EliminationCharts Refinement

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The selected residual core before the displayed normalization. -/
def residualCoreOfShift {C : RealFlagCoordinates F n b} {f : RootExpression C}
    (Q : PacketCore Tag F n b) : (γ : Option (Space m)) →
    Occurrences Tag (f.shift γ) → PacketCore Tag F n b
  | none, _ => Q
  | some _, w => w.1 0

/-- The actual old normalization and the replayed normalization retain the
same terminal arrays once their selected unshifted residuals do.
Source: `04-calculus.tex:245–354,1121–1133`, `11-counting.tex:870–894`. -/
theorem terminal_of_replayed_normalized_member
    {P : RealPacketField Tag F n b} {B : PacketRegimeWitness P.core}
    {S : FlagSaturation (packetOrdinaryFlag P.core B)} {T : Type}
    {C : RealFlagCoordinates F n b}
    {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
    {carrier : PacketCore T S.signature S.ordinaryCount S.flag.ordinaryLimit}
    {f : RootExpression C} {old : PacketCore Tag F n b} {γ : Option (Space m)}
    (A : PacketTuple carrier s) (i : Fin s)
    (w : Occurrences Tag (f.shift γ)) (source : RealizesAt (f.shift γ) w old)
    (oldFrame : RootFrame C P.core) (newFrame : RootFrame D carrier)
    (oldAtlas : old.backgroundAtlas = P.core.backgroundAtlas)
    (base : ordinary S S.flag.ordinaryLimit = b)
    (residual : Terminal S (residualCoreOfShift old γ w).toPacketAtlas (A.core i).toPacketAtlas) :
    Terminal S old.toPacketAtlas
      ((replayedNormalizedTuple A (fun _ => γ.map (extendScaleCoefficient S.oldNode))).core i).toPacketAtlas := by
  cases γ with
  | none => simpa only [replayedNormalizedTuple_core,residualCoreOfShift,Option.map] using residual
  | some γ =>
    let δ := extendScaleCoefficient S.oldNode γ
    let mono := replayedWeight (A.core i) (A.data i) δ
    let pair := monomialPacketTuple (A.core i) (A.data i) (A.path_supply i) mono
    let product := replayedNormalizationProduct (A.core i) (A.data i) (A.path_supply i) δ
    rw [replayedNormalizedTuple_core]
    change Terminal S old.toPacketAtlas product.core.toPacketAtlas
    have before : RootExpression.joint (.mul (.input 0) (.input 1)) w.1 old := source.1
    have oldWeight : RootExpression.displayed γ (w.1 1) := (source.2 1).1
    have weight : Terminal S (w.1 1).toPacketAtlas mono.core.toPacketAtlas :=
      terminal_of_displayed_monomials base oldFrame newFrame
        ((before.2.2.2.2 1).2.1.trans oldAtlas)
        (mono.actual.restriction.backgroundAtlas.trans (A.backgroundAtlas i))
        oldWeight (replayedWeight_displayed (A.core i) (A.data i) δ)
    have after : RootExpression.joint (.mul (.input 0) (.input 1)) pair.core product.core :=
      polynomial_joint pair _
    refine terminal_of_joint_polynomials _ base ?_ before after
    intro j
    fin_cases j
    · exact residual
    · exact weight

/-- Retest each normalized operand of the already selected square sum.
The old input to every terminal proof is taken from its occurrence tree.
Source: `04-calculus.tex:1107–1137`, `11-counting.tex:864–894`. -/
theorem terminal_of_replayed_normalized_tuple
    {P : RealPacketField Tag F n b} {B : PacketRegimeWitness P.core}
    {S : FlagSaturation (packetOrdinaryFlag P.core B)} {T : Type}
    {C : RealFlagCoordinates F n b}
    {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
    {carrier : PacketCore T S.signature S.ordinaryCount S.flag.ordinaryLimit}
    {f : Fin s → RootExpression C} {weights : Fin s → Option (Space m)}
    (A : PacketTuple carrier s)
    (w : Occurrences Tag (RootExpression.assemble f weights))
    (source : RealizesAt (RootExpression.assemble f weights) w P.core)
    (oldFrame : RootFrame C P.core) (newFrame : RootFrame D carrier)
    (base : ordinary S S.flag.ordinaryLimit = b)
    (residual : ∀ i, Terminal S
      (residualCoreOfShift (f := f i) (w.1 i) (weights i) (w.2 i)).toPacketAtlas
      (A.core i).toPacketAtlas) :
    ∀ i, Terminal S (w.1 i).toPacketAtlas
      ((replayedNormalizedTuple A (fun j => (weights j).map
        (extendScaleCoefficient S.oldNode))).core i).toPacketAtlas := by
  intro i
  have before : RootExpression.joint (RootExpression.squares s) w.1 P.core := source.1
  have member := terminal_of_replayed_normalized_member (S := S) (f := f i) A i (w.2 i)
    (source.2 i).1 oldFrame newFrame (before.2.2.2.2 i).2.1 base (residual i)
  simpa only [replayedNormalizedTuple_core] using member

#print axioms replayedNormalizedTuple_core
#print axioms residualCoreOfShift
#print axioms terminal_of_replayed_normalized_member
#print axioms terminal_of_replayed_normalized_tuple
end Hilbert16.CleanRoom.Joint
