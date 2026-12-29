import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
/-! # Simultaneous scalar outputs on the selected implicit graph -/

noncomputable section

namespace Hilbert16.CleanRoom.Stage

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}
  {G : LiftedImplicitGraph S R B}

/-- An old scalar read on the fixed solved graph. Its central germs, its
backgrounds and its logarithms are the pullbacks along the graph, its room lies
in the graph room and contains the old targets on a tail, its real value and
scales are those of the old scalar at the graph input, and its leading germ is
the pullback on the ordinary branch.
Source: `04-calculus.tex:210–241,905–953,1068–1105`. -/
structure PulledSlot (G : LiftedImplicitGraph S R B)
    (Q : RealPacketField Tag F (n + q) (Fin.append b u)) (Z : PacketCore G.Lift F n b) : Prop where
  central : LocalLiftedInclusion Z.central (G.central.pullback G.erase Q.core.central)
  background : ∀ sign band l, LocalLiftedInclusion (Z.background sign band l)
    ((G.atDepth sign band.castSucc).pullback G.erase (S.context.background sign band l))
  logarithm : ∀ sign band l, LocalLiftedInclusion (Z.logarithm sign band l)
    ((G.atDepth sign band.castSucc).pullback G.erase (S.context.logarithm sign band l))
  lift : Z.realLift = G.realLift
  room : Z.realDomain ⊆ G.realDomain
  cofinal : ∀ O : PacketRequest m (n + q) k (Fin.append b u),
    ∃ O' : PacketRequest m (n + q) k (Fin.append b u), O.Refines O' ∧
      ∀ targets : PacketTargets S.context O', ∀ᶠ a in Filter.atTop,
        eraseGraphState (targets.point a) ∈ Z.realDomain
  forget : ∃ forget : Z.PrimitiveLift → Q.core.PrimitiveLift,
    ∀ t, forget (Z.primitiveLift t) = Q.core.primitiveLift (G.erase t)
  real : ∀ y ∈ Z.realDomain, let x := realOrdinaryGraphInput y (B.value y)
    x ∈ Q.core.realDomain ∧ Z.realFunction y = (Q.value x : ℂ) ∧
    Z.realScaleFunction y = Q.scale x
  zero : Q.core.tree.array.IsZero → Z.tree.array.IsZero
  leading : ∀ sign ν, (∀ μ, μ < ν → (Q.core.tree.array sign).coeff μ = 0) →
    (∀ μ, μ < ν → (Z.tree.array sign).coeff μ = 0) ∧
    (Z.tree.array sign).coeff ν = G.ordinary.pullback ((Q.core.tree.array sign).coeff ν)

/-- The slots of one graph share the background chart and the real room.
Source: `04-calculus.tex:223–241`. -/
def SharedFrame {s : ℕ} [NeZero s] (Z : Fin s → PacketCore G.Lift F n b) : Prop :=
  ∀ i, (Z i).backgroundAtlas = (Z 0).backgroundAtlas ∧ (Z i).logarithm = (Z 0).logarithm ∧
    (Z i).realDomain = (Z 0).realDomain

variable (Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u))
  (indices : Fin q → Fin (d + 1)) (ready : SolverReady Y) (reg : Regular Y indices)

/-- All the stored scalars are pulled back simultaneously on one graph.
Source: `04-calculus.tex:825–855,943–1105`. -/
def graphOutputs (G : LiftedImplicitGraph S R B)
    (Z : Fin (d + 1) → PacketCore G.Lift F n b) : Prop :=
  SeparateCommon Z ∧ (∀ i, PulledSlot G (Y i) (Z i)) ∧ ComparisonGraph G

def Solution :=
  (room : PacketRealImplicitRoom (system Y indices ready reg)) ×
  (branch : RealOrdinaryBranch room.problem) ×
  (graph : LiftedImplicitGraph (system Y indices ready reg) room branch) ×
  {Z : Fin (d + 1) → PacketCore graph.Lift F n b // graphOutputs Y graph Z}

namespace Solution

variable {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {indices : Fin q → Fin (d + 1)} {ready : SolverReady Y} {reg : Regular Y indices}
  (J : Solution Y indices ready reg)

def input (y : Space (n + k)) : Space ((n + q) + k) :=
  realOrdinaryGraphInput y (J.2.1.value y)

def scalar := fields J.2.2.2.val J.2.2.2.property.1

theorem scalar_ready : SolverReady J.scalar := solverReady_fields _ J.2.2.2.property.1

theorem actual (i : Fin (d + 1)) {y : Space (n + k)} (hy : y ∈ (J.scalar i).core.realDomain) :
    J.input y ∈ (Y i).core.realDomain ∧ (J.scalar i).value y = (Y i).value (J.input y) := by
  have v := (J.2.2.2.property.2.1 i).real y hy
  exact ⟨v.1, (congrArg Complex.re v.2.1).trans (Complex.ofReal_re _)⟩

end Solution

end Hilbert16.CleanRoom.Stage
