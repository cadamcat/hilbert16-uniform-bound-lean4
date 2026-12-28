import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticProduct
import Hilbert16.CleanRoom.AnalyticZeroCoefficient
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOperands
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TargetProduct
import Hilbert16.CleanRoom.TargetTuple
import Hilbert16.CleanRoom.Tools.JointLawFormationState
import Hilbert16.CleanRoom.Tools.JointLawGrowthReaders
import Hilbert16.LocalElimination.TestLaws
/-! # The common real product for a listed analytic step

The selected operands have a cofinal open product on which their actual values lie in the domain
of the operation. Every member of the list restricts to that product using its room over the frame.
Source: `04-calculus.tex:197–209,223–241,623–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth Hilbert16.LocalElimination

variable {Tag : Type} {m n k s d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- The selected arguments and the full list admit one cofinal recut, with the original analytic formula valid
on that product. -/
theorem analytic_commonProduct (P : (CurrentState.initial Y B).Change)
    (old : Recorded (P.next.cores 0) P.next.cores) (sameRoom : P.next.SameRoom)
    {g : ComplexSpace s → ℂ} {U : Set (ComplexSpace s)} {args : Fin s → PacketFormula (d + 1) n m k}
    (wf : Stage.wellFormed Y B (.analytic s g U args)) (atSlot : Fin s → Fin (P.next.count + 1))
    (hv : ∀ i, EqOn (P.next.field (atSlot i)).value (value Y (args i)) (P.next.cores (atSlot i)).realDomain) :
    ∃ (ordinary : Set (Space n)) (free : Set (Space k))
      (within : ∀ i, Inside (P.next.cores i) ordinary free),
      PacketRestriction (P.next.cores 0) (recut (P.next.cores 0) ordinary free (within 0)) ∧
      ∀ x ∈ productSet ordinary free, (fun i => (P.next.cores (atSlot i)).realFunction x) ∈ U := by
  let operands (i : Fin s) := P.next.field (atSlot i)
  have compatible : Compatible (P.next.cores 0) (fun i => (operands i).core) :=
    fun i => CurrentState.compatible old sameRoom (atSlot i)
  have laws (i : Fin s) : ComplexDatumLaw (operands i).core := old.listed.complex (atSlot i)
  have positive : ∀ i, (operands i).Positive := analytic_operands_positive P old.listed wf atSlot hv
  have atBase : Calculation.ordinaryTuple (fun i => (operands i).core) b ∈ U :=
    analytic_operand_limits_mem P old.listed wf atSlot hv
  obtain ⟨r, W, _, tail, _, frame, _, admitted⟩ :=
    Target.analytic_product (P.next.cores 0) operands U wf.1 compatible laws positive atBase
  have within (i : Fin (P.next.count + 1)) : Inside (P.next.cores i) (Metric.ball b r) W :=
    ⟨frame.1, frame.2.1, frame.2.2.1,
      frame.2.2.2.trans (sameRoom i).symm.subset⟩
  refine ⟨Metric.ball b r, W, within, Target.FreeTails.restriction tail (within 0), ?_⟩
  exact fun x hx => (admitted hx).2.2

#print axioms analytic_commonProduct

end Hilbert16.CleanRoom.PacketFormula
