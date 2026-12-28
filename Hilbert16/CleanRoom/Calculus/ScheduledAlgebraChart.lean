import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularOperandFormationPrecision
import Hilbert16.CleanRoom.Calculus.AngularOperandPrecisionTransport
import Hilbert16.CleanRoom.Calculus.ScheduledAlgebraAtoms
import Hilbert16.CleanRoom.Calculus.ScheduledAlgebraNumerical
import Hilbert16.CleanRoom.Calculus.ScheduledAppendChart
import Hilbert16.CleanRoom.Calculus.ScheduledChartInduction
import Hilbert16.CleanRoom.Calculus.ScheduledChartPaid
import Hilbert16.CleanRoom.Calculus.ScheduledGatherHeld
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledUniformTransfers
import Hilbert16.CleanRoom.Calculus.ScheduledWordSelection
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawCoordinateRule
import Hilbert16.CleanRoom.Tools.JointLawGrowthMonomial
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawMonomialRule
import Hilbert16.CleanRoom.Tools.JointLawOperandMap
import Hilbert16.CleanRoom.Tools.JointLawPolynomialRule
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
/-! # The elementary algebra on a scheduled chart

A coordinate keeps the old precision. A displayed monomial takes
half of that precision. In a polynomial the minimum is over the
actual operand slots including the context. In each case the same
product, marks, coherence order and native recording are retained.
Source: `04-calculus.tex:34–77,95–158,185–241,245–354,407–432`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open Hilbert16.ExponentialMonomial Hilbert16.FramePolynomial Hilbert16.PacketCalculus
open Hilbert16.OwningSymbols JointGrowth JointGrowth.ReserveDraft Route

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : ℕ → Set (ComplexSpace n)} {order : ℕ}
  {Y : Fin v → FrameAtom C} {P Z : FrameAtom C}

def JointGrowth.OperandMap.HeldInputs (f : OperandMap P Z) : Prop :=
  ∀ (O R Q : PacketRequest m n k b),
    (f.Closed R ∧ R.retainedJoins = O.retainedJoins ∧ ListsFixedZeros Z.core R) →
    LaterRequestExtension (O.withItems R) Q →
    HeldDemandsKept (O.withItems R) Q →
    HeldDemandsKept (O.withItems (f.map.prepare R)) (f.map.prepare (f.next Q))

theorem JointGrowth.OperandMap.HeldInputs.rule {x : Fin v} {f : OperandMap (Y x) Z} (paid : f.HeldInputs)
    (G : Fin v → PacketRequest m n k b → ℝ)
    (shape : ∀ R Q, R.SameGrowthShape Q → G x R = G x Q) : (f.rule (V := V) G shape).KeepsHeld := by
  intro o O R Q closed advance held
  change HeldDemandsKept (O.withItems (f.need (G x) R)) (f.need (G x) (f.next Q))
  rw [f.need_eq, f.need_eq]
  have h := paid O R Q closed advance held
  exact ⟨h.words, ⟨h.items.labels, h.items.uses, h.items.normalizations, h.items.transitions, h.items.earlierTransitions⟩,
      fun j hj => h.entries j hj⟩

namespace Route.ScheduledSourcedChart

theorem coordinate (field : RealPacketField Tag F n b) {V : ServedChart field.core}
    {Y : Fin v → FrameAtom field.core} (H : ScheduledSourcedChart V near order Y)
    (close : UsesPaidContinuations field.core) (operands : DerivativeRule.PreparedOperands field.core)
    (j : Fin n) (paid : (coordinateOperandMap field j).HeldInputs) :
    Nonempty (ScheduledSourcedChart V near order (Fin.snoc Y (coordinateAtom field j))) := by
  obtain ⟨x, own⟩ := H.head
  obtain ⟨f, items, estimates⟩ :
      ∃ f : OperandMap (Y x) (coordinateAtom field j), f.HeldInputs ∧ f.EstimatesWithPrecision
          (fun _ _ source join source' join' => 1 * source ≤ source' ∧ join' = join) := by
    rw [atom_eq_context (Y x) own]
    exact ⟨coordinateOperandMap field j, paid,
      coordinateOperandMap_with_precision field j⟩
  exact H.appendRule close operands (H.coordinateOn field j) (f.growth_sameShape (H.shape x))
    (f.rule H.growth (H.shape x))
    (f.transfersFloors _ _ 1 one_pos (@estimates) finSuccEquivLast)
    (items.rule H.growth (H.shape x))

theorem monomial (H : ScheduledSourcedChart V near order Y)
    (close : UsesPaidContinuations C) (operands : DerivativeRule.PreparedOperands C)
    (x : Fin v) (γ : Space m) (items : (monomialOperandMap (Y x) γ).HeldInputs) :
    Nonempty (ScheduledSourcedChart V near order (Fin.snoc Y (monomialAtom (Y x) γ))) := by
  let f := monomialOperandMap (Y x) γ
  exact H.appendRule close operands (H.monomialOn x γ) (f.growth_sameShape (H.shape x))
    (f.rule H.growth (H.shape x))
    (f.transfersFloors _ _ (1 / 2) (by norm_num) (monomialOperandMap_with_precision (Y x) γ) finSuccEquivLast)
    (items.rule H.growth (H.shape x))

theorem polynomial (H : ScheduledSourcedChart V near order Y)
    (close : UsesPaidContinuations C) (operands : DerivativeRule.PreparedOperands C)
    (X : PacketTuple C s) (p : PacketPolynomial s) (c : Fin v) (context : (Y c).core = C)
    (pick : Fin s → Fin v) (selected : ∀ i, (Y (pick i)).core = X.core i)
    (items : (polynomialRule (V := V) X p c context pick selected H.growth).KeepsHeld) :
    Nonempty (ScheduledSourcedChart V near order (Fin.snoc Y (framePolyAtom X p))) :=
  H.appendRule close operands (H.polynomialOn X p pick selected)
    (fun _ _ agrees => framePolyGrowthBound_sameShape X p _ (fun i => H.shape (pick i)) _ (H.shape c) agrees)
    (polynomialRule X p c context pick selected H.growth)
    (polynomialRule_transfersFloors X p c context pick selected _ finSuccEquivLast) items

#print axioms coordinate
#print axioms monomial
#print axioms polynomial

end Route.ScheduledSourcedChart

end Hilbert16.CleanRoom
