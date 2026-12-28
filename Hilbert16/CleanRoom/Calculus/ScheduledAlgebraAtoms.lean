import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkReads
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PrunedMembers
import Hilbert16.CleanRoom.Calculus.ScheduledAppendChart
import Hilbert16.CleanRoom.Calculus.ScheduledChartInduction
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledSweptOperations
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawCoordinateAllPlanCoherence
import Hilbert16.CleanRoom.Tools.JointLawCoordinateRule
import Hilbert16.CleanRoom.Tools.JointLawGrowthMonomial
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawMarkGerms
import Hilbert16.CleanRoom.Tools.JointLawMonomialRule
import Hilbert16.CleanRoom.Tools.JointLawTerminalMarks
import Hilbert16.FramePolynomial.Atom
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.PacketCalculus.ArithmeticCore
/-! # The common product and marks of the elementary algebra

The real domain of each input agrees with the current product. A
polynomial is therefore formed on the entire product even if its
operand list contains repetitions or has no entries.
Source: `04-calculus.tex:90–158,185–241,245–354`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route.ScheduledSourcedChart

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open Hilbert16.ExponentialMonomial Hilbert16.FrameMaps Hilbert16.FramePolynomial
open Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.JointGrowth
open private scaleCoeffs scaleReps from Hilbert16.CleanRoom.Tools.JointLawMonomialRule

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : ℕ → Set (ComplexSpace n)} {order : ℕ}
  {Y : Fin v → FrameAtom C} (H : ScheduledSourcedChart V near order Y)

theorem coordinateOn (P : RealPacketField Tag F n b) {V : ServedChart P.core}
    {Y : Fin v → FrameAtom P.core} (H : ScheduledSourcedChart V near order Y)
    (j : Fin n) : ScheduledAtomOn V order (coordinateAtom P j) := by
  obtain ⟨x, own⟩ := H.head
  have marks : TerminalMarksFree P.core.toPacketAtlas := by
    have h := H.law.marks x
    rwa [own] at h
  refine ⟨rfl, fun sign ν r t => ?_, ReadsAtMarks.of_members H.law.reads.2
    (fun sign l t t' y _ h => coordinate_sameGerms P j (own ▸ h x)),
    fun plan => ?_, zeroPrefixPruned_of_branches fun _ _ => Set.mem_singleton 0⟩
  · obtain ⟨r', mark, domain, _⟩ := marks sign ν r t
    exact ⟨r', mark, domain, rfl⟩
  · have old := H.law.coherent x
    rw [own] at old
    exact coordinateCoherence_of_allPlans P j order old plan

include H

theorem monomialOn (x : Fin v) (γ : Space m) : ScheduledAtomOn V order (monomialAtom (Y x) γ) :=
  ⟨Subset.antisymm (H.law.inside x) (H.covers x), monomial_terminalMarksFree (Y x) γ,
    ReadsAtMarks.of_members H.law.reads.2
      (fun _ _ _ _ _ frame h => SameGerms.of_raw (h x) fun α at_j =>
        displayedRaw_sameGerm γ (scaleCoeffs (Y x)) (scaleReps (Y x)) (frame.of_frame (Y x)) (h x) α at_j),
    coherence_of_injective_lift _ Function.injective_id, monomialAtom_zeroPrefixPruned (Y x) γ⟩

theorem polynomialOn (X : PacketTuple C s) (p : PacketPolynomial s) (input : Fin s → Fin v)
    (selected : ∀ i, (Y (input i)).core = X.core i) : ScheduledAtomOn V order (framePolyAtom X p) := by
  obtain ⟨c, context⟩ := H.head
  refine ⟨Subset.antisymm (polyRealDomain_subset X) ?_, framePoly_terminalMarksFree X p,
    ReadsAtMarks.of_members H.law.reads.2
      (fun _ _ _ _ _ _ h => framePoly_sameGerms X p (context ▸ h c) fun i => selected i ▸ h (input i)),
    coherence_of_injective_lift _ Function.injective_id,
    framePolyAtom_zeroPrefixPruned X (fun i => selected i ▸ H.law.zero_pruned (input i)) p⟩
  exact fun _ hx => ⟨hx, Set.mem_iInter.mpr fun i => selected i ▸ H.covers (input i) hx⟩

#print axioms coordinateOn
#print axioms monomialOn
#print axioms polynomialOn

end Hilbert16.CleanRoom.Route.ScheduledSourcedChart
