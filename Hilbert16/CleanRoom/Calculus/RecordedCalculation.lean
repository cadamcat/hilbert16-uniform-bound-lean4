import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeListRule
import Hilbert16.CleanRoom.Calculus.DerivativeListedLaw
import Hilbert16.CleanRoom.Calculus.DerivativeMember
import Hilbert16.CleanRoom.Calculus.ListedCalculation
import Hilbert16.CleanRoom.Calculus.ListedLawRules
import Hilbert16.CleanRoom.Calculus.ListedOnAppend
import Hilbert16.CleanRoom.Calculus.ListedRecuts
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.DerivativeConstruction
import Hilbert16.CleanRoom.DerivativeRule
import Hilbert16.CleanRoom.DerivativeTerms
import Hilbert16.CleanRoom.DisplayedMonomial
import Hilbert16.CleanRoom.DisplayedMonomialCore
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.PolynomialCore
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.Tools.JointLawGrowthMonomial
import Hilbert16.CleanRoom.Tools.JointLawMonomialRule
import Hilbert16.CleanRoom.Tools.JointLawPolynomialRule
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.EliminationCharts.PacketRestrictionComposition
import Hilbert16.FramePolynomial.Atom
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The operations of the calculation with the record

The record of the calculation is a selection of members of one list with the law of a list and the joint law
(`JointGrowth.Recorded`). The law of a list gives the joint law; here that step is the hypothesis `ListedJoint`. With it
the polynomial and the monomial of the members of a recorded list are recorded with the old members recut to the room of
the output (`Calculation.polynomial_recorded`, `Calculation.monomial_recorded`), by the rules of the law of a list
(`ListedLaw.polynomial`, `ListedLaw.monomial`) and the recut of the appended list
(`JointGrowth.listedBy_of_append_selected`). So is the derivative of a recorded operand in a real slot, given the open
leaves of the rule of the law of a list for a derivative (`Calculation.derivative_recorded`, `ListedLaw.derivative`).
No law of the operations on joint laws is read.
Source: `04-calculus.tex:95–109,185–241,245–432,561–586,623–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination Hilbert16.EliminationCharts
open Hilbert16.FramePolynomial Hilbert16.PacketCalculus


namespace Calculation

variable {Tag : Type} {m n k s u : ℕ} {F : FlagSignature m k} {b : Space n}

variable {X : Fin (u + 1) → PacketCore Tag F n b} {A : PacketRegimeWitness (X 0)}

private def recordedTuple {t s : ℕ} {C : PacketCore Tag F n b} {Y : Fin t → FrameAtom C} (old : JointGrowth.JointLaw C Y)
    (input : Fin s → Fin t) : PacketTuple C s where
  core i := (Y (input i)).core
  data i := old.choose (input i)
  path_supply i := (old.choose (input i)).pathSupply
  backgroundAtlas i := (Y (input i)).backgroundAtlas_frame
  background i := (Y (input i)).background_frame
  logarithm i := (Y (input i)).logarithm_frame
  lift i := (Y (input i)).realLift_frame
  free_domain i := (Y (input i)).freeDomain_frame

/-- A polynomial of recorded operands is recorded with them on its room, by the rule of the law of a list for a
polynomial of its members. Source: `04-calculus.tex:223–241,245–313,407–432`. -/
theorem polynomial_recorded (joint : JointGrowth.ListedJoint) (old : JointGrowth.Recorded (X 0) X)
    {s : ℕ} (input : Fin s → Fin (u + 1)) (p : PacketPolynomial s) (v : Space (n + k) → ℝ)
    (value : ∀ x ∈ (X 0).realDomain, p.eval (fun i => (X (input i)).realFunction x) = (v x : ℂ)) :
    ∃ Z, Done X A v (RootExpression.joint p (X ∘ input)) Z := by
  have visible := old.domain
  obtain ⟨t, Y, index, same, room, law, -, jointLaw⟩ := old
  let args := recordedTuple jointLaw (index ∘ input)
  let out := framePolyAtom args p
  have member (i : Fin s) : (Y (index (input i))).core = args.core i := rfl
  have argsEq : args.core = X ∘ input := funext fun i => same (input i)
  have cut : PacketRestriction (X 0) out.core :=
    ⟨rfl, rfl, rfl, rfl, polyRealDomain_subset args, polyRestrictionCofinal args⟩
  have inside (i : Fin (u + 1)) : Inside (X i) out.core.ordinaryDomain out.core.freeDomain :=
    ⟨out.core.ordinaryDomain_open, out.core.ordinary_contains, out.core.freeDomain_open, fun x hx =>
      visible i (cut.real_subset ((out.core.real_domain_product x).mpr hx))⟩
  have cutContext : PacketRestriction (X 0) (recut (X 0) _ _ (inside 0)) := by
    refine ⟨rfl, rfl, rfl, rfl, (inside 0).2.2.2, fun R => ?_⟩
    obtain ⟨Q, hQ, enters⟩ := cut.cofinal R
    exact ⟨Q, hQ, fun T => (enters T).mono fun _ hx => (out.core.real_domain_product _).mp hx⟩
  obtain ⟨_, regime, _⟩ := packetRestriction_regime_tail_exists cutContext A
    (PacketRequest.nonempty m n k b).some
  have polyJoint : RootExpression.joint p args.core out.core := polynomial_joint args p
  have record := JointGrowth.recorded_of_append_selected joint out index same room inside regime
    (law.polynomial args p (index 0) (same 0) (index ∘ input) member)
  have charts (V : ServedChart (X 0)) (near : Set (ComplexSpace n)) (order : ℕ)
      (h : JointGrowth.ListedOn V near order X) :
      JointGrowth.ListedOn (V.recut (inside 0)) near order
        (Fin.snoc (fun i => recut (X i) _ _ (inside i)) out.core : Fin (u + 1 + 1) → PacketCore Tag F n b) :=
    h.append_recut out.core (fun _ index' same' law' => ⟨out, rfl, law'.polynomial args p (index' 0) (same' 0)
      (index' ∘ input) fun i => (same' (input i)).trans (same (input i)).symm⟩) inside ⟨_, (regime.admissible 0).2⟩
  refine ⟨out.core, done_of_core X A v _ cut inside ⟨record, charts⟩ ?_ (argsEq ▸ polyJoint)⟩
  intro x hx
  exact (polyJoint.2.2.1 x hx).trans (by rw [argsEq]; exact value x (cut.real_subset hx))

/-- The displayed monomial of the context of a recorded list is recorded with the list on its room, by the rule of the
law of a list for a monomial in the scales of a member. Source: `04-calculus.tex:223–241,315–354,407–432`. -/
theorem monomial_recorded (joint : JointGrowth.ListedJoint) (P : RealPacketField Tag F n b)
    (context : X 0 = P.core) (γ : Space m) (old : JointGrowth.Recorded (X 0) X)
    (inside : ∀ i, Inside (X i) (currentCore P.core γ).ordinaryDomain (currentCore P.core γ).freeDomain)
    (regime : PacketRegimeWitness (recut (X 0) _ _ (inside 0))) :
    Done X A (fun x => Real.exp (-(∑ i, γ i * P.scale x i))) (exponential P.core γ)
      (currentCore P.core γ) := by
  obtain ⟨t, Y, index, same, rooms, law, -⟩ := old
  let out := JointGrowth.monomialAtom (Y (index 0)) γ
  have core : out.core = currentCore P.core γ :=
    congrArg (fun C => currentCore C γ) ((same 0).trans context)
  obtain ⟨rule, restrict⟩ := current_core_spec P.core γ
  have record : JointGrowth.Recorded (recut (X 0) _ _ (inside 0))
      (Fin.snoc (fun i => recut (X i) _ _ (inside i)) (currentCore P.core γ) :
        Fin (u + 1 + 1) → PacketCore Tag F n b) := by
    have onRoom (i) : Inside (X i) out.core.ordinaryDomain out.core.freeDomain := core.symm ▸ inside i
    have anchors : PacketRegimeWitness (recut (X 0) _ _ (onRoom 0)) := by
      simpa only [core] using regime
    simpa only [core] using
      JointGrowth.recorded_of_append_selected joint out index same rooms onRoom anchors (law.monomial (index 0) γ)
  have charts (V : ServedChart (X 0)) (near : Set (ComplexSpace n)) (order : ℕ)
      (h : JointGrowth.ListedOn V near order X) :
      JointGrowth.ListedOn (V.recut (inside 0)) near order
        (Fin.snoc (fun i => recut (X i) _ _ (inside i)) (currentCore P.core γ) :
          Fin (u + 1 + 1) → PacketCore Tag F n b) :=
    h.append_recut (currentCore P.core γ) (fun Y' index' same' law' =>
      ⟨JointGrowth.monomialAtom (Y' (index' 0)) γ, congrArg (fun C => currentCore C γ) ((same' 0).trans context),
        law'.monomial (index' 0) γ⟩) inside ⟨_, (regime.admissible 0).2⟩
  exact done_of_core X A _ _ (context.symm ▸ restrict) inside ⟨record, charts⟩ (current_core_value P γ) rule

/-- The open leaves of the rule of the law of a list for the derivative of a member in a real slot. -/
def DerivativeLeaves (C : PacketCore Tag F n b) (j : Fin (n + k)) : Prop :=
  ∀ (P : FrameAtom C) (datum : ComplexDatumLaw P.core),
    JointGrowth.DerivativeRule.KeptTail P datum (j, false) ∧ JointGrowth.DerivativeRule.Leaves P datum (j, false) ∧
      JointGrowth.DerivativeRule.ListLeaves P datum (j, false)

private theorem derivative_of_member {K : PacketCore Tag F n b} {L : PacketCore Tag F n b} (same : K = L)
    (datum : ComplexDatumLaw K) (law : ComplexDatumLaw L) (j : Fin (n + k)) :
    (derivativeConstruction K datum (j, false)).core = derivative L law j := by
  subst same
  exact (derivative_captured K datum (j, false)).2.symm

/-- The derivative of a recorded operand in a real slot is recorded with the list on its room, by the rule of the law
of a list for the derivative of a member. Source: `04-calculus.tex:95–109,223–241,356–432`. -/
theorem derivative_recorded (joint : JointGrowth.ListedJoint) (old : JointGrowth.Recorded (X 0) X)
    {Q : RealPacketField Tag F n b} (x : Fin (u + 1)) (operand : X x = Q.core) (cut : PacketRestriction (X 0) Q.core)
    (law : ComplexDatumLaw Q.core) {v : Space (n + k) → ℝ} (value : EqOn Q.value v Q.core.realDomain)
    (j : Fin (n + k)) (leaves : DerivativeLeaves (X 0) j) :
    ∃ K, Done X A (fun y => fderiv ℝ v y (Pi.single j 1)) (derivativeStep Q.core j) K := by
  have visible := old.domain
  obtain ⟨t, Y, index, same, room, listLaw, -⟩ := old
  let J := selectedDerivative Q.core law j
  let D := derivative Q.core law j
  have restrict : PacketRestriction (X 0) D := packetRestriction_comp cut J.restriction
  have inside (i : Fin (u + 1)) : Inside (X i) D.ordinaryDomain D.freeDomain :=
    ⟨D.ordinaryDomain_open, D.ordinary_contains, D.freeDomain_open, fun y hy =>
      visible i (restrict.real_subset ((D.real_domain_product y).mpr hy))⟩
  have cutContext : PacketRestriction (X 0) (recut (X 0) _ _ (inside 0)) := by
    refine ⟨rfl, rfl, rfl, rfl, (inside 0).2.2.2, fun R => ?_⟩
    obtain ⟨T, hT, enters⟩ := restrict.cofinal R
    exact ⟨T, hT, fun W => (enters W).mono fun _ hy => (D.real_domain_product _).mp hy⟩
  obtain ⟨_, regime, _⟩ := packetRestriction_regime_tail_exists cutContext A
    (PacketRequest.nonempty m n k b).some
  let P := Y (index x)
  have member : P.core = Q.core := (same x).trans operand
  let datum : ComplexDatumLaw P.core := member ▸ law
  let out := JointGrowth.derivativeAtom P datum (j, false)
  have core : out.core = D := derivative_of_member member datum law j
  obtain ⟨kept, rule, list⟩ := leaves P datum
  have record : JointGrowth.Recorded (recut (X 0) _ _ (inside 0))
      (Fin.snoc (fun i => recut (X i) _ _ (inside i)) D : Fin (u + 1 + 1) → PacketCore Tag F n b) := by
    have onRoom (i) : Inside (X i) out.core.ordinaryDomain out.core.freeDomain := core.symm ▸ inside i
    have anchors : PacketRegimeWitness (recut (X 0) _ _ (onRoom 0)) := by
      simpa only [core] using regime
    simpa only [core] using
      JointGrowth.recorded_of_append_selected joint out index same room onRoom anchors
        (listLaw.derivative (index x) datum (j, false) kept rule list)
  have charts (V : ServedChart (X 0)) (near : Set (ComplexSpace n)) (order : ℕ)
      (h : JointGrowth.ListedOn V near order X) :
      JointGrowth.ListedOn (V.recut (inside 0)) near order
        (Fin.snoc (fun i => recut (X i) _ _ (inside i)) D : Fin (u + 1 + 1) → PacketCore Tag F n b) := by
    refine h.append_recut D (fun Y' index' same' law' => ?_) inside ⟨_, (regime.admissible 0).2⟩
    have member' : (Y' (index' x)).core = Q.core := (same' x).trans operand
    let datum' : ComplexDatumLaw (Y' (index' x)).core := member' ▸ law
    obtain ⟨kept', rule', list'⟩ := leaves (Y' (index' x)) datum'
    exact ⟨JointGrowth.derivativeAtom (Y' (index' x)) datum' (j, false), derivative_of_member member' datum' law j,
      law'.appendDerivative (index' x) datum' (j, false) kept' rule' list'⟩
  exact ⟨D, done_of_core X A _ _ restrict inside ⟨record, charts⟩ (derivative_real_identity law j value) ⟨law, rfl⟩⟩

#print axioms polynomial_recorded
#print axioms monomial_recorded
#print axioms derivative_recorded

end Calculation

end Hilbert16.CleanRoom
