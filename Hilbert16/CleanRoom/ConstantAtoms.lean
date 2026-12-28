import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.RetargetedSourceEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ConstantFamilies
import Hilbert16.CleanRoom.ConstantPlan
import Hilbert16.CleanRoom.ExponentialSamples
import Hilbert16.CleanRoom.PolynomialCore
import Hilbert16.CleanRoom.TransferAlgebra
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.FramePolynomial.Pending.OverlayMonoLeft
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardAimed
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.PolynomialNextRequest
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
/-! # The constant coefficient on retained determinations -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation.Constant

open Filter Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.LocalElimination
open Hilbert16.InversePackets.DatumEstimates
open scoped Topology

open private sameCut_test from
  Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardAimed

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (law : ComplexDatumLaw C) (r : ℝ)

/-- No operand tag is needed for a constant. The empty product
of domains is the whole independent space. At a terminal leaf
the representative is the one ordinary coefficient.
Source: `04-calculus.tex:95–109,185–196,245–264`. -/
theorem raw_transfer (s : Bool) (a : PacketLabel m)
    (x : ComplexSpace (n+k)) (u v : T) : Transfers ((core C r).raw s a) x u v := by
  change Transfers (polyOrdinaryTerminalRaw (inputs C) (.constant r) s a) x u v
  unfold polyOrdinaryTerminalRaw
  split
  · intro old
    exact ⟨⟨v,old.contains,rfl⟩,EventuallyEq.rfl⟩
  · intro old
    let V : PolyRawRep (inputs C) s a := ⟨v,fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩
    exact ⟨⟨V,mem_iInter.mpr (fun j => Fin.elim0 j),rfl⟩,EventuallyEq.rfl⟩

def atoms : PacketAtom (core C r) → List (PacketAtom C)
  | .raw .. => []
  | .backgroundRaw j s a => [.backgroundRaw j s a]
  | .logarithm s j l => [.logarithm s j l]
  | .background s j l => [.background s j l]
  | .cutoff c => [.cutoff c]

variable {Q R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b (sourcePlan C law r Q).working ι}
  {E : ∀ q, PacketEvaluation C (A.test q)}
  {items : List (PacketAtom C)} {points : ι → ℂ} {cost : ComplexPathLiftControl}

theorem paid_atoms {t : PacketTest F n b (sourcePlan C law r Q).working}
    (Z : PacketEvaluation C t) (u : PacketAtom (core C r)) {z : ℂ}
    (old : z ∈ u.domain (evaluate C law r Q Z)) :
    ∀ c ∈ atoms C r u, z ∈ c.domain Z := by
  intro c hc
  cases u with
  | raw => contradiction
  | backgroundRaw j s a =>
    obtain rfl : c = .backgroundRaw j s a := List.mem_singleton.mp hc
    exact old
  | background s j l =>
    obtain rfl : c = .background s j l := List.mem_singleton.mp hc
    exact t.weaken_domain_subset (to_source C law r Q) (sign := s) (j := j) old
  | logarithm s j l =>
    obtain rfl : c = .logarithm s j l := List.mem_singleton.mp hc
    exact t.weaken_domain_subset (to_source C law r Q) (sign := s) (j := j) old
  | cutoff v =>
    obtain rfl : c = .cutoff v := List.mem_singleton.mp hc
    exact old

/-- The nonterminal and ordinary coefficients remain on their
owning rooms. The other atom comparisons are those of the one
source continuation returned for this finite request.
Source: `04-calculus.tex:95–109,223–241,245–264,692–705`. -/
theorem matched (L : ComplexPacketLiftFamily (D := law.choose) (R := demand C law r Q)
    A E items points cost) (held : LiftedPrefix L) (q : ι)
    (u : PacketAtom (core C r)) (old : points q ∈ u.domain (evaluate C law r Q (E q)))
    (listed : ∀ a ∈ atoms C r u, a ∈ items) (req : L.request = demand C law r R) :
    let t : PacketTest F n b (sourcePlan C law r R).working :=
      congrArg (fun X => (law.choose.plan X).working) req ▸ L.family.test q
    ∃ Z : PacketEvaluation C t, HEq (L.evaluation q) Z ∧
      points q ∈ u.domain (evaluate C law r R Z) ∧
      ∀ (v : RepresentativeAt u.function (u.evaluation (evaluate C law r Q (E q))).lift
            ((A.test q).input (points q)))
        (w : RepresentativeAt u.function (u.evaluation (evaluate C law r R Z)).lift
            (t.input (points q))),
        u.function.value v.representative =ᶠ[𝓝 ((A.test q).input (points q))]
          u.function.value w.representative := by
  have move := Exponential.label_target L q held
  cases L with
  | mk target family output cov ord service history ask test marks freeLog
      jets input start ready bound small geometry poly buffer domains germs =>
    change target = demand C law r R at req
    subst target
    refine ⟨output q,HEq.rfl,?_⟩
    cases u with
    | raw s a =>
      have here : points q ∈ polyLabelRoom (A.test q) s a := by
        have room : points q ∈ polyLabelRoom ((A.test q).weaken (PacketRequest.refines_refl _)) s a := old.1.1.2
        rwa [sameCut_test] at room
      obtain ⟨there,j,inside⟩ := move s a here
      have targetRoom : points q ∈
          polyLabelRoom ((family.test q).weaken (PacketRequest.refines_refl _)) s a := by
        rw [sameCut_test]
        exact there
      let targetMark := ((evaluate C law r R (output q)).raw s a).lift
      obtain ⟨v,_⟩ := ((evaluate C law r Q (E q)).raw s a).sample_representative old
      obtain ⟨w,eq⟩ := raw_transfer C r s a _ _ targetMark v
      have empty {W : PacketRequest m n k b} {U : PacketTest F n b W}
          (P : PacketTuple C 0) (p : PacketPolynomial 0)
          (X : ∀ i, PacketEvaluation (P.core i) U) :
          points q ∈ polyOperandRegion P p X s a := by
        unfold polyOperandRegion
        split
        · exact Set.mem_univ _
        · exact mem_iInter.mpr fun i => Fin.elim0 i
      refine ⟨ ⟨⟨⟨⟨((family.test q).room_ordinary_range inside).1,
          (family.test q).geometry.path_domain s j inside⟩,targetRoom⟩,
          ⟨w.representative,(input q).symm ▸ w.contains,w.same_lift⟩⟩, empty _ _ _⟩,?_⟩
      intro a' b'
      exact (a'.same_germ v).trans (eq.trans
        (w.same_germ ⟨b'.representative,input q ▸ b'.contains,b'.same_lift⟩))
    | backgroundRaw j s a =>
      have ha := listed (.backgroundRaw j s a) List.mem_cons_self
      exact ⟨domains q _ ha,germs q _ ha⟩
    | background s j l =>
      have ha := listed (.background s j l) List.mem_cons_self
      exact ⟨(family.test q).mem_weaken_domain_of_backstep (to_source C law r R) rfl
        (sign := s) (j := j) (domains q _ ha), germs q _ ha⟩
    | logarithm s j l =>
      have ha := listed (.logarithm s j l) List.mem_cons_self
      exact ⟨(family.test q).mem_weaken_domain_of_backstep (to_source C law r R) rfl
        (sign := s) (j := j) (domains q _ ha), germs q _ ha⟩
    | cutoff v =>
      have ha := listed (.cutoff v) List.mem_cons_self
      exact ⟨domains q _ ha,germs q _ ha⟩

#print axioms raw_transfer
#print axioms paid_atoms
#print axioms matched

end Hilbert16.CleanRoom.Calculation.Constant
