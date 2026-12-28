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
import Hilbert16.CleanRoom.ExponentialSamples
import Hilbert16.CleanRoom.TransferAlgebra
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.FramePolynomial.Pending.OverlayMonoLeft
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardAimed
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.Readiness
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.Response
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
/-! # Sample comparisons for captured polynomial atoms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial

open Hilbert16.CleanRoom Hilbert16.CleanRoom.Calculation

open Filter Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.LocalElimination Hilbert16.PacketCalculus.SourceDemand
open Hilbert16.InversePackets.DatumEstimates
open scoped Topology

open private sameCut_test from
  Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardAimed

variable {T : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} (X : PacketTuple C s)
  (maps : ∀ i, LooseEvaluationMap C (X.core i)) (p : PacketPolynomial s) (law : ComplexDatumLaw C)

/-- The nonterminal operand reads needed at one polynomial label.
Only the owning band enters this comparison. The target uses the
captured evaluation at the returned chart sample.
Source: `04-calculus.tex:95–109,223–241,245–313`. -/
structure RawSampleTransport where
  reads : Bool → (j : Fin m) → Space j.val → List (PacketAtom C)
  occurs : ∀ {R : PacketRequest m n k b} (t : PacketTest F n b R)
    (side : Bool) (j : Fin m) (α : Space j.val) (z : ℂ),
    t.RawSampleOccurrence side j.castSucc z → ∀ a ∈ reads side j α, a.OccursAt t z
  paid : ∀ (Q : PacketRequest m n k b) (t : PacketTest F n b (sourcePlan X maps p law Q).working)
    (E : PacketEvaluation C t) (side : Bool) (j : Fin m) (α : Space j.val) (z : ℂ),
    z ∈ (evaluate X maps p law Q E).domain side ⟨j.castSucc, α⟩ →
    ∀ a ∈ reads side j α, z ∈ a.domain E
  matchRaw : ∀ (R Q : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (sourcePlan X maps p law Q).working ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (items : List (PacketAtom C)) (points : ι → ℂ) (cost : ComplexPathLiftControl)
    (L : ComplexPacketLiftFamily (D := law.choose) (R := demand X maps p law Q) A E items points cost)
    (_held : LiftedPrefix L)
    (q : ι) (side : Bool) (j : Fin m) (α : Space j.val),
    points q ∈ (evaluate X maps p law Q (E q)).domain side ⟨j.castSucc, α⟩ →
    (∀ a ∈ reads side j α, a ∈ items) →
    ∀ (req : L.request = demand X maps p law R),
    let t : PacketTest F n b (sourcePlan X maps p law R).working :=
      congrArg (fun U => (law.choose.plan U).working) req ▸ L.family.test q
    ∃ Z : PacketEvaluation C t, HEq (L.evaluation q) Z ∧
      let a : PacketAtom (polyOrdinaryTerminalCore X p) := .raw side ⟨j.castSucc, α⟩
      points q ∈ a.domain (evaluate X maps p law R Z) ∧
      ∀ (v : RepresentativeAt a.function (a.evaluation (evaluate X maps p law Q (E q))).lift
            ((A.test q).input (points q)))
        (w : RepresentativeAt a.function (a.evaluation (evaluate X maps p law R Z)).lift
            (t.input (points q))),
        a.function.value v.representative =ᶠ[𝓝 ((A.test q).input (points q))]
          a.function.value w.representative

variable (rawReads : RawSampleTransport X maps p law)

/-- Terminal coefficients have their ordinary representative on any mark. -/
theorem terminal_raw_transfer (side : Bool) (ν : Space m)
    (x : ComplexSpace (n+k)) (u v : T) :
    Transfers ((polyOrdinaryTerminalCore X p).raw side (PacketLabel.leaf m ν)) x u v := by
  change Transfers (polyOrdinaryTerminalRaw X p side (PacketLabel.leaf m ν)) x u v
  rw [polyOrdinaryTerminalRaw_leaf]
  intro old
  exact ⟨⟨v,old.contains,rfl⟩,EventuallyEq.rfl⟩

def atoms : PacketAtom (polyOrdinaryTerminalCore X p) → List (PacketAtom C)
  | .raw side ⟨depth, label⟩ =>
      Fin.lastCases (motive := fun depth => Space depth.val → List (PacketAtom C))
        (fun _ => []) (rawReads.reads side) depth label
  | .backgroundRaw j s a => [.backgroundRaw j s a]
  | .logarithm s j l => [.logarithm s j l]
  | .background s j l => [.background s j l]
  | .cutoff c => [.cutoff c]

variable {Q R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b (sourcePlan X maps p law Q).working ι}
  {E : ∀ q, PacketEvaluation C (A.test q)}
  {items : List (PacketAtom C)} {points : ι → ℂ} {cost : ComplexPathLiftControl}

theorem paid_atoms {t : PacketTest F n b (sourcePlan X maps p law Q).working}
    (Z : PacketEvaluation C t) (u : PacketAtom (polyOrdinaryTerminalCore X p)) {z : ℂ}
    (old : z ∈ u.domain (evaluate X maps p law Q Z)) :
    ∀ c ∈ atoms X maps p law rawReads u, z ∈ c.domain Z := by
  intro c hc
  cases u with
  | raw s a =>
    obtain ⟨d,v⟩ := a
    induction d using Fin.lastCases with
    | last => simp [atoms] at hc
    | cast j =>
      apply rawReads.paid Q t Z s j v z old c
      simpa [atoms] using hc
  | backgroundRaw j s a =>
    obtain rfl : c = .backgroundRaw j s a := List.mem_singleton.mp hc
    exact old
  | background s j l =>
    obtain rfl : c = .background s j l := List.mem_singleton.mp hc
    exact t.weaken_domain_subset (to_source X maps p law Q) (sign := s) (j := j) old
  | logarithm s j l =>
    obtain rfl : c = .logarithm s j l := List.mem_singleton.mp hc
    exact t.weaken_domain_subset (to_source X maps p law Q) (sign := s) (j := j) old
  | cutoff v =>
    obtain rfl : c = .cutoff v := List.mem_singleton.mp hc
    exact old

/-- Each prefix needed by a nonterminal raw retains its signed occurrence.
Source: `04-calculus.tex:95–109,128–133,147–153,245–264`. -/
theorem occurs_atoms {R : PacketRequest m n k b} {t : PacketTest F n b R}
    (u : PacketAtom (polyOrdinaryTerminalCore X p)) {z : ℂ}
    (occurrence : u.OccursAt t z) : ∀ c ∈ atoms X maps p law rawReads u, c.OccursAt t z := by
  intro c hc
  cases u with
  | raw side a =>
    obtain ⟨d,v⟩ := a
    induction d using Fin.lastCases with
    | last => simp [atoms] at hc
    | cast j =>
      apply rawReads.occurs t side j v z occurrence c
      simpa [atoms] using hc
  | backgroundRaw l side a =>
    obtain rfl : c = .backgroundRaw l side a := List.mem_singleton.mp hc
    exact occurrence
  | background side j l =>
    obtain rfl : c = .background side j l := List.mem_singleton.mp hc
    exact occurrence
  | logarithm side j l =>
    obtain rfl : c = .logarithm side j l := List.mem_singleton.mp hc
    exact occurrence
  | cutoff v =>
    obtain rfl : c = .cutoff v := List.mem_singleton.mp hc
    exact occurrence

/-- The nonterminal and ordinary coefficients remain on their
owning rooms. The other atom comparisons are those of the one
source continuation returned for this finite request.
Source: `04-calculus.tex:95–109,223–241,245–264,692–705`. -/
theorem matched (L : ComplexPacketLiftFamily (D := law.choose) (R := demand X maps p law Q)
    A E items points cost) (held : LiftedPrefix L) (q : ι)
    (u : PacketAtom (polyOrdinaryTerminalCore X p)) (old : points q ∈ u.domain (evaluate X maps p law Q (E q)))
    (listed : ∀ a ∈ atoms X maps p law rawReads u, a ∈ items) (req : L.request = demand X maps p law R) :
    let t : PacketTest F n b (sourcePlan X maps p law R).working :=
      congrArg (fun X => (law.choose.plan X).working) req ▸ L.family.test q
    ∃ Z : PacketEvaluation C t, HEq (L.evaluation q) Z ∧
      points q ∈ u.domain (evaluate X maps p law R Z) ∧
      ∀ (v : RepresentativeAt u.function (u.evaluation (evaluate X maps p law Q (E q))).lift
            ((A.test q).input (points q)))
        (w : RepresentativeAt u.function (u.evaluation (evaluate X maps p law R Z)).lift
            (t.input (points q))),
        u.function.value v.representative =ᶠ[𝓝 ((A.test q).input (points q))]
          u.function.value w.representative := by
  cases u
  case raw s a =>
    obtain ⟨d,v⟩ := a
    induction d using Fin.lastCases with
    | cast j =>
      apply rawReads.matchRaw R Q ι A E items points cost L held q s j v old _ req
      simpa [atoms] using listed
    | last =>
      have move := Exponential.label_target L q held
      cases L with
      | mk target family output cov ord service history ask test marks freeLog
          jets input start ready bound small geometry poly buffer domains germs =>
        change target = demand X maps p law R at req
        subst target
        refine ⟨output q,HEq.rfl,?_⟩
        have here : points q ∈ polyLabelRoom (A.test q) s (PacketLabel.leaf m v) := by
          have room : points q ∈ polyLabelRoom
              ((A.test q).weaken (PacketRequest.refines_refl _)) s (PacketLabel.leaf m v) := old.1.1.2
          rwa [sameCut_test] at room
        obtain ⟨there,j,inside⟩ := move s (PacketLabel.leaf m v) here
        have targetRoom : points q ∈ polyLabelRoom
            ((family.test q).weaken (PacketRequest.refines_refl _)) s (PacketLabel.leaf m v) := by
          rw [sameCut_test]
          exact there
        let targetMark := ((evaluate X maps p law R (output q)).raw s (PacketLabel.leaf m v)).lift
        obtain ⟨u,_⟩ := ((evaluate X maps p law Q (E q)).raw s (PacketLabel.leaf m v)).sample_representative old
        obtain ⟨w,eq⟩ := terminal_raw_transfer X p s v _ _ targetMark u
        refine ⟨⟨⟨⟨⟨((family.test q).room_ordinary_range inside).1,
          (family.test q).geometry.path_domain s j inside⟩,targetRoom⟩,
          ⟨w.representative,(input q).symm ▸ w.contains,w.same_lift⟩⟩, ?_⟩,?_⟩
        · simp [polyOperandRegion]
        · intro a' b'
          exact (a'.same_germ u).trans (eq.trans
            (w.same_germ ⟨b'.representative,input q ▸ b'.contains,b'.same_lift⟩))
  all_goals
    cases L with
    | mk target family output cov ord service history ask test marks freeLog
        jets input start ready bound small geometry poly buffer domains germs =>
      change target = demand X maps p law R at req
      subst target
      refine ⟨output q,HEq.rfl,?_⟩
      have ha := listed _ List.mem_cons_self
      refine ⟨?_,germs q _ ha⟩
      first
      | exact domains q _ ha
      | exact (family.test q).mem_weaken_domain_of_backstep (to_source X maps p law R) rfl
          (domains q _ ha)

#print axioms terminal_raw_transfer
#print axioms paid_atoms
#print axioms matched

end Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial
