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
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.TransferAlgebra
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.FramePolynomial.Pending.OverlayMonoLeft
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.GermCopies
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.MapSamples
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.PolyOccurrenceCoverage
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.PolynomialNextRequest
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
/-! # Local samples of the finite polynomial map -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial

open Filter Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.CleanRoom
open scoped Topology

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} (X : PacketTuple C s)
  (maps : ∀ i, LooseEvaluationMap C (X.core i)) (p : PacketPolynomial s)

private abbrev outputMap := polyOrdinaryFullMap (polySourceTuple X maps) p

private def operandReads (transport : ∀ i, MapSampleTransport (maps i)) (side : Bool)
    (j : Fin m) (label : Space j.val) : List (PacketAtom C) :=
  (List.finRange s).flatMap fun i =>
    (polyRawSourcePrefixes X side p j.castSucc label).toList.flatMap fun β =>
      (transport i).reads (.raw side ⟨j.castSucc, β⟩)

private def polynomialReads (transport : ∀ i, MapSampleTransport (maps i)) :
    PacketAtom (polyOrdinaryTerminalCore X p) → List (PacketAtom C)
  | .raw side ⟨d,label⟩ =>
      Fin.lastCases (motive := fun d => Space d.val → List (PacketAtom C))
        (fun _ => []) (operandReads X maps p transport side) d label
  | .backgroundRaw l side a => [.backgroundRaw l side a]
  | .background side j l => [.background side j l]
  | .logarithm side j l => [.logarithm side j l]
  | .cutoff c => [.cutoff c]

section Samples

variable {R S U V : PacketRequest m n k b}
    (old : (polyPrepReq X maps p R).Refines U) (next : (polyPrepReq X maps p S).Refines V)
    {t : PacketTest F n b U} {u : PacketTest F n b V}
    (E : PacketEvaluation C t) (G : PacketEvaluation C u) (z : ℂ)

private theorem nextLabelRoom (side : Bool) (a : PacketLabel m)
    (rooms : ∀ side j, z ∈ (t.geometry.room side j).domain → z ∈ (u.geometry.room side j).domain)
    (here : z ∈ polyLabelRoom (t.weaken (polyOverlay_refines_right X maps p old)) side a) :
    z ∈ polyLabelRoom (u.weaken (polyOverlay_refines_right X maps p next)) side a ∧
      ∃ j, z ∈ (u.geometry.room side j).domain := by
  let h := polyOverlay_refines_right X maps p old
  let h' := polyOverlay_refines_right X maps p next
  have move (j : Fin m) (inside : z ∈ ((t.weaken h).geometry.room side j).domain) :=
    rooms side j (t.weaken_domain_subset h inside)
  by_cases length : a.1.val < m
  · simp only [polyLabelRoom, dite_eq_left length] at here ⊢
    have j := move _ here
    exact ⟨u.mem_weaken_domain_of_backstep h' rfl j,_,j⟩
  · simp only [polyLabelRoom, dite_eq_right length] at here ⊢
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp here
    have there := move j hj
    exact ⟨Set.mem_iUnion.mpr ⟨j,u.mem_weaken_domain_of_backstep h' rfl there⟩,j,there⟩

private theorem rawDomain_of_copies (side : Bool) (a : PacketLabel m)
    (rooms : ∀ side j, z ∈ (t.geometry.room side j).domain → z ∈ (u.geometry.room side j).domain)
    (input : u.input z = t.input z)
    (here : z ∈ (polyEvalOfBase X maps p old E).domain side a)
    (copies : Transfers ((polyOrdinaryTerminalCore X p).raw side a) (t.input z)
      ((polyEvalOfBase X maps p old E).raw side a).lift ((polyEvalOfBase X maps p next G).raw side a).lift)
    (operands : a.1.val = m ∨ ∀ β ∈ polyRawSourcePrefixes X side p a.1 a.2, ∀ i,
      z ∈ (polyOperandEvaluation X maps p S V next G i).domain side ⟨a.1, β⟩) :
    AtomSample (polyEvalOfBase X maps p old E) (polyEvalOfBase X maps p next G) z (.raw side a) := by
  obtain ⟨labelRoom,j,inside⟩ := nextLabelRoom X maps p old next z side a rooms here.1.1.2
  obtain ⟨r,_⟩ := ((polyEvalOfBase X maps p old E).raw side a).sample_representative here
  obtain ⟨q,_⟩ := copies r
  refine ⟨⟨⟨⟨⟨(u.room_ordinary_range inside).1, u.geometry.path_domain side j inside⟩,
    labelRoom⟩, ⟨q.representative,input.symm ▸ q.contains,q.same_lift⟩⟩,?_⟩,copies⟩
  unfold polyOperandRegion
  split
  · exact mem_univ _
  · rename_i nonterminal
    exact mem_iInter.mpr fun i => mem_iInter.mpr fun β => mem_iInter.mpr fun used =>
      operands.resolve_left nonterminal β used i

private theorem polynomialTerminals (side : Bool) (ν : Space m)
    (rooms : ∀ side j, z ∈ (t.geometry.room side j).domain → z ∈ (u.geometry.room side j).domain)
    (input : u.input z = t.input z)
    (here : z ∈ (polyEvalOfBase X maps p old E).domain side (PacketLabel.leaf m ν)) :
    AtomSample (polyEvalOfBase X maps p old E) (polyEvalOfBase X maps p next G) z
      (.raw side (PacketLabel.leaf m ν)) := by
  apply rawDomain_of_copies X maps p old next E G z _ _ rooms input here
  · change Transfers (polyOrdinaryTerminalRaw X p side (PacketLabel.leaf m ν)) _ _ _
    rw [polyOrdinaryTerminalRaw_leaf]
    intro r
    exact ⟨⟨((polyEvalOfBase X maps p next G).raw side (PacketLabel.leaf m ν)).lift,
      r.contains,rfl⟩,EventuallyEq.rfl⟩
  · exact Or.inl rfl

end Samples

/-- The selected polynomial evaluation transports precisely the prefixes
read by its convolution fiber. The terminal raws use the ordinary coefficient,
and the remaining atom types reuse the ambient evaluation.
Source: `04-calculus.tex:95–109,223–241,245–313`. -/
def polynomialMapSamples (transport : ∀ i, MapSampleTransport (maps i)) :
    MapSampleTransport (outputMap X maps p) where
  reads := polynomialReads X maps p transport
  occurs := by
    intro R t a z occurrence e member
    cases a with
    | raw side a =>
      obtain ⟨d,label⟩ := a
      induction d using Fin.lastCases with
      | last => simp [polynomialReads] at member
      | cast j =>
        simp only [polynomialReads, Fin.lastCases_castSucc, operandReads] at member
        obtain ⟨i,_,member⟩ := List.mem_flatMap.mp member
        obtain ⟨β,_,read⟩ := List.mem_flatMap.mp member
        exact (transport i).occurs t (.raw side ⟨j.castSucc, β⟩) z occurrence e read
    | backgroundRaw l side a =>
      obtain rfl : e = .backgroundRaw l side a := List.mem_singleton.mp member
      exact occurrence
    | background side j l =>
      obtain rfl : e = .background side j l := List.mem_singleton.mp member
      exact occurrence
    | logarithm side j l =>
      obtain rfl : e = .logarithm side j l := List.mem_singleton.mp member
      exact occurrence
    | cutoff c =>
      obtain rfl : e = .cutoff c := List.mem_singleton.mp member
      exact occurrence
  paid := by
    intro R U prepares t E a z old e member
    cases a with
    | raw side a =>
      obtain ⟨d,v⟩ := a
      induction d using Fin.lastCases with
      | last => simp [polynomialReads] at member
      | cast j =>
        simp only [polynomialReads, Fin.lastCases_castSucc, operandReads] at member
        obtain ⟨i,_,member⟩ := List.mem_flatMap.mp member
        obtain ⟨β,hβ,hm⟩ := List.mem_flatMap.mp member
        let W := polyOrdinarySourceRequest X p (polyTransitionClosure X p R)
        let P := commonSourcePreparation { X with evaluationMap := maps } W
        exact (transport i).paid ((P.source i).trans prepares) E (.raw side ⟨j.castSucc, β⟩) z
          (polyEvalOfBase_factor X maps p prepares E i β (Finset.mem_toList.mp hβ) old) e hm
    | backgroundRaw l side a =>
      have eq := List.mem_singleton.mp member
      subst e
      exact old
    | background side j l =>
      have eq := List.mem_singleton.mp member
      subst e
      exact t.weaken_domain_subset (polyOverlay_refines_right X maps p prepares) old
    | logarithm side j l =>
      have eq := List.mem_singleton.mp member
      subst e
      exact t.weaken_domain_subset (polyOverlay_refines_right X maps p prepares) old
    | cutoff c =>
      have eq := List.mem_singleton.mp member
      subst e
      exact old
  matchSample := by
    intro R S U V old next t u E G a z input ordinary rooms covered known
    cases a with
    | raw side a =>
      obtain ⟨d,v⟩ := a
      induction d using Fin.lastCases with
      | last => exact polynomialTerminals X maps p old next E G z side v rooms input covered
      | cast j =>
        let A := polySourceTuple X maps
        let P := commonSourcePreparation A (polyOrdinarySourceRequest X p (polyTransitionClosure X p R))
        let P' := commonSourcePreparation A (polyOrdinarySourceRequest X p (polyTransitionClosure X p S))
        have comparisons (β : Space j.val) (used : β ∈ polyRawSourcePrefixes X side p j.castSucc v)
            (i : Fin s) : AtomSample (polyOperandEvaluation X maps p R U old E i)
              (polyOperandEvaluation X maps p S V next G i) z (.raw side ⟨j.castSucc, β⟩) := by
          apply (transport i).matchSample ((P.source i).trans old) ((P'.source i).trans next)
            E G (.raw side ⟨j.castSucc, β⟩) z input ordinary rooms (polyEvalOfBase_factor X maps p old E i β used covered)
          intro c hc
          apply known c
          simp only [polynomialReads, Fin.lastCases_castSucc, operandReads]
          exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_flatMap.mpr
            ⟨β, Finset.mem_toList.mpr used, hc⟩⟩
        have copies : ∀ β ∈ polyRawSourcePrefixes X side p j.castSucc v, ∀ i,
            Transfers ((X.core i).raw side ⟨j.castSucc, β⟩) (t.input z) (E.lift side j) (G.lift side j) := by
          intro β used i
          have germ := (comparisons β used i).2
          change Transfers ((X.core i).raw side ⟨j.castSucc, β⟩) _
            ((polyOperandEvaluation X maps p R U old E i).raw side ⟨j.castSucc, β⟩).lift
            ((polyOperandEvaluation X maps p S V next G i).raw side ⟨j.castSucc, β⟩).lift at germ
          have oldLift := (maps i).evaluateOverlay_lift ((P.source i).trans old) E
          have newLift := (maps i).evaluateOverlay_lift ((P'.source i).trans next) G
          rw [PacketEvaluation.raw_lift, PacketEvaluation.raw_lift,
            show (polyOperandEvaluation X maps p R U old E i).lift = E.lift from oldLift,
            show (polyOperandEvaluation X maps p S V next G i).lift = G.lift from newLift] at germ
          exact germ
        apply rawDomain_of_copies X maps p old next E G z side ⟨j.castSucc, v⟩ rooms input covered
        · rw [PacketEvaluation.raw_lift, PacketEvaluation.raw_lift]
          have oldLift := (outputMap X maps p).evaluateOverlay_lift old E
          have newLift := (outputMap X maps p).evaluateOverlay_lift next G
          rw [show (polyEvalOfBase X maps p old E).lift = E.lift from oldLift,
            show (polyEvalOfBase X maps p next G).lift = G.lift from newLift]
          exact nonterminal_transfers X p side j v _ _ _ copies
        · exact Or.inr fun β used i => (comparisons β used i).1
    | backgroundRaw l side a => exact known _ List.mem_cons_self
    | background side j l =>
      obtain ⟨inside,germ⟩ := known (.background side j l) List.mem_cons_self
      exact ⟨u.mem_weaken_domain_of_backstep (polyOverlay_refines_right X maps p next) rfl inside,germ⟩
    | logarithm side j l =>
      obtain ⟨inside,germ⟩ := known (.logarithm side j l) List.mem_cons_self
      exact ⟨u.mem_weaken_domain_of_backstep (polyOverlay_refines_right X maps p next) rfl inside,germ⟩
    | cutoff c => exact known _ List.mem_cons_self

#print axioms polynomialMapSamples

end Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial
