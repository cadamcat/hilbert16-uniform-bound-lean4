import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# The polynomial map reads only the shape of a request

Source: 03-separation.tex:93–103; 04-calculus.tex:95–127,245–313.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- Parent labels of the transitions of a request depend only on its transitions. -/
private theorem polyMapShape_transitionLabels_congr {R R' : PacketRequest m n k b}
    (h : R.transitions = R'.transitions) :
    polyTransitionLabels R = polyTransitionLabels R' := by
  unfold polyTransitionLabels
  rw [h]

/-- Child uses of the transitions of a request depend only on its transitions. -/
private theorem polyMapShape_transitionUses_congr (A : PacketTuple C s) (p : PacketPolynomial s)
    {R R' : PacketRequest m n k b} (h : R.transitions = R'.transitions) :
    polyTransitionUses A p R = polyTransitionUses A p R' := by
  unfold polyTransitionUses
  rw [h]

/-- Source labels of a request depend only on its labels. -/
private theorem polyMapShape_sourceLabels_congr (A : PacketTuple C s) (p : PacketPolynomial s)
    {R R' : PacketRequest m n k b} (h : R.labels = R'.labels) :
    polySourceLabels A p R = polySourceLabels A p R' := by
  unfold polySourceLabels
  rw [h]

/-- Transitions of the sources of a request depend only on its transitions. -/
private theorem polyMapShape_sourceTransitions_congr (A : PacketTuple C s)
    (p : PacketPolynomial s) {R R' : PacketRequest m n k b}
    (h : R.transitions = R'.transitions) :
    polySourceTransitions A p R = polySourceTransitions A p R' := by
  unfold polySourceTransitions
  rw [h]

/-- The transition closure of requests of the same shape has the same shape. -/
private theorem polyMapShape_transitionClosure (A : PacketTuple C s) (p : PacketPolynomial s)
    {R R' : PacketRequest m n k b} (h : R.SameGrowthShape R') :
    (polyTransitionClosure A p R).SameGrowthShape (polyTransitionClosure A p R') := by
  unfold PacketRequest.SameGrowthShape at h ⊢
  obtain ⟨hl, hd, ht, hw⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · show R.labels ∪ polyTransitionLabels R = R'.labels ∪ polyTransitionLabels R'
    rw [hl, polyMapShape_transitionLabels_congr ht]
  · show R.domainUses ++ polyTransitionUses A p R = R'.domainUses ++ polyTransitionUses A p R'
    rw [hd, polyMapShape_transitionUses_congr A p ht]
  · exact ht
  · exact hw

/-- The source request of requests of the same shape has the same shape. -/
private theorem polyMapShape_sourceRequest (A : PacketTuple C s) (p : PacketPolynomial s)
    {R R' : PacketRequest m n k b} (h : R.SameGrowthShape R') :
    (polySourceRequest A p R).SameGrowthShape (polySourceRequest A p R') := by
  unfold PacketRequest.SameGrowthShape at h ⊢
  obtain ⟨hl, hd, ht, hw⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · show R.labels ∪ polySourceLabels A p R = R'.labels ∪ polySourceLabels A p R'
    rw [hl, polyMapShape_sourceLabels_congr A p hl]
  · show R.domainUses ++ polySourceDomainUses A p R.domainUses ++
        polySourceDomainUses A p R.mainBandUses ++
        R.transitions.flatMap (polySourceTransitionUsesAt A p) =
      R'.domainUses ++ polySourceDomainUses A p R'.domainUses ++
        polySourceDomainUses A p R'.mainBandUses ++
        R'.transitions.flatMap (polySourceTransitionUsesAt A p)
    have hband : R.mainBandUses = R'.mainBandUses := by
      unfold PacketRequest.mainBandUses
      rw [hl]
    rw [hd, hband, ht]
  · show R.transitions ++ polySourceTransitions A p R =
      R'.transitions ++ polySourceTransitions A p R'
    rw [ht, polyMapShape_sourceTransitions_congr A p ht]
  · exact hw

/-- The ordinary source request of requests of the same shape has the same shape. -/
private theorem polyMapShape_ordinarySourceRequest (A : PacketTuple C s) (p : PacketPolynomial s)
    {R R' : PacketRequest m n k b} (h : R.SameGrowthShape R') :
    (polyOrdinarySourceRequest A p R).SameGrowthShape (polyOrdinarySourceRequest A p R') := by
  have hs := polyMapShape_sourceRequest A p h
  unfold PacketRequest.SameGrowthShape at hs ⊢
  exact hs

/-- Joining a base request with prepared requests keeps the shape, when the base request and
each prepared request keep it. -/
private theorem polyMapShape_joinPreparedRequests {X X' : PacketRequest m n k b}
    {reqs reqs' : Fin s → PacketRequest m n k b} (hX : X.SameGrowthShape X')
    (hreqs : ∀ i, (reqs i).SameGrowthShape (reqs' i)) :
    (joinPreparedRequests X reqs).SameGrowthShape (joinPreparedRequests X' reqs') := by
  unfold PacketRequest.SameGrowthShape at hX hreqs ⊢
  obtain ⟨hl, hd, ht, hw⟩ := hX
  have hl' : ∀ i, (reqs i).labels = (reqs' i).labels := fun i => (hreqs i).1
  have hd' : ∀ i, (reqs i).domainUses = (reqs' i).domainUses := fun i => (hreqs i).2.1
  have ht' : ∀ i, (reqs i).transitions = (reqs' i).transitions := fun i => (hreqs i).2.2.1
  have hw' : ∀ i, (reqs i).derivatives = (reqs' i).derivatives := fun i => (hreqs i).2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · show X.labels ∪ Finset.univ.biUnion (fun i => (reqs i).labels) =
      X'.labels ∪ Finset.univ.biUnion (fun i => (reqs' i).labels)
    simp only [hl, hl']
  · show X.domainUses ++ (List.finRange s).flatMap (fun i => (reqs i).domainUses) =
      X'.domainUses ++ (List.finRange s).flatMap (fun i => (reqs' i).domainUses)
    simp only [hd, hd']
  · show X.transitions ++ (List.finRange s).flatMap (fun i => (reqs i).transitions) =
      X'.transitions ++ (List.finRange s).flatMap (fun i => (reqs' i).transitions)
    simp only [ht, ht']
  · show X.derivatives ∪ Finset.univ.biUnion (fun i => (reqs i).derivatives) =
      X'.derivatives ∪ Finset.univ.biUnion (fun i => (reqs' i).derivatives)
    simp only [hw, hw']

/-- If the input maps' growth constants and preparations read only the shape of a request, so do the
polynomial map's. Source: 04-calculus.tex:95–127,245–313. -/
theorem polyOrdinaryMap_growthControlInvariant (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    (hinv : ∀ (i : Fin s) (L L' : PacketRequest m n k b), L.SameGrowthShape L' →
      (∀ K, (A.evaluationMap i).growthTransport L K = (A.evaluationMap i).growthTransport L' K) ∧
        ((A.evaluationMap i).prepare L).SameGrowthShape ((A.evaluationMap i).prepare L')) :
    ∀ L L' : PacketRequest m n k b, L.SameGrowthShape L' →
      (∀ K, polyGrowthTransport A p L K = polyGrowthTransport A p L' K) ∧
        ((polyOrdinaryEvaluationMap A p).prepare L).SameGrowthShape
          ((polyOrdinaryEvaluationMap A p).prepare L') := by
  intro L L' hLL
  have hl : L.labels = L'.labels := hLL.1
  have hw : L.derivatives = L'.derivatives := hLL.2.2.2
  have hsrc := polyMapShape_ordinarySourceRequest A.toPacketTuple p
    (polyMapShape_transitionClosure A.toPacketTuple p hLL)
  have hG : ∀ K, polyInputGrowth A p L K = polyInputGrowth A p L' K := by
    intro K
    unfold polyInputGrowth
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [(hinv e _ _ hsrc).1 K]
  refine ⟨fun K => ?_, ?_⟩
  · unfold polyGrowthTransport polyGrowthLabels
    rw [hG K, hl, hLL.2.1, hw]
  · exact polyMapShape_joinPreparedRequests hsrc fun i => (hinv i _ _ hsrc).2

end Hilbert16.PacketCalculus
