import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.JoinRoomFits
import Hilbert16.PacketCalculus.Pending.PolySourceRoomFit
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
/-! # Room fit of the polynomial preparation -/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/- Proof sketch. Write `A' := A.toPacketTuple`, `S R := polyOrdinarySourceRequest A' p
(polyTransitionClosure A' p R)`, `M e := A.evaluationMap e`. The preparation is
`R ↦ joinPreparedRequests (S R) (fun e => (M e).prepare (S R))` (`commonSourcePreparation`,
PreparedPolynomialEvaluations.lean:312; `rfl`). Let `hS X hX := polySource_roomFit A' p hX`
(Pending/PolySourceRoomFit.lean) for `X := C` (`List.mem_cons_self`) and `X := A.core e`
(`List.mem_cons_of_mem`, `List.mem_map`, `List.mem_finRange`).
(0) `prepare_refines`: for `R.Refines R'`, `S R ⊑ S R'` (`(hS C _).prepare_refines`), each
`(M e).prepare (S R) ⊑ (M e).prepare (S R')` (`(M e).prepare_roomFit.prepare_refines`), and the join
is monotone in all its arguments for `Refines` (prove it here as in
`joinPreparedRequests_growthExtension`: unions of items and requirements, `max` of the orders, the
common room, which shrinks).
(1) `prepare_roomFits R R' O hRR' hfit hJ` with `hJ : join (S R) _ ⊑ O`. Then `S R ⊑ O`
(`joinPreparedRequests_refines_base`, `.trans hJ`) and `(M e).prepare (S R) ⊑ O`
(`joinPreparedRequests_refines_member` with `fun j => (M j).controlsLoose _`, `.trans hJ`).
  (a) Base part: `(hS C _).prepare_roomFits R R' O hRR' hfit _ : OrdinaryRoomFits C O (S R')`.
  (b) Input `e`: put `O'' := (S R).overlay O`; `(S R).Refines O''` (items of `S R`, the rest of `O`,
  which `S R` refines) and `R.overlay O'' = R.overlay O` (`PacketRequest.overlay` keeps the first
  request's items and the second one's room, controls and requirements), as in the sketch of
  `PreparationRoomFit.comp` (Blueprint/Pending/PreparationRoomFitComp.lean). So
  `(hS (A.core e) _).prepare_roomFits R R' O'' hRR' hfit _ :
  OrdinaryRoomFits (A.core e) ((S R).overlay O) (S R')`, and the field of the input map,
  `(M e).prepare_roomFit.prepare_roomFits (S R) (S R') O _ this _`, gives
  `OrdinaryRoomFits C O ((M e).prepare (S R'))`.
  (c) `ordinaryRoomFits_joinPreparedRequests (a) (fun e => (b))` (Pending/JoinRoomFits.lean).
source: 03-separation.tex:91–98,106–112,1146–1162; 04-calculus.tex:46–77,245–313.
constants: none. -/
/-- The first two steps of the polynomial preparation: the transition closure, then the source
request. -/
private abbrev polySourceStep (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) : PacketRequest m n k b :=
  polyOrdinarySourceRequest A p (polyTransitionClosure A p R)

/-- The join is monotone for request refinement in the request and in every prepared request:
unions of the items, derivative words and requirements, the largest orders, the other
controls of the request, and the common room, which shrinks. -/
private theorem joinPreparedRequests_refines_mono {L R : PacketRequest m n k b}
    {reqsL reqsR : Fin s → PacketRequest m n k b} (h : L.Refines R)
    (hreqs : ∀ i, (reqsL i).Refines (reqsR i)) :
    (joinPreparedRequests L reqsL).Refines (joinPreparedRequests R reqsR) := by
  rcases h with ⟨hl, hj, hd, huses, hw, he, htr, hn, hjet, hT, hb, hs, hg, hreq⟩
  have hset : commonOrdinarySet R reqsR ⊆ commonOrdinarySet L reqsL := by
    rintro z ⟨hzR, hzi⟩
    refine ⟨hs hzR, Set.mem_iInter.mpr fun i => ?_⟩
    exact (hreqs i).2.2.2.2.2.2.2.2.2.2.2.1 (Set.mem_iInter.mp hzi i)
  have hsetL : commonLargerSet R reqsR ⊆ commonLargerSet L reqsL := by
    rintro z ⟨hzR, hzi⟩
    refine ⟨hg hzR, Set.mem_iInter.mpr fun i => ?_⟩
    exact (hreqs i).2.2.2.2.2.2.2.2.2.2.2.2.1 (Set.mem_iInter.mp hzi i)
  refine ⟨?_, hj, ?_, ?_, hw, he, ?_, hn, ?_, ?_, hb, hset, hsetL, ?_⟩
  · intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact Finset.mem_union_left _ (hl ha)
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ha
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (hreqs i).1 hi⟩)
  · change L.derivatives ∪ Finset.univ.biUnion (fun i => (reqsL i).derivatives) ⊆
      R.derivatives ∪ Finset.univ.biUnion (fun i => (reqsR i).derivatives)
    exact Finset.union_subset_union hd (Finset.biUnion_mono fun i _ => (hreqs i).2.2.1)
  · intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact List.mem_append_left _ (huses u hu)
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hu
      exact List.mem_append_right _
        (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, (hreqs i).2.2.2.1 u hi⟩)
  · intro t htm
    rcases List.mem_append.mp htm with htm | htm
    · exact List.mem_append_left _ (htr t htm)
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp htm
      exact List.mem_append_right _
        (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, (hreqs i).2.2.2.2.2.2.1 t hi⟩)
  · change max L.jetOrder (Finset.univ.sup fun i => (reqsL i).jetOrder) ≤
      max R.jetOrder (Finset.univ.sup fun i => (reqsR i).jetOrder)
    exact max_le_max hjet (Finset.sup_mono_fun fun i _ => (hreqs i).2.2.2.2.2.2.2.2.1)
  · change max L.taylorOrder (Finset.univ.sup fun i => (reqsL i).taylorOrder) ≤
      max R.taylorOrder (Finset.univ.sup fun i => (reqsR i).taylorOrder)
    exact max_le_max hT (Finset.sup_mono_fun fun i _ => (hreqs i).2.2.2.2.2.2.2.2.2.1)
  · intro U hU
    rcases List.mem_append.mp hU with hU | hU
    · exact List.mem_append_left _ (hreq U hU)
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hU
      exact List.mem_append_right _
        (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, (hreqs i).2.2.2.2.2.2.2.2.2.2.2.2.2 U hi⟩)

/-- A request refines its overlay onto a request it refines. -/
private theorem refines_overlay_self {S O : PacketRequest m n k b} (h : S.Refines O) :
    S.Refines (S.overlay O) := by
  rcases h with ⟨-, hj, -, -, hw, he, -, hn, hjet, hT, hb, hs, hg, hreq⟩
  exact ⟨Finset.Subset.refl _, hj, Finset.Subset.refl _, fun _ hu => hu, hw, he, fun _ ht => ht,
    hn, hjet, hT, hb, hs, hg, hreq⟩

/-- The preparation of the polynomial packet has the room-fit clause of the polynomial core over
the base.
Source: 03-separation.tex:91–98,106–112,1146–1162; 04-calculus.tex:46–77,245–313. -/
theorem polyOrdinaryEvaluationMap_roomFit (A : LooseSourceTuple C s) (p : PacketPolynomial s) :
    PreparationRoomFit C (polyOrdinaryTerminalCore A.toPacketTuple p)
      (polyOrdinaryEvaluationMap A p).prepare := by
  have hC : C ∈ polyBaseCores A.toPacketTuple := List.mem_cons_self
  have hE : ∀ e, A.core e ∈ polyBaseCores A.toPacketTuple := fun e =>
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, List.mem_finRange e, rfl⟩)
  -- the source step on the base core; its monotonicity is its `prepare_refines` field
  have hSC := polySource_roomFit A.toPacketTuple p hC
  refine ⟨fun R R' hRR' => ?_, fun R R' O hRR' hfit hJ => ?_⟩
  · have hS := hSC.prepare_refines R R' hRR'
    exact joinPreparedRequests_refines_mono hS
      (fun e => (A.evaluationMap e).prepare_roomFit.prepare_refines _ _ hS)
  · -- the source request and every input preparation of `R` are refined by `O`
    have hSO : (polySourceStep A.toPacketTuple p R).Refines O :=
      (joinPreparedRequests_refines_base (polySourceStep A.toPacketTuple p R)
        (fun j => (A.evaluationMap j).prepare (polySourceStep A.toPacketTuple p R))).trans hJ
    have hMO : ∀ e, ((A.evaluationMap e).prepare (polySourceStep A.toPacketTuple p R)).Refines O :=
      fun e => (joinPreparedRequests_refines_member (polySourceStep A.toPacketTuple p R)
        (fun j => (A.evaluationMap j).prepare (polySourceStep A.toPacketTuple p R))
        (fun j => (A.evaluationMap j).controlsLoose (polySourceStep A.toPacketTuple p R)) e).trans hJ
    -- the base part
    have hbase : OrdinaryRoomFits C O (polySourceStep A.toPacketTuple p R') :=
      hSC.prepare_roomFits R R' O hRR' hfit hSO
    -- every input part, through the source step on the input core at the overlay
    have hinput : ∀ e, OrdinaryRoomFits C O
        ((A.evaluationMap e).prepare (polySourceStep A.toPacketTuple p R')) := fun e =>
      (A.evaluationMap e).prepare_roomFit.prepare_roomFits (polySourceStep A.toPacketTuple p R)
        (polySourceStep A.toPacketTuple p R') O (hSC.prepare_refines R R' hRR')
        ((polySource_roomFit A.toPacketTuple p (hE e)).prepare_roomFits R R'
          ((polySourceStep A.toPacketTuple p R).overlay O) hRR' hfit (refines_overlay_self hSO))
        (hMO e)
    exact ordinaryRoomFits_joinPreparedRequests hbase hinput

end Hilbert16.PacketCalculus
