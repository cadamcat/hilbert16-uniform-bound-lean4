import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MatchingPrefixCuts
import Hilbert16.FramePolynomial.HeldContextItems
import Hilbert16.FramePolynomial.MatchingContextCuts
import Hilbert16.OwningSymbols.FiniteRequestUnion
set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint
open Hilbert16.CleanRoom.Series (closeNewChildren refines_closeNewChildren closeNewChildren_held)

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Form unionReq O (unionReq R' B), where O is the actual context request,
and set its angularBufferPowers to those of R'. Refines composes through
the unions; hext, hjoin and heps give the join clauses of a later extension.
Split new normalizations among O, R' and B and use hSO, hext and hnorm.
Apply the actual context next at this union, then read its requested,
extension_joins and collar_window fields. No ordinary room cut is made. -/
private theorem framePolyContext_laterRequest_data (O S : PacketRequest m n k b)
    (hSO : S.Refines O) (R' : PacketRequest m n k b)
    (hext : LaterRequestExtension (S.frameOverlay O) R')
    (B : PacketRequest m n k b) (hjoin : B.retainedJoins = R'.retainedJoins)
    (heps : ∀ j ∈ R'.retainedJoins, B.maximumJoinEpsilon j = R'.maximumJoinEpsilon j)
    (hnorm : ∀ r ∈ B.normalizations, r ∉ R'.normalizations →
      ∀ j ∈ R'.retainedJoins, ∀ l, l ≤ j → r.exponent l = 0)
    (kept : O.KeepsJoinedTransitions B) :
    let J : PacketRequest m n k b :=
      { OwningSymbols.unionReq O (OwningSymbols.unionReq R' B) with
        angularBufferPowers := R'.angularBufferPowers }
    LaterRequestExtension O J ∧
      B.Refines J ∧ J.retainedJoins = R'.retainedJoins ∧
      R'.collarWindowConstant ≤ J.collarWindowConstant ∧
      J.derivatives = O.derivatives ∪ (R'.derivatives ∪ B.derivatives) := by
  intro J
  classical
  -- Actual context request, then the union of the later output with its preparation.
  let URB := OwningSymbols.unionReq R' B
  let U := OwningSymbols.unionReq O URB
  have entries := frameUnion_keepsJoinedTransitions hSO hext kept
  rcases hext with ⟨hRef, hEps, hAng, _, _, hNorm, _⟩
  rcases hRef with ⟨_, hRet, _, _, _, hEpsAll, _, _, _, _, _, _, _, _⟩
  rcases hSO with ⟨_, _, _, _, _, _, _, hSOnorm, _, _, _, _, _, _⟩
  have hOverlayJoins : (S.frameOverlay O).retainedJoins = O.retainedJoins := rfl
  have hOverlayEps : (S.frameOverlay O).maximumJoinEpsilon = O.maximumJoinEpsilon := rfl
  have hOverlayAng : (S.frameOverlay O).angularBufferPowers = O.angularBufferPowers := rfl
  have hOverlayNorm : (S.frameOverlay O).normalizations = S.normalizations := rfl
  have hOjoins : O.retainedJoins ⊆ R'.retainedJoins := by
    rw [← hOverlayJoins]
    exact hRet
  have hJjoins0 : J.retainedJoins =
      O.retainedJoins ∪ (R'.retainedJoins ∪ B.retainedJoins) := rfl
  have hJjoins : J.retainedJoins = R'.retainedJoins := by
    rw [hJjoins0, hjoin, Finset.union_self, Finset.union_eq_right]
    exact hOjoins
  have hJeps (j : Fin m) : J.maximumJoinEpsilon j =
      min (O.maximumJoinEpsilon j)
        (min (R'.maximumJoinEpsilon j) (B.maximumJoinEpsilon j)) := rfl
  have hJsafe : J.safeIntervalLength =
      min O.safeIntervalLength (min R'.safeIntervalLength B.safeIntervalLength) := rfl
  have hJcollar : J.collarWindowConstant =
      max O.collarWindowConstant
        (max R'.collarWindowConstant B.collarWindowConstant) := rfl
  have hJang : J.angularBufferPowers = R'.angularBufferPowers := rfl
  have hJnorm : J.normalizations =
      O.normalizations ∪ (R'.normalizations ∪ B.normalizations) := rfl
  have hUJ : U.Refines J := by
    exact PacketRequest.refines_refl U
  have hOJ : O.Refines J := (OwningSymbols.unionReq_refines_left O URB).trans hUJ
  have hBJ : B.Refines J :=
    ((OwningSymbols.unionReq_refines_right R' B).trans
      (OwningSymbols.unionReq_refines_right O URB)).trans hUJ
  have hOeps : ∀ j ∈ O.retainedJoins,
      O.maximumJoinEpsilon j = R'.maximumJoinEpsilon j := by
    intro j hj
    apply le_antisymm
    · have hj' : j ∈ (S.frameOverlay O).retainedJoins := by
        rwa [hOverlayJoins]
      have hle := hEps j hj'
      rwa [hOverlayEps] at hle
    · have hle := hEpsAll j
      rwa [hOverlayEps] at hle
  have hLater : LaterRequestExtension O J := by
    refine ⟨hOJ, ?_, ?_, ?_, ?_, ?_, entries⟩
    · intro j hj
      rw [hJeps]
      refine le_min le_rfl (le_min ?_ ?_)
      · exact le_of_eq (hOeps j hj)
      · rw [heps j (hOjoins hj)]
        exact le_of_eq (hOeps j hj)
    · intro p hp
      rw [hJang]
      exact hAng p (hOverlayAng.symm ▸ hp)
    · rw [hJsafe]
      exact min_le_left _ _
    · rw [hJcollar]
      exact le_max_left _ _
    · intro r hr hnot j hj l hl
      rw [hJnorm] at hr
      rw [Finset.mem_union, Finset.mem_union] at hr
      have vanish (hrR : r ∈ R'.normalizations) : r.exponent l = 0 := by
        have hnotS : r ∉ (S.frameOverlay O).normalizations := by
          rw [hOverlayNorm]
          intro hs
          exact hnot (hSOnorm hs)
        have hjO : j ∈ (S.frameOverlay O).retainedJoins := by
          rwa [hOverlayJoins]
        exact hNorm r hrR hnotS j hjO l hl
      rcases hr with hrO | hrR | hrB
      · exact absurd hrO hnot
      · exact vanish hrR
      · by_cases hrR : r ∈ R'.normalizations
        · exact vanish hrR
        · exact hnorm r hrB hrR j (hOjoins hj) l hl
  refine ⟨hLater, hBJ, hJjoins, ?_, rfl⟩
  rw [hJcollar]
  exact le_trans (le_max_left _ _) (le_max_right _ _)

/-- Choose a common later context request on the retained joins before
selecting the next state. It pays both the requested polynomial output and
its prepared context. Source: 03-separation.tex:91–112,1211–1287;
04-calculus.tex:34–77,101–158.
The preparation at an earlier join draws only on entries
already in the context. Source: `03-separation.tex:132–147,1107–1115`,
`04-calculus.tex:291–313`. -/
theorem framePolyContext_laterRequest_exists (O S : PacketRequest m n k b)
    (hSO : S.Refines O) (R' : PacketRequest m n k b)
    (hext : LaterRequestExtension (S.frameOverlay O) R')
    (B : PacketRequest m n k b) (hjoin : B.retainedJoins = R'.retainedJoins)
    (heps : ∀ j ∈ R'.retainedJoins, B.maximumJoinEpsilon j = R'.maximumJoinEpsilon j)
    (hnorm : ∀ r ∈ B.normalizations, r ∉ R'.normalizations →
      ∀ j ∈ R'.retainedJoins, ∀ l, l ≤ j → r.exponent l = 0)
    (kept : O.KeepsJoinedTransitions B) :
    ∃ J : PacketRequest m n k b, LaterRequestExtension O J ∧
      B.Refines J ∧ J.retainedJoins = R'.retainedJoins ∧
      R'.collarWindowConstant ≤ J.collarWindowConstant ∧
      J.derivatives = O.derivatives ∪ (R'.derivatives ∪ B.derivatives) :=
  ⟨_, framePolyContext_laterRequest_data O S hSO R' hext B hjoin heps hnorm kept⟩

/-- A context successor for the union of the later output and its preparation.
Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:34–77,101–158.
The preparation at an earlier join draws only on entries
already in the context. Source: `03-separation.tex:132–147,1107–1115`,
`04-calculus.tex:291–313`. -/
theorem framePolyContext_next_exists {C : PacketCore Tag F n b}
    (D : PacketData C) (h : D.availability.History) (S : PacketRequest m n k b)
    (hSO : S.Refines (D.availability.state h).request)
    (R' : PacketRequest m n k b)
    (hext : LaterRequestExtension (S.frameOverlay (D.availability.state h).request) R')
    (B : PacketRequest m n k b) (hRB : R'.Refines B)
    (hjoin : B.retainedJoins = R'.retainedJoins)
    (heps : ∀ j ∈ R'.retainedJoins, B.maximumJoinEpsilon j = R'.maximumJoinEpsilon j)
    (hnorm : ∀ r ∈ B.normalizations, r ∉ R'.normalizations →
      ∀ j ∈ R'.retainedJoins, ∀ l, l ≤ j → r.exponent l = 0)
    (kept : (D.availability.state h).request.KeepsJoinedTransitions B)
    (held : HeldDemandsKept (S.frameOverlay (D.availability.state h).request) R')
    (prepared : HeldDemandsKept (D.availability.state h).request B) :
    ∃ (J : PacketRequest m n k b)
      (hJ : LaterRequestExtension (D.availability.state h).request J)
      (hWords : HeldDemandsKept (D.availability.state h).request J),
      B.Refines (D.availability.state (D.availability.next h J hJ hWords)).request ∧
      (D.availability.state (D.availability.next h J hJ hWords)).request.retainedJoins = R'.retainedJoins ∧
      R'.collarWindowConstant ≤
        (D.availability.state (D.availability.next h J hJ hWords)).request.collarWindowConstant := by
  let O := (D.availability.state h).request
  let J : PacketRequest m n k b :=
    { OwningSymbols.unionReq O (OwningSymbols.unionReq R' B) with
      angularBufferPowers := R'.angularBufferPowers }
  obtain ⟨later, paid, retained, collar, derivatives⟩ :=
    framePolyContext_laterRequest_data O S hSO R' hext B hjoin heps hnorm kept
  have hWords : WordsKept (D.availability.state h).request J := by
    intro nonempty
    rw [derivatives]
    exact Finset.union_subset Finset.Subset.rfl
      (Finset.union_subset (hRB.2.2.1.trans (prepared.words nonempty)) (prepared.words nonempty))
  have unionKept := heldDemandsKept_contextUnion hSO held prepared
  have hDemands : HeldDemandsKept O J :=
    ⟨hWords, ⟨unionKept.items.labels, unionKept.items.uses, unionKept.items.normalizations,
      unionKept.items.transitions, unionKept.items.earlierTransitions⟩, unionKept.entries⟩
  refine ⟨J, later, hDemands, paid.trans (D.availability.requested h J later hDemands), ?_,
    collar.trans (D.availability.collar_window h J later hDemands)⟩
  exact (D.availability.extension_joins h J later hDemands).trans retained

/-- Select the next actual context on a retained prefix after adding
the matching cuts of the later output. Source: 03-separation.tex:132–147,
191–205; 04-calculus.tex:141–158,291–313. -/
theorem framePolyContext_matchingNext_exists {C : PacketCore Tag F n b}
    (D : PacketData C) (h : D.availability.History) (S : PacketRequest m n k b)
    (hSO : S.Refines (D.availability.state h).request)
    (R' : PacketRequest m n k b)
    (hext : LaterRequestExtension (S.frameOverlay (D.availability.state h).request) R')
    (held : HeldDemandsKept (S.frameOverlay (D.availability.state h).request) R') :
    let O := (D.availability.state h).request
    let B := closeNewChildren C O R'
    ∃ (J : PacketRequest m n k b) (later : LaterRequestExtension O J) (paid : HeldDemandsKept O J),
      B.Refines (D.availability.state (D.availability.next h J later paid)).request ∧
      (D.availability.state (D.availability.next h J later paid)).request.retainedJoins = R'.retainedJoins ∧
      R'.collarWindowConstant ≤
        (D.availability.state (D.availability.next h J later paid)).request.collarWindowConstant := by
  intro O B
  have kept : O.KeepsJoinedTransitions R' := by
    intro t ht hj
    exact hSO.2.2.2.2.2.2.1 t (hext.2.2.2.2.2.2 t ht hj)
  have prepared : HeldDemandsKept O B :=
    closeNewChildren_held (heldDemandsKept_of_frameOverlay hSO held)
  exact framePolyContext_next_exists D h S hSO R' hext B (refines_closeNewChildren C O R')
    rfl (fun _ _ => rfl) (fun _ mem fresh => (fresh mem).elim) kept held prepared

#print axioms framePolyContext_laterRequest_exists
#print axioms framePolyContext_next_exists
#print axioms framePolyContext_matchingNext_exists

end Hilbert16.FramePolynomial
