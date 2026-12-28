import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.HeldContextItems
import Hilbert16.FramePolynomial.LaterSourceRequest
import Hilbert16.FramePolynomial.RetainedTransitions
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.PacketCalculus.ArithmeticCore
/-!
# Controls of later context requests

Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:34–77,101–109.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint

variable {m n k : ℕ} {b : Space n}

/-- A union refinement remains a refinement after the ordinary room is replaced,
when every compared field other than the two room inclusions agrees with the
union and the new room sits inside the coarser request's room. -/
private theorem refines_replaceOrdinary
    (J U A : PacketRequest m n k b) (hAU : A.Refines U)
    (hlabels : J.labels = U.labels) (hjoins : J.retainedJoins = U.retainedJoins)
    (hderiv : J.derivatives = U.derivatives) (huses : J.domainUses = U.domainUses)
    (hweight : J.minimumSideWeight = U.minimumSideWeight)
    (heps : J.maximumJoinEpsilon = U.maximumJoinEpsilon)
    (htrans : J.transitions = U.transitions)
    (hnorms : J.normalizations = U.normalizations)
    (hjet : J.jetOrder = U.jetOrder) (htaylor : J.taylorOrder = U.taylorOrder)
    (hback : J.backstep = U.backstep)
    (hreq : J.ordinaryDomainRequirements = U.ordinaryDomainRequirements)
    (hsmall : J.ordinary.smaller ⊆ A.ordinary.smaller)
    (hlarge : J.ordinary.larger ⊆ A.ordinary.larger) : A.Refines J := by
  rcases hAU with ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet', hTaylor', hb, _, _, hr⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsmall, hlarge, ?_⟩
  · rwa [hlabels]
  · rwa [hjoins]
  · rwa [hderiv]
  · intro u huA
    rw [huses]
    exact hu u huA
  · rwa [hweight]
  · intro j
    rw [heps]
    exact he j
  · intro t htA
    rw [htrans]
    exact ht t htA
  · rwa [hnorms]
  · rwa [hjet]
  · rwa [htaylor]
  · rwa [hback]
  · intro V hV
    rw [hreq]
    exact hr V hV

/- Use the two union refinements for all finite and numerical fields; replace
only the room fields by the later output's. Its old-context room inclusions
come from hext. The join, epsilon and normalization proof is the union proof
of framePolyContext_next_exists before its context-next call. For the final
iff, all refinement fields except the two room inclusions are already paid. -/
/-- The prescribed-room union is a later context extension. Refinement from
its preparation is equivalent to containment of both prescribed boxes; those
containments are not implied by the finite-control construction.
Source: 03-separation.tex:91–112; 04-calculus.tex:34–77,101–109.
The preparation at an earlier join draws only on entries
already in the context. Source: `03-separation.tex:132–147,1107–1115`,
`04-calculus.tex:291–313`. -/
theorem frameLaterSourceRequest_controls {S O R' : PacketRequest m n k b}
    (hSO : S.Refines O) (hext : LaterRequestExtension (S.frameOverlay O) R')
    (B : PacketRequest m n k b)
    (hjoin : B.retainedJoins = R'.retainedJoins)
    (heps : ∀ j ∈ R'.retainedJoins, B.maximumJoinEpsilon j = R'.maximumJoinEpsilon j)
    (hnorm : ∀ r ∈ B.normalizations, r ∉ R'.normalizations →
      ∀ j ∈ R'.retainedJoins, ∀ l, l ≤ j → r.exponent l = 0)
    (kept : O.KeepsJoinedTransitions B) :
    let J := frameLaterSourceRequest O R' B
    LaterRequestExtension O J ∧ R'.Refines J ∧
      J.retainedJoins = R'.retainedJoins ∧ J.ordinary = R'.ordinary ∧
      (B.Refines J ↔ R'.ordinary.smaller ⊆ B.ordinary.smaller ∧
        R'.ordinary.larger ⊆ B.ordinary.larger) := by
  classical
  let URB := OwningSymbols.unionReq R' B
  let U := OwningSymbols.unionReq O URB
  let J := frameLaterSourceRequest O R' B
  have entries := frameUnion_keepsJoinedTransitions hSO hext kept
  rcases hext with ⟨hRef, hEps, hAng, _, _, hNorm, _⟩
  rcases hRef with ⟨_, hRet, _, _, _, hEpsAll, _, _, _, _, _, hRoomS, hRoomL, _⟩
  rcases hSO with ⟨_, _, _, _, _, _, _, hSOnorm, _, _, _, _, _, _⟩
  have hOverlayJoins : (S.frameOverlay O).retainedJoins = O.retainedJoins := rfl
  have hOverlayEps : (S.frameOverlay O).maximumJoinEpsilon = O.maximumJoinEpsilon := rfl
  have hOverlayAng : (S.frameOverlay O).angularBufferPowers = O.angularBufferPowers := rfl
  have hOverlayNorm : (S.frameOverlay O).normalizations = S.normalizations := rfl
  have hOverlayRoom : (S.frameOverlay O).ordinary = O.ordinary := rfl
  have hOjoins : O.retainedJoins ⊆ R'.retainedJoins := by
    rw [← hOverlayJoins]
    exact hRet
  rw [hOverlayRoom] at hRoomS hRoomL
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
  have hOJ : O.Refines J :=
    refines_replaceOrdinary J U O (OwningSymbols.unionReq_refines_left O URB)
      (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      (by rfl) (by rfl) hRoomS hRoomL
  have hRU : R'.Refines U :=
    (OwningSymbols.unionReq_refines_left R' B).trans
      (OwningSymbols.unionReq_refines_right O URB)
  have hRJ : R'.Refines J :=
    refines_replaceOrdinary J U R' hRU
      (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      (by rfl) (by rfl) subset_rfl subset_rfl
  have hBU : B.Refines U :=
    (OwningSymbols.unionReq_refines_right R' B).trans
      (OwningSymbols.unionReq_refines_right O URB)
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
  have hIff : B.Refines J ↔
      R'.ordinary.smaller ⊆ B.ordinary.smaller ∧
        R'.ordinary.larger ⊆ B.ordinary.larger := by
    constructor
    · intro hBJ
      rcases hBJ with ⟨_, _, _, _, _, _, _, _, _, _, _, hs, hl, _⟩
      exact ⟨hs, hl⟩
    · rintro ⟨hs, hl⟩
      exact refines_replaceOrdinary J U B hBU
        (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
        (by rfl) (by rfl) hs hl
  exact ⟨hLater, hRJ, hJjoins, rfl, hIff⟩

end Hilbert16.FramePolynomial
