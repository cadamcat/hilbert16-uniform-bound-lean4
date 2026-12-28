import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Center.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.PlanningRooms
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.Rooms
import Hilbert16.OrdinaryPacketPackages.Passive.Words
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveWordFacts
import Hilbert16.OrdinaryPacketPackages.RequestRooms
/-! # Refinements of pushed, working and join requests of a passive extension -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open Hilbert16.Blueprint

private theorem passivePushWords_mono {n q k : ℕ}
    {S S' : Finset (List (ComplexDerivativeSlot ((n + q) + k)))} (h : S ⊆ S') :
    passivePushWords (n := n) (q := q) (k := k) S ⊆
      passivePushWords (n := n) (q := q) (k := k) S' :=
  (passiveWordFacts n q k).2.2.2.2.2.2.2.1 S S' h

/-- The fixed planning sets are the original smaller slice and its half
homothety about the germ. Both are preimages, so they shrink when the original
smaller set shrinks, with no comparison of slack. -/
private theorem passivePushRoom_mono {n q : ℕ} {b : Space n} (r : Space q)
    {O O' : OrdinaryRoom (n + q) (Fin.append b r)} (hs : O'.smaller ⊆ O.smaller) :
    (passivePushRoom r O').smaller ⊆ (passivePushRoom r O).smaller ∧
      (passivePushRoom r O').larger ⊆ (passivePushRoom r O).larger := by
  have hL : passivePlanningLarger r O' ⊆ passivePlanningLarger r O := by
    simpa [passivePlanningLarger, passivePushSmaller] using
      (preimage_mono (f := passiveInsertC r) hs)
  have hS : passivePlanningSmaller r O' ⊆ passivePlanningSmaller r O := by
    simpa [passivePlanningSmaller] using preimage_mono hL
  refine ⟨?_, ?_⟩
  · intro t ht
    change t ∈ passivePlanningSmaller r O' at ht
    exact hS ht
  · intro t ht
    change t ∈ passivePlanningLarger r O' at ht
    exact hL ht

private theorem requestRefines_trans {m n k : ℕ} {b : Space n}
    {A B C : PacketRequest m n k b} (hAB : A.Refines B) (hBC : B.Refines C) :
    A.Refines C := by
  rcases hAB with ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hTaylor, hb, hs, hg, hreq⟩
  rcases hBC with ⟨hl', hj', hd', hu', hw', he', ht', hn', hjet', hTaylor', hb', hs', hg', hreq'⟩
  exact ⟨hl.trans hl', hj.trans hj', hd.trans hd', fun u h => hu' u (hu u h), hw.trans hw',
    fun j => (he' j).trans (he j), fun t h => ht' t (ht t h), hn.trans hn',
    hjet.trans hjet', hTaylor.trans hTaylor', hb.trans hb', hs'.trans hs, hg'.trans hg,
    fun U h => hreq' U (hreq U h)⟩

private theorem passivePushRequest_refines {m n q k : ℕ} {b : Space n} {r : Space q}
    {A B : PacketRequest m (n + q) k (Fin.append b r)} (h : A.Refines B) :
    (passivePushRequest r A).Refines (passivePushRequest r B) := by
  rcases h with ⟨hLabels, hJoins, hDerivatives, hUses, hWeight, hEpsilon, hTransitions,
    hNormalizations, hJet, hTaylor, hBackstep, hSmaller, _, hRequirements⟩
  obtain ⟨hRoomSmaller, hRoomLarger⟩ := passivePushRoom_mono r hSmaller
  refine ⟨hLabels, hJoins, ?_, hUses, hWeight, hEpsilon, hTransitions, hNormalizations,
    hJet, hTaylor, hBackstep, ?_, ?_, ?_⟩
  · simpa [passivePushRequest, requestWithWordsRoom] using passivePushWords_mono hDerivatives
  · simpa [passivePushRequest, requestWithWordsRoom] using hRoomSmaller
  · simpa [passivePushRequest, requestWithWordsRoom] using hRoomLarger
  · intro U hU
    obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hU
    exact List.mem_map_of_mem (hRequirements V hV)

private theorem passivePushRequest_growth {m n q k : ℕ} {b : Space n} {r : Space q}
    {L R : PacketRequest m (n + q) k (Fin.append b r)} (h : L.GrowthExtension R) :
    (passivePushRequest r L).GrowthExtension (passivePushRequest r R) := by
  refine ⟨passivePushRequest_refines h.refines, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [passivePushRequest, requestWithWordsRoom] using h.retainedJoins
  · simpa [passivePushRequest, requestWithWordsRoom] using passivePushWords_mono h.derivatives
  · simpa [passivePushRequest, requestWithWordsRoom] using h.maximumJoinEpsilon
  · simpa [passivePushRequest, requestWithWordsRoom] using h.normalizations
  · simpa [passivePushRequest, requestWithWordsRoom] using h.jetOrder
  · simpa [passivePushRequest, requestWithWordsRoom] using h.taylorOrder
  · simpa [passivePushRequest, requestWithWordsRoom] using h.backstep
  · simpa [passivePushRequest, requestWithWordsRoom] using h.angularBufferPowers
  · simpa [passivePushRequest, requestWithWordsRoom] using h.safeIntervalLength
  · simpa [passivePushRequest, requestWithWordsRoom] using h.collarWindowConstant

/-- Refinement, growth-extension and later-extension relations between new
requests, their pushes, working requests and join requests.
Source: 03-separation.tex:91–105,1211–1287 (later requests on the same path);
04-calculus.tex:34–77,288–304,1089–1144. -/
theorem passiveRequestFacts {m n q k : ℕ} {b : Space n} (r : Space q) :
    PassiveRequestFacts (m := m) (k := k) (b := b) r := by
  refine ⟨?_, fun _ _ h => passivePushRequest_refines h, fun _ _ h =>
    passivePushRequest_growth h, ?_⟩
  · intro R W hPW
    rcases hPW with ⟨hLabels, hJoins, _, hUses, hWeight, hEpsilon, hTransitions,
      hNormalizations, hJet, hTaylor, hBackstep, _, _⟩
    refine ⟨hLabels, hJoins, ?_, hUses, hWeight, hEpsilon, hTransitions, hNormalizations,
      hJet, hTaylor, hBackstep, ?_, ?_, fun _ h => List.mem_append_left _ h⟩
    · intro w hw
      change w ∈ passivePullWords W.derivatives ∪ R.derivatives
      exact Finset.mem_union_right _ hw
    · intro x hx
      change x ∈ passiveWorkingSmaller r R.ordinary W.ordinary at hx
      exact hx.1
    · intro x hx
      change x ∈ passiveWorkingLarger r R.ordinary W.ordinary at hx
      exact hx.1
  · intro R W R' ε hε _hPW hLater
    have hWorkingRefines : (passiveWorkingRequest r R W).Refines R' := hLater.1
    have hWorkingParts := hWorkingRefines
    rcases hWorkingParts with
      ⟨wLabels, wJoins, _, wUses, wWeight, wEpsilon, wTransitions, wNormalizations,
        wJet, wTaylor, wBackstep, _, _⟩
    have hOldRefinesJoin : W.Refines (passiveJoinRequest r W R' ε hε) := by
      refine ⟨wLabels, wJoins, ?_, wUses, wWeight, wEpsilon, wTransitions, wNormalizations,
        wJet, wTaylor, wBackstep, ?_, ?_, fun _ h => List.mem_append_left _ h⟩
      · intro w hw
        change w ∈ W.derivatives ∪ passivePushWords R'.derivatives
        exact Finset.mem_union_left _ hw
      · intro x hx
        change x ∈ ((passivePushRoom r R'.ordinary).smaller ∩ W.ordinary.smaller) ∩
          Metric.ball (fun i => (b i : ℂ)) ε at hx
        exact hx.1.2
      · intro x hx
        change x ∈ ((passivePushRoom r R'.ordinary).larger ∩ W.ordinary.larger) ∩
          Metric.ball (fun i => (b i : ℂ)) (2 * ε) at hx
        exact hx.1.2
    have oldExtension : LaterRequestExtension W (passiveJoinRequest r W R' ε hε) := by
      refine ⟨hOldRefinesJoin, ?_, ?_, ?_, ?_, ?_, hLater.2.2.2.2.2.2⟩
      · intro j hj
        have hjWork : j ∈ (passiveWorkingRequest r R W).retainedJoins := by
          simpa [passiveWorkingRequest, requestWithWordsRoom] using hj
        simpa [passiveWorkingRequest, passiveJoinRequest, requestWithWordsRoom] using
          hLater.2.1 j hjWork
      · simpa [passiveWorkingRequest, passiveJoinRequest, requestWithWordsRoom] using
          hLater.2.2.1
      · simpa [passiveWorkingRequest, passiveJoinRequest, requestWithWordsRoom] using
          hLater.2.2.2.1
      · simpa [passiveWorkingRequest, passiveJoinRequest, requestWithWordsRoom] using
          hLater.2.2.2.2.1
      · intro t ht hnot j hj l hl
        have ht' : t ∈ R'.normalizations := by
          simpa [passiveJoinRequest, requestWithWordsRoom] using ht
        have hnot' : t ∉ (passiveWorkingRequest r R W).normalizations := by
          simpa [passiveWorkingRequest, requestWithWordsRoom] using hnot
        have hj' : j ∈ (passiveWorkingRequest r R W).retainedJoins := by
          simpa [passiveWorkingRequest, requestWithWordsRoom] using hj
        exact hLater.2.2.2.2.2.1 t ht' hnot' j hj' l hl
    have pushedRefinesJoin :
        (passivePushRequest r R').Refines (passiveJoinRequest r W R' ε hε) := by
      refine ⟨by intro x hx; exact hx, by intro x hx; exact hx, ?_,
        by intro u hu; exact hu, le_rfl, by intro j; rfl,
        by intro t ht; exact ht, by intro t ht; exact ht, le_rfl, le_rfl, le_rfl, ?_, ?_, fun _ h => List.mem_append_right _ h⟩
      · intro w hw
        change w ∈ W.derivatives ∪ passivePushWords R'.derivatives
        exact Finset.mem_union_right _ hw
      · intro x hx
        change x ∈ ((passivePushRoom r R'.ordinary).smaller ∩ W.ordinary.smaller) ∩
          Metric.ball (fun i => (b i : ℂ)) ε at hx
        exact hx.1.1
      · intro x hx
        change x ∈ ((passivePushRoom r R'.ordinary).larger ∩ W.ordinary.larger) ∩
          Metric.ball (fun i => (b i : ℂ)) (2 * ε) at hx
        exact hx.1.1
    refine ⟨oldExtension, pushedRefinesJoin, ?_⟩
    intro W' hWLater hJRefines
    rcases hJRefines with
      ⟨jLabels, jJoins, _, jUses, jWeight, jEpsilon, jTransitions, jNormalizations,
        jJet, jTaylor, jBackstep, _, _⟩
    have hNewRefines : R'.Refines (passiveWorkingRequest r R' W') := by
      refine ⟨jLabels, jJoins, ?_, jUses, jWeight, jEpsilon, jTransitions, jNormalizations,
        jJet, jTaylor, jBackstep, ?_, ?_, fun _ h => List.mem_append_left _ h⟩
      · intro w hw
        change w ∈ passivePullWords W'.derivatives ∪ R'.derivatives
        exact Finset.mem_union_right _ hw
      · intro x hx
        change x ∈ passiveWorkingSmaller r R'.ordinary W'.ordinary at hx
        exact hx.1
      · intro x hx
        change x ∈ passiveWorkingLarger r R'.ordinary W'.ordinary at hx
        exact hx.1
    have hWorkRefines := requestRefines_trans hWorkingRefines hNewRefines
    refine ⟨hNewRefines, ?_⟩
    refine ⟨hWorkRefines, ?_, ?_, ?_, ?_, ?_, hWLater.2.2.2.2.2.2⟩
    · intro j hj
      have hj₀ : j ∈ W.retainedJoins := by
        simpa [passiveWorkingRequest, requestWithWordsRoom] using hj
      simpa [passiveWorkingRequest, requestWithWordsRoom] using hWLater.2.1 j hj₀
    · simpa [passiveWorkingRequest, requestWithWordsRoom] using hWLater.2.2.1
    · simpa [passiveWorkingRequest, requestWithWordsRoom] using hWLater.2.2.2.1
    · simpa [passiveWorkingRequest, requestWithWordsRoom] using hWLater.2.2.2.2.1
    · intro t ht hnot j hj l hl
      have ht' : t ∈ W'.normalizations := by
        simpa [passiveWorkingRequest, requestWithWordsRoom] using ht
      have hnot' : t ∉ W.normalizations := by
        simpa [passiveWorkingRequest, requestWithWordsRoom] using hnot
      have hj' : j ∈ W.retainedJoins := by
        simpa [passiveWorkingRequest, requestWithWordsRoom] using hj
      exact hWLater.2.2.2.2.2.1 t ht' hnot' j hj' l hl

end Hilbert16.OrdinaryPacketPackages
