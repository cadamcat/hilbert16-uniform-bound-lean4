import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PreparedJoinData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Later retained-word joins for loose preparations -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {m n k : ℕ} {b : Space n}

/-- Joining the previous input with the new preparation retains
each selected transition. The numerical controls transport the
angular and ordinary restrictions, while the actual input lists
supply the transition inclusion.
Source: `03-separation.tex:106–112,132–147,1107–1115`,
`04-calculus.tex:34–77,291–313`. -/
theorem LaterRequestExtension.of_controlsLoose {W Q R' S' : PacketRequest m n k b}
    (hWQ : W.NumericalControlsSame Q) (hS'R' : RequestControlsLoose S' R')
    (hr : LaterRequestExtension W R') (kept : Q.KeepsJoinedTransitions S') :
    LaterRequestExtension Q (laterWordRequestJoin Q S') := by
  rcases hr with ⟨hWR, hWR_epsilon, hWR_angular, hWR_safe, hWR_collar, hWR_normalizations, _⟩
  rcases hWR with
    ⟨hlabels, hretained, hderivatives, huses, hside, hepsilon, htransitions,
      hnormalizations, hjet, htaylor, hbackstep, hsmaller, hlarger, _⟩
  have hQ_retained : Q.retainedJoins ⊆ S'.retainedJoins := by
    rw [← hWQ.retainedJoins, hS'R'.retainedJoins]
    exact hretained
  have hjoin_small :
      (laterWordRequestJoin Q S').ordinary.smaller ⊆
        (laterWordRequestJoin Q S').ordinary.larger :=
    subset_closure.trans (laterWordRequestJoin Q S').ordinary.closure_inside
  have hjoin_larger_left :
      (laterWordRequestJoin Q S').ordinary.larger ⊆ Q.ordinary.smaller :=
    laterRequestJoin_ordinary_larger_subset_left Q S'
  have hQ_small : Q.ordinary.smaller ⊆ Q.ordinary.larger :=
    subset_closure.trans Q.ordinary.closure_inside
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨Finset.subset_union_left, hQ_retained, Finset.subset_union_left,
      (fun _ hu => List.mem_append_left _ hu), ?_, ?_,
      (fun _ ht => List.mem_append_left _ ht), ?_, ?_, ?_, ?_,
      hjoin_small.trans hjoin_larger_left, hjoin_larger_left.trans hQ_small,
      fun _ hU => List.mem_append_left _ hU⟩
    · change Q.minimumSideWeight ≤ S'.minimumSideWeight
      rw [← hWQ.minimumSideWeight, hS'R'.minimumSideWeight]
      exact hside
    · intro j
      change S'.maximumJoinEpsilon j ≤ Q.maximumJoinEpsilon j
      rw [hS'R'.maximumJoinEpsilon, ← hWQ.maximumJoinEpsilon]
      exact hepsilon j
    · change Q.normalizations ⊆ S'.normalizations
      rw [← hWQ.normalizations, hS'R'.normalizations]
      exact hnormalizations
    · change Q.jetOrder ≤ S'.jetOrder
      exact (le_trans (by rw [← hWQ.jetOrder]; exact hjet) hS'R'.jetOrder)
    · change Q.taylorOrder ≤ S'.taylorOrder
      exact (le_trans (by rw [← hWQ.taylorOrder]; exact htaylor) hS'R'.taylorOrder)
    · change Q.backstep ≤ S'.backstep
      rw [← hWQ.backstep, hS'R'.backstep]
      exact hbackstep
  · intro j hj
    change Q.maximumJoinEpsilon j ≤ S'.maximumJoinEpsilon j
    rw [← hWQ.maximumJoinEpsilon, hS'R'.maximumJoinEpsilon]
    apply hWR_epsilon j
    rw [hWQ.retainedJoins]
    exact hj
  · intro p hp
    change p ∈ S'.angularBufferPowers
    rw [← hWQ.angularBufferPowers] at hp
    rw [hS'R'.angularBufferPowers]
    exact hWR_angular p hp
  · change S'.safeIntervalLength ≤ Q.safeIntervalLength
    rw [hS'R'.safeIntervalLength, ← hWQ.safeIntervalLength]
    exact hWR_safe
  · change Q.collarWindowConstant ≤ S'.collarWindowConstant
    rw [← hWQ.collarWindowConstant, hS'R'.collarWindowConstant]
    exact hWR_collar
  · intro r hr hnot j hj l hlj
    have hrR : r ∈ R'.normalizations := by
      exact hS'R'.normalizations ▸ hr
    have hnotW : r ∉ W.normalizations := by
      intro hm
      apply hnot
      rw [← hWQ.normalizations]
      exact hm
    have hjW : j ∈ W.retainedJoins := by
      rw [hWQ.retainedJoins]
      exact hj
    exact hWR_normalizations r hrR hnotW j hjW l hlj
  · intro t ht hj
    exact (List.mem_append.mp ht).elim id (fun mem => kept t mem hj)

end Hilbert16.Blueprint
