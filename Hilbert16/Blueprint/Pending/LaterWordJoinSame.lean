import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedJoinData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Later history joins with retained old words -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- Joining the previous input with the new preparation retains
each selected transition. The numerical controls transport the
angular and ordinary restrictions, while the actual input lists
supply the transition inclusion.
Source: `03-separation.tex:106–112,132–147,1107–1115`,
`04-calculus.tex:34–77,291–313`. -/
theorem LaterRequestExtension.of_controlsSame {m n k : ℕ} {b : Space n}
    {W Q R' S' : PacketRequest m n k b}
    (hWQ : W.NumericalControlsSame Q) (hR'S' : R'.ControlsSame S')
    (hr : LaterRequestExtension W R') (kept : Q.KeepsJoinedTransitions S') :
    LaterRequestExtension Q (laterWordRequestJoin Q S') := by
  have hsmall : (laterWordRequestJoin Q S').ordinary.smaller ⊆
      (laterWordRequestJoin Q S').ordinary.larger :=
    subset_closure.trans (laterWordRequestJoin Q S').ordinary.closure_inside
  have hQsmall : Q.ordinary.smaller ⊆ Q.ordinary.larger :=
    subset_closure.trans Q.ordinary.closure_inside
  rcases hr with ⟨⟨_, hj, _, hu, hw, he, ht, hn, hjet, hTaylor, hback, _, _⟩,
    heps, hbuf, hsafe, hcol, hnorm, _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change Q.labels ⊆ Q.labels ∪ S'.labels
      exact Finset.subset_union_left
    · change Q.retainedJoins ⊆ S'.retainedJoins
      rw [← hWQ.retainedJoins, ← hR'S'.retainedJoins]
      exact hj
    · change Q.derivatives ⊆ Q.derivatives ∪ S'.derivatives
      exact Finset.subset_union_left
    · change ∀ u ∈ Q.domainUses, u ∈ Q.domainUses ++ S'.domainUses
      exact fun _ hu => List.mem_append_left _ hu
    · change Q.minimumSideWeight ≤ S'.minimumSideWeight
      rw [← hWQ.minimumSideWeight, ← hR'S'.minimumSideWeight]
      exact hw
    · intro j
      change S'.maximumJoinEpsilon j ≤ Q.maximumJoinEpsilon j
      rw [← hWQ.maximumJoinEpsilon, ← hR'S'.maximumJoinEpsilon]
      exact he j
    · change ∀ t ∈ Q.transitions, t ∈ Q.transitions ++ S'.transitions
      exact fun _ ht => List.mem_append_left _ ht
    · change Q.normalizations ⊆ S'.normalizations
      rw [← hWQ.normalizations, ← hR'S'.normalizations]
      exact hn
    · change Q.jetOrder ≤ S'.jetOrder
      rw [← hWQ.jetOrder, ← hR'S'.jetOrder]
      exact hjet
    · change Q.taylorOrder ≤ S'.taylorOrder
      rw [← hWQ.taylorOrder, ← hR'S'.taylorOrder]
      exact hTaylor
    · change Q.backstep ≤ S'.backstep
      rw [← hWQ.backstep, ← hR'S'.backstep]
      exact hback
    · change (laterRequestJoin Q S').ordinary.smaller ⊆ Q.ordinary.smaller
      exact hsmall.trans (laterRequestJoin_ordinary_larger_subset_left Q S')
    · change (laterRequestJoin Q S').ordinary.larger ⊆ Q.ordinary.larger ∧
        ∀ U ∈ Q.ordinaryDomainRequirements,
          U ∈ Q.ordinaryDomainRequirements ++ S'.ordinaryDomainRequirements
      exact ⟨(laterRequestJoin_ordinary_larger_subset_left Q S').trans hQsmall,
        fun _ hU => List.mem_append_left _ hU⟩
  · intro j hjQ
    change Q.maximumJoinEpsilon j ≤ S'.maximumJoinEpsilon j
    rw [← hWQ.maximumJoinEpsilon, ← hR'S'.maximumJoinEpsilon]
    rw [← hWQ.retainedJoins] at hjQ
    exact heps j hjQ
  · intro p hpQ
    change p ∈ S'.angularBufferPowers
    rw [← hR'S'.angularBufferPowers]
    rw [← hWQ.angularBufferPowers] at hpQ
    exact hbuf p hpQ
  · change S'.safeIntervalLength ≤ Q.safeIntervalLength
    rw [← hWQ.safeIntervalLength, ← hR'S'.safeIntervalLength]
    exact hsafe
  · change Q.collarWindowConstant ≤ S'.collarWindowConstant
    rw [← hWQ.collarWindowConstant, ← hR'S'.collarWindowConstant]
    exact hcol
  · intro r hr hnot j hjQ l hl
    change r ∈ S'.normalizations at hr
    change r ∉ Q.normalizations at hnot
    change j ∈ Q.retainedJoins at hjQ
    rw [← hR'S'.normalizations] at hr
    rw [← hWQ.normalizations] at hnot
    rw [← hWQ.retainedJoins] at hjQ
    exact hnorm r hr hnot j hjQ l hl
  · intro t ht hj
    exact (List.mem_append.mp ht).elim id (fun mem => kept t mem hj)

end Hilbert16.Blueprint
