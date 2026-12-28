import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.UniformFamilies
/-!
# The ready filter dominates large times past the path starts

Every family threshold contains the clock comparison `.logarithm (m − 1)`, and on every path the
smallest node's reference logarithm is `exp u` past the path start. So a statement that holds
for all large times holds along the ready filter at every point past the member's path start.
Source: 02-flags.tex:286–291; 03-separation.tex:91–112,1335–1374.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- A statement for all large times holds along the ready filter past each member's path start.
Source: 02-flags.tex:286–291; 03-separation.tex:91–112,1335–1374. -/
theorem readyFilter_of_atTop {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) {Q : ℝ → Prop} (hQ : ∀ᶠ u in atTop, Q u) :
    ∀ᶠ x in readyFilter A, (A.test x.1).path.start < x.2 → Q x.2 := by
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    have hm : 0 < m := by
      have h := (A.test i₀).path.smallest_last
      omega
    let last : Fin m := ⟨m - 1, by omega⟩
    have hlast : ∀ P : FreePath F, P.smallestNode = last := by
      intro P
      apply Fin.ext
      show P.smallestNode.val = m - 1
      have h := P.smallest_last
      omega
    obtain ⟨e, he_mem, he_eq⟩ := A.logarithm_comparisons last
    obtain ⟨T, hT⟩ := eventually_atTop.1 hQ
    have hgate : familyGate A (⟨[(.logarithm last, Real.exp T)]⟩ : RateThreshold m) := by
      intro e' he'
      rw [List.mem_singleton] at he'
      exact ⟨e, he_mem, by rw [he', he_eq]⟩
    refine readyFilter_mem_of A (⟨[(.logarithm last, Real.exp T)]⟩ : RateThreshold m) hgate
      (clockFree_singleton trivial) ?_
    intro i u _ _ hx
    simp only [Set.mem_setOf_eq]
    intro hstart
    simp only [RateThreshold.Ready, List.mem_singleton, forall_eq] at hx
    have hc : Real.exp T ≤ (A.test i).path.referenceLog last u := hx
    have hlog : (A.test i).path.referenceLog last u = Real.exp u := by
      rw [← hlast (A.test i).path]
      exact (A.test i).path.smallest_log u hstart
    rw [hlog] at hc
    exact hT u (Real.exp_le_exp.mp hc)
  · refine Eventually.of_forall (fun x => ?_)
    exact absurd ⟨x.1⟩ hι

end Hilbert16.Separation
