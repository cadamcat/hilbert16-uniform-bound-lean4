import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Thresholds
/-!
# Moving an eventual assertion to one finite clock threshold

The smallest reference logarithm is the exponential of the real coordinate.
One numerical comparison therefore places the whole actual state beyond
any fixed start, using its original comparison expression.
Source: 03-separation.tex:91–112,1065–1116.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
open Set Filter Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

theorem exists_state_clock_gate (S : PacketPathState C) {Q : ℝ → Prop}
    (hQ : ∀ᶠ u in atTop, Q u) :
    ∃ H : RateThreshold m, familyGate S.family H ∧
      ∀ u, ((S.family.test ()).path.start < u) → H.Ready (S.family.test ()).path u → Q u := by
  obtain ⟨U, hU⟩ := eventually_atTop.mp hQ
  let last := (S.family.test ()).path.smallestNode
  let H : RateThreshold m := ⟨[(.logarithm last, Real.exp U)]⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    have heq : e = (.logarithm last, Real.exp U) := by simpa [H] using he
    obtain ⟨t, ht, hexpr⟩ := S.family.logarithm_comparisons last
    exact ⟨t, ht, by rw [heq, hexpr]⟩
  · intro u hs hr
    have h := hr (.logarithm last, Real.exp U) (by simp [H])
    change Real.exp U ≤ (S.family.test ()).path.referenceLog last u at h
    rw [(S.family.test ()).path.smallest_log u hs] at h
    exact hU u (Real.exp_le_exp.mp h)

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
