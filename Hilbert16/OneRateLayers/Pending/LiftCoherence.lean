import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Coherence of packets whose primitive lifts are their determinations
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- If the primitive lift of a packet core determines its determination, the core has coherence order zero for every family of finite plans: equal primitive lifts select representatives with the same tag, which agree on overlaps. -/
theorem packetCoherence_of_injective_lift {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (C : PacketCore Tag F n b) (hinj : Function.Injective C.primitiveLift)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R) : PacketCoherence C 0 plan := by
  refine ⟨fun R R' ι ι' A A' E E' _ _ => ?_,
    fun R R' ι ι' A A' E E' _ _ => ?_⟩
  refine ⟨⟨[]⟩, ⟨[]⟩, (fun _ h => by cases h), (fun _ h => by cases h),
    fun i i' z a _ _ _ _ hjet hlift _ _ _ _ r r' => ?_⟩
  have htag : (a.evaluation (E i)).lift = (a.evaluation (E' i')).lift := hinj hlift
  have hinput : (A.test i).input z = (A'.test i').input z := by
    simp only [PacketTest.input, hjet.1, hjet.2.1]
  revert r'
  rw [← htag, ← hinput]
  intro r'
  exact Filter.eventuallyEq_of_mem
    (((a.function.domain_open r.representative).inter
      (a.function.domain_open r'.representative)).mem_nhds
      ⟨r.contains, r'.contains⟩)
    (a.function.overlap r.representative r'.representative
      (r.same_lift.trans r'.same_lift.symm))
  -- The flag atoms: the same argument.
  refine ⟨⟨[]⟩, ⟨[]⟩, (fun _ h => by cases h), (fun _ h => by cases h),
    fun i i' z a _ _ _ _ hjet hlift _ _ _ _ r r' => ?_⟩
  have htag : (a.evaluation (E i)).lift = (a.evaluation (E' i')).lift := hinj hlift
  have hinput : (A.test i).input z = (A'.test i').input z := by
    simp only [PacketTest.input, hjet.1, hjet.2.1]
  revert r'
  rw [← htag, ← hinput]
  intro r'
  exact Filter.eventuallyEq_of_mem
    (((a.function.domain_open r.representative).inter
      (a.function.domain_open r'.representative)).mem_nhds
      ⟨r.contains, r'.contains⟩)
    (a.function.overlap r.representative r'.representative
      (r.same_lift.trans r'.same_lift.symm))

end Hilbert16.OneRateLayers
