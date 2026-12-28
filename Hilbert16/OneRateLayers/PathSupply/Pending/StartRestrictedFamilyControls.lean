import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Hilbert16.Blueprint

/- Keep the old common start constant and the bounds for the powers, side
weight and epsilon. The prescribed-start inequality pays the new start
bound directly. For the path bound, use the old bound and monotonicity of
max under the increase of the working anchor. Rewrite the retained
geometry fields using each test restriction.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
/-- A family restricted at or behind the backstep cut of its new working anchors retains
uniform angular controls.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
theorem uniformFamilyControls_startRestriction
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {s a : ℕ → ℝ}
    (A : ControlledPacketTests F b R ℕ) (G : UniformFamilyControls A)
    (Q : ControlledPacketStartRestriction A s a)
    (ha : ∀ i, (A.test i).workingAnchor ≤ a i)
    (hs : ∀ i, s i ≤ a i - R.backstep) :
    Nonempty (UniformFamilyControls Q.family) := by
  refine ⟨{
    start := G.start
    start_bound := fun q => by
      rw [(Q.tests q).start, (Q.tests q).anchor]
      exact le_max_of_le_left (le_max_of_le_right (hs q))
    path_bound := fun q => by
      rw [(Q.tests q).path, (Q.tests q).anchor]
      exact (G.path_bound q).trans
        (max_le_max (sub_le_sub_right (ha q) R.backstep) le_rfl)
    polylogPower := G.polylogPower
    polylog_bound := fun q => by
      rw [(Q.tests q).polylogPower]
      exact G.polylog_bound q
    bufferPower := G.bufferPower
    buffer_bound := fun q => by
      rw [(Q.tests q).bufferPower]
      exact G.buffer_bound q
    sideWeight := G.sideWeight
    side_weight_bound := fun q => by
      rw [(Q.tests q).sideWeight]
      exact G.side_weight_bound q
    epsilon := G.epsilon
    epsilon_positive := G.epsilon_positive
    epsilon_fixed := fun q j => by
      rw [(Q.tests q).epsilon]
      exact G.epsilon_fixed q j
  }⟩

end Hilbert16.OneRateLayers.PathSupply
