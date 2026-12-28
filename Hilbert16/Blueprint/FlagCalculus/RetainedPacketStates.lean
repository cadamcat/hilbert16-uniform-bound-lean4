import Hilbert16.Blueprint.FlagCalculus.BackstepRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Retaining actual path states under finite metadata changes -/

noncomputable section

namespace Hilbert16.Blueprint

/-- A state changes only the finite request backstep and admissible test
metadata. Its actual functions, lifted evaluations and old joins remain
those of one existing history. The new bounds are actual supplied data.
Source: 03-separation.tex:91–112,1211–1287,1335–1374;
04-calculus.tex:34–42. -/
structure RetainedPacketState
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C}
    (V : PacketPathSupply C D) (history : V.History) where
  backstep : ℝ
  backstep_increases : (V.state history).request.backstep ≤ backstep
  state : PacketPathState C
  request : state.request =
    (V.state history).request.withBackstep backstep backstep_increases
  extension : LaterRequestExtension (V.state history).request state.request
  same_path : SamePacketPath ((V.state history).family.test ()) (state.family.test ())
  anchor : ((V.state history).family.test ()).workingAnchor ≤ (state.family.test ()).workingAnchor
  lifts : (state.evaluation ()).lift = ((V.state history).evaluation ()).lift
  epsilon : (state.family.test ()).geometry.epsilon =
    ((V.state history).family.test ()).geometry.epsilon
  /-- Later starts keep the original join-identity range available. -/
  start : ((V.state history).family.test ()).geometry.commonStart ≤
    (state.family.test ()).geometry.commonStart := by exact le_rfl
  good : ∀ sign j, ((state.family.test ()).geometry.room sign j).good =
    (((V.state history).family.test ()).geometry.room sign j).good
  /-- The old collars beyond the new start are collars of the retained state.
  Source: 03-separation.tex:106–112,147–148. -/
  collars : ∀ sign j z,
    z ∈ (((V.state history).family.test ()).geometry.room sign j).collar →
      ((state.family.test ()).geometry.room sign j).start < z.re →
        z ∈ ((state.family.test ()).geometry.room sign j).collar

end Hilbert16.Blueprint
