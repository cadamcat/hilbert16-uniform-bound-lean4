import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.CompositeProfile
import Hilbert16.CleanRoom.WidthScale
/-! # The width comparisons at the hits of a member of the composed family

At the hits of a member of the composed family the width of the realization,
read at the anchors of the realization along the clock of the member, is the
width read at the start of the member at the final anchors when the member keeps
the anchors of its start. It is also the width of the smaller family read at the
start of the smaller member along its clock, since that width is the width of
the realization read through the replay, and the replay keeps the anchors of
the realization. Both comparisons hold with the first power.
Source: `05-elimination.tex:48–58,233–241,598–605,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Segment

variable {X J₁ K Z : Endpoint source}

/-- The width at the hits is the width at the start when the member keeps the
anchors of its start. -/
theorem extend_width_before (G : Segment X J₁ K) (S : Segment K K Z) {w : StageWidth J₁}
    (reg : w.Regular J₁) (kept : J₁.AnchorsKept Z (G.extend S).earlier) :
    ∀ᶠ i in atTop, 0 < (G.extend S).hitScale (w.current J₁ ∘ J₁.anchors.point) i ∧
      ((G.extend S).hitScale (w.current J₁ ∘ J₁.anchors.point) i)^1 ≤
        w.current J₁ ((G.extend S).atStart (Z.anchors.point i)) := by
  have tend : Tendsto (J₁.indexAt Z (G.extend S).earlier) atTop atTop :=
    (Endpoint.indexAt_strictMono _).tendsto_atTop
  filter_upwards [tend.eventually reg.vanishes.1, kept] with i hpos hk
  refine ⟨hpos, ?_⟩
  rw [pow_one]
  change w.current J₁ (J₁.anchors.point (J₁.indexAt Z (G.extend S).earlier i)) ≤
    w.current J₁ (J₁.inputAt Z (G.extend S).earlier (Z.anchors.point i))
  rw [hk]

/-- The width at the hits is the width of the smaller family at the hits of
the smaller member, when that width is the width of the realization read
through the replay and the replay keeps the anchors of the realization. -/
theorem extend_width_after (G : Segment X J₁ K) (S : Segment K K Z) {w : StageWidth J₁}
    (reg : w.Regular J₁) (keptG : J₁.AnchorsKept K G.earlier) {u : StageWidth K}
    (eqU : EqOn (u.current K) (w.current J₁ ∘ J₁.inputAt K G.earlier) K.field.core.realDomain) :
    ∀ᶠ i in atTop, 0 < (G.extend S).hitScale (w.current J₁ ∘ J₁.anchors.point) i ∧
      ((G.extend S).hitScale (w.current J₁ ∘ J₁.anchors.point) i)^1 ≤
        S.hitScale (u.current K ∘ K.anchors.point) i := by
  have tendS : Tendsto (K.indexAt Z S.earlier) atTop atTop := (Endpoint.indexAt_strictMono _).tendsto_atTop
  have tend : Tendsto (J₁.indexAt Z (G.extend S).earlier) atTop atTop :=
    (Endpoint.indexAt_strictMono _).tendsto_atTop
  filter_upwards [tend.eventually reg.vanishes.1, tendS.eventually keptG] with i hpos hk
  refine ⟨hpos, ?_⟩
  rw [pow_one]
  have split : J₁.indexAt Z (G.extend S).earlier i = J₁.indexAt K G.earlier (K.indexAt Z S.earlier i) := by
    change J₁.indexAt Z (G.earlier.trans S.earlier) i = _
    rw [Endpoint.indexAt_trans]
    rfl
  change w.current J₁ (J₁.anchors.point (J₁.indexAt Z (G.extend S).earlier i)) ≤
    u.current K (K.anchors.point (K.indexAt Z S.earlier i))
  rw [eqU (K.anchors.admissible _), Function.comp_apply, hk, split]

end Segment

#print axioms Segment.extend_width_before
#print axioms Segment.extend_width_after

end Hilbert16.CleanRoom
