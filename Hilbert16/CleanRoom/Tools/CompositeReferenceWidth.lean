import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CommonEnd
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.ReplayLayout
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.ReferenceTransverseTransport
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.WidthScale
/-! # The common corrected reference width of the composite chart

The active prefix is chosen at its exact completed references.
Its inherited floor reads the prescribed width of the thickness
chart. At the selected final hits the two widths satisfy fixed
mutual power comparisons, independently of record accuracy.
Source: `05-elimination.tex:636–685,870–909,931–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y Z I J K E U : Endpoint source} {C : Segment Y J E} {L : Layout C e r}
  {R : LiftRequest X K L} {S : Segment X K U} {M : Layout S e r}
  {G : Segment Z I K} {w : StageWidth I}

set_option backward.isDefEq.respectTransparency false in
/-- The selected thickness clock transports the fixed comparison
between the original physical anchor and the corrected center
reference to the global inherited floor. -/
theorem keeps.composite_reference_comparison (h : R.keeps M)
    (reg : w.Regular I) (kept : I.AnchorsKept K G.earlier)
    (width : EqOn (R.width.current K) (w.current I ∘ G.atStart) K.field.core.realDomain)
    (compare : ∀ᶠ i in atTop, 0 < R.base (R.referenceIndex i) ∧ 0 < R.referenceWidth i ∧
      (R.base (R.referenceIndex i))^4 ≤ R.referenceWidth i ∧
      (R.referenceWidth i)^4 ≤ R.base (R.referenceIndex i)) :
    let ρ := (G.extend S.suffix).hitScale (w.current I ∘ I.anchors.point)
    let η := S.hitScale R.ambientReferenceWidth
    ∀ᶠ a in atTop, 0 < ρ a ∧ ρ a ≤ 1 ∧ 0 < η a ∧ ρ a^4 ≤ η a ∧ η a^4 ≤ ρ a := by
  let Q := G.extend S.suffix
  let ρ := Q.hitScale (w.current I ∘ I.anchors.point)
  let η := S.hitScale R.ambientReferenceWidth
  obtain ⟨time,keeps⟩ := h
  have strict := keeps.2.2.choose_spec.choose_spec.1
  have tick (a : ℕ) : K.indexAt U S.earlier a = R.referenceIndex (time a) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,clock⟩ := keeps
    exact clock a
  have widths : η = R.referenceWidth ∘ time := R.alignedWidth keeps
  have reference : ∀ᶠ a in atTop, ρ a = R.base (R.referenceIndex (time a)) := by
    filter_upwards [(Endpoint.indexAt_strictMono S.earlier).tendsto_atTop.eventually kept] with a ha
    have read := width (K.anchors.admissible (K.indexAt U S.earlier a))
    change R.width.current K (K.anchors.point (K.indexAt U S.earlier a)) =
      w.current I (G.atStart (K.anchors.point (K.indexAt U S.earlier a))) at read
    rw [show G.atStart (K.anchors.point (K.indexAt U S.earlier a)) =
      I.anchors.point (I.indexAt K G.earlier (K.indexAt U S.earlier a)) from ha] at read
    change w.current I (I.anchors.point (I.indexAt U (G.earlier.trans S.earlier) a)) = _
    rw [Endpoint.indexAt_trans G.earlier S.earlier,Function.comp_apply,← read,tick]
    rfl
  have unit : ∀ᶠ a in atTop, ρ a ≤ 1 :=
    (reg.vanishes.2.comp (Endpoint.indexAt_strictMono Q.earlier).tendsto_atTop).eventually (ge_mem_nhds one_pos)
  filter_upwards [strict.tendsto_atTop.eventually compare,reference,unit] with a ha hb hu
  change 0<ρ a ∧ ρ a≤1 ∧ 0<η a ∧ ρ a^4≤η a ∧ η a^4≤ρ a
  rw [hb,widths,Function.comp_apply]
  exact ⟨ha.1,by rwa [← hb],ha.2.1,ha.2.2⟩

#print axioms keeps.composite_reference_comparison

end Hilbert16.CleanRoom.LiftRequest
