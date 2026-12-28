import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CommonRadii
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.InitialStretch
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.ModerateOutput
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplayLayout
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.SelectedWidthLimit
/-! # The source ball and the last Jacobian on the common scale

Take the ball from the forward estimate on the selected
layout, at its own anchor. The common thickness exponent
converts this radius and the loss of the inverse matrix.
Source: `05-elimination.tex:184–201,334–352,403–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r e' r' order : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {M : Layout V e' r'} {out : Powers}

theorem keeps.common_scale (calculus : Packages.FormulaPacketClosure source)
    (keep : R.keeps M) :
    Tendsto (V.hitScale R.ambientReferenceWidth) atTop (𝓝 0) ∧
    ∀ᶠ i in atTop, 0 < V.hitScale R.ambientReferenceWidth i ∧
      V.hitScale R.ambientReferenceWidth i ≤ 1 := by
  obtain ⟨time, layout⟩ := keep
  rw [Segment.hitScale, R.alignedWidth layout]
  obtain ⟨_, _, _, _, ht, _⟩ := layout
  obtain ⟨pos, tend⟩ := R.selected_width_limits calculus
  exact ⟨tend.comp ht.tendsto_atTop,
    ht.tendsto_atTop.eventually (pos.and (tend.eventually (ge_mem_nhds one_pos)))⟩

theorem keeps.common_end (calculus : Packages.FormulaPacketClosure source)
    (keep : R.keeps M)
    (fixed : ∀ᶠ i in atTop, ∀ j, V.atStart (E.anchors.point i) (Fin.natAdd I.n (V.retention.free j)) =
      X.anchors.point (V.index i) (Fin.natAdd X.n j))
    (bounds : M.Bounds (V.hitScale R.ambientReferenceTransverse) order out none) :
    RoomIn E.anchors.point (V.hitScale R.ambientReferenceWidth) (R.mode.power * out.availableSource)
      (frozenSlice V.oldFree E.anchors.point) E.field.core.realDomain ∧
    M.JacobianBound id M.anchor (V.hitScale R.ambientReferenceWidth)
      (R.mode.power * out.inverseJacobian) := by
  have units : ∀ᶠ i in atTop, 0 < V.hitScale R.ambientReferenceTransverse i ∧
      V.hitScale R.ambientReferenceTransverse i ≤ 1 := by
    obtain ⟨time, layout⟩ := keep
    rw [Segment.hitScale, R.alignedTransverse layout]
    obtain ⟨_, _, _, _, ht, _⟩ := layout
    exact ht.tendsto_atTop.eventually (R.reference_scale calculus).1
  obtain ⟨c, hc, room⟩ := M.cut_room bounds (fixed.mono M.assemble_anchor_of_free) units le_rfl
  obtain ⟨_, _, _, K, _, _, _, hK, near⟩ := bounds
  refine ⟨⟨c, hc, ?_⟩, K, hK, ?_⟩
  · filter_upwards [room] with i hi
    rw [region, R.hit_radius]
    exact hi
  · filter_upwards [near] with i hi
    rw [R.hit_radius]
    exact ⟨hi.2.2.2.1, hi.2.2.2.2.1⟩

#print axioms keeps.common_scale
#print axioms keeps.common_end

end Hilbert16.CleanRoom.LiftRequest
