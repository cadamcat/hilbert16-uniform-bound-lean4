import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CompareAdmit
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AnchorTests
import Hilbert16.CleanRoom.Tools.Sel.FreezeClose
import Hilbert16.CleanRoom.Tools.Sel.FreezeRoom
import Hilbert16.CleanRoom.Tools.Sel.FrozenSegment
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.SelCovers
/-! # Admission of the frozen balls in a comparison, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:96–98,241–245,319–332,495–506`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace CommonInputs

variable {U W : Endpoint source} {extra : ℕ} (p : CommonInputs U W extra)

end CommonInputs

namespace Segment

variable {X I E : Endpoint source} (V : Segment X I E)

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

/-- The frozen image of a whole power ball is admitted by a comparison as
soon as the frozen cut balls lie in the room of the later chart and are
selected into the room of the earlier one. -/

theorem compare_admitted_sel {U W : Endpoint source} {extra : ℕ} (p : CommonInputs U W extra)
    (hW : ∀ j, (V.retention.free (fr j)).val < W.k) {ρ : ℕ → ℝ} {power : ℕ}
    (roomW : RoomIn W.anchors.point ρ power
      (frozenSlice (fun j => (⟨(V.retention.free (fr j)).val, hW j⟩ : Fin W.k)) W.anchors.point)
      W.field.core.realDomain)
    (roomU : RoomIn W.anchors.point ρ power
      (frozenSlice (fun j => (⟨(V.retention.free (fr j)).val, hW j⟩ : Fin W.k)) W.anchors.point)
      (p.project ⁻¹' U.field.core.realDomain))
    (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ i in atTop, ∀ x ∈ ball (W.anchors.point i) (c₀ * ρ i ^ power),
      x ∈ {x | let y := V.freezeSel fr W i x
               y ∈ W.field.core.realDomain ∧ p.project y ∈ U.field.core.realDomain} := by
  have e : V.frozenSel fr W = frozenSlice (fun j => (⟨(V.retention.free (fr j)).val, hW j⟩ : Fin W.k))
      W.anchors.point := funext (V.frozen_eq_frozenSlice_sel W hW)
  obtain ⟨c, hc, ev⟩ := roomW.inter roomU nonneg
  obtain ⟨c₀, hc₀, ev₀⟩ := V.freeze_ball_room_sel W
    (U := fun _ => W.field.core.realDomain ∩ p.project ⁻¹' U.field.core.realDomain)
    ⟨c, hc, ev.mono fun i hi => by rw [e]; exact hi⟩
  exact ⟨c₀, hc₀, ev₀.mono fun i hi x hx => hi x hx⟩

end Segment

namespace LiftRequest

variable {X I Y J D E : Endpoint source} {C : Segment Y J D} {L : Layout C e r}
  (R : LiftRequest X I L)

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

/-- Componentwise comparisons of the inputs at the frozen points, with
the frozen cut balls in both rooms, give the comparison of the inputs. -/

theorem inputsAtAnchor_of_near_sel (V : Segment X I E) {U W : Endpoint source} {ρ : ℕ → ℝ}
    {power order accuracy : ℕ} (old : J.Earlier U) (new : I.Earlier W)
    (p : CommonInputs U W R.mode.fresh) (proj : CommonInputs J I 1) (retains : p.retains)
    (lower : ∀ i, (proj.ordinary i).val = i.val)
    (hW : ∀ j, (V.retention.free (fr j)).val < W.k)
    (near : ∀ l, NearIn W.anchors.point (ρ ∘ I.indexAt W new) power (V.frozenSel fr W) order accuracy
      (fun _ x => proj.project (I.inputAt W new x) l)
      (fun _ x => J.inputAt U old (p.project x) l))
    (roomW : RoomIn W.anchors.point (ρ ∘ I.indexAt W new) power
      (frozenSlice (fun j => (⟨(V.retention.free (fr j)).val, hW j⟩ : Fin W.k)) W.anchors.point)
      W.field.core.realDomain)
    (roomU : RoomIn W.anchors.point (ρ ∘ I.indexAt W new) power
      (frozenSlice (fun j => (⟨(V.retention.free (fr j)).val, hW j⟩ : Fin W.k)) W.anchors.point)
      (p.project ⁻¹' U.field.core.realDomain))
    (nonneg' : ∀ᶠ i in atTop, 0 ≤ (ρ ∘ I.indexAt W new) i) :
    R.inputsAtAnchorSel fr V U W ρ power order accuracy := by
  exact ⟨old, new, p, proj, retains, lower,
    V.closeOn_freeze_sel (f := fun _ x => proj.project (I.inputAt W new x))
      (g := fun _ x => J.inputAt U old (p.project x)) near
      (V.compare_admitted_sel p hW roomW roomU nonneg') nonneg'⟩

end LiftRequest

end Hilbert16.CleanRoom

#print axioms Hilbert16.CleanRoom.Segment.compare_admitted_sel
#print axioms Hilbert16.CleanRoom.LiftRequest.inputsAtAnchor_of_near_sel
