import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ChargedLower
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.JetPrefix
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReciprocalGrowth
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionCompose
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.GeneratorRoom
import Hilbert16.CleanRoom.Tools.Sel.HitRoom
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.Tools.TaylorSliceSel
import Hilbert16.CleanRoom.TransportedBall
/-! # A power lower bound at the independent arguments, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:120–131,156–173,283–317,508–526`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Metric

open scoped Topology

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n pw B : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  (V : Segment X I E) {ρ : ℕ → ℝ} {ν : Space I.m}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem maps_start_sel (room : RoomIn E.anchors.point (V.hitScale ρ) pw
      (frozenSlice (fun j => V.oldFree (fr j)) E.anchors.point) E.field.core.realDomain)
    (units : ∀ᶠ i in atTop, 0 < V.hitScale ρ i ∧ V.hitScale ρ i ≤ 1) :
    V.HitRoomSel fr I V.earlier ρ pw ∧
    MapsRegions E.anchors.point (V.hitScale ρ) pw (frozenSlice (fun j => V.oldFree (fr j)) E.anchors.point)
      (V.hitAt I V.earlier) pw (V.hitSliceSel fr I V.earlier) (fun _ => V.atStart) := by
  have slice : V.hitSliceSel fr I V.earlier =
      frozenSlice (fun j => V.retention.free (fr j)) (V.atStart ∘ E.anchors.point) := by
    funext a
    rw [V.hitSlice_eq_sel V.earlier rfl]
    simp only [Fin.cast_eq_self]
    rfl
  have same (j) : (V.retention.free (fr j)).val = (V.oldFree (fr j)).val := rfl
  unfold HitRoomSel
  rw [slice]
  refine ⟨V.earlier.transported_ball same units room, ?_⟩
  apply MapsRegions.of_growDIn (order := 1) le_rfl
    (V.earlier.growDIn room (units.mono fun _ h => ⟨h.1.le, h.2⟩) 1)
    (frozenSlice_convex _ _) _ _ le_rfl units
  · exact Eventually.of_forall fun i => ⟨frozenSlice_anchor _ _ i, rfl⟩
  · exact Eventually.of_forall (V.earlier.maps_frozen same)

theorem lower_at_start_sel (jets : ∀ X : Endpoint source, NearBackgroundJets X.field X.anchors.point)
    (lim : Tendsto (V.hitScale ρ) atTop (𝓝 0))
    (units : ∀ᶠ i in atTop, 0 < V.hitScale ρ i ∧ V.hitScale ρ i ≤ 1) (power : 1 ≤ pw)
    (room : RoomIn E.anchors.point (V.hitScale ρ) pw
      (frozenSlice (fun j => V.oldFree (fr j)) E.anchors.point) E.field.core.realDomain)
    (moderate : Factors.moderate ν (fun i => I.field.scale (V.atStart (E.anchors.point i)))
      (V.hitScale ρ))
    (low : ∀ᶠ i in atTop, V.hitScale ρ i ^ B ≤ monomialValue I.field ν (V.atStart (E.anchors.point i))) :
    LowerIn E.anchors.point (V.hitScale ρ) pw (frozenSlice (fun j => V.oldFree (fr j)) E.anchors.point) (B + 1)
      (fun _ => monomialValue I.field ν ∘ V.atStart) := by
  obtain ⟨before, maps⟩ := V.maps_start_sel room units
  have eq : (fun i => I.field.scale (V.atStart (E.anchors.point i))) =
      fun i => I.field.core.realScaleFunction (V.hitAt I V.earlier i) := by
    funext i
    exact RealPacketField.scale_eq_real _ _ (V.earlier.inside _ (E.anchors.admissible i))
  rw [eq] at moderate
  obtain ⟨c, _, hc, _, _, bound⟩ := V.chargedRoom_sel jets lim
    (units.mono fun _ h => h.1) power before moderate 1
  obtain ⟨d, hd, into⟩ := maps c hc
  refine ⟨d, hd, ?_⟩
  filter_upwards [bound, into, units, low,
    lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with i hi hm hu hl hs x hx
  have hh := (abs_le.mp (hi _ (hm x hx)).2.1).1
  let f := fun y => -(∑ j, ν j * I.field.scale y j)
  have variation : f (V.atStart (E.anchors.point i)) ≤ Real.log 2 + f (V.atStart x) := by
    change -Real.log 2 ≤ f (V.atStart x) - f (V.atStart (E.anchors.point i)) at hh
    linarith
  have exp := Real.exp_le_exp.mpr variation
  rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at exp
  change V.hitScale ρ i ^ (B + 1) ≤ |Real.exp (f (V.atStart x))|
  rw [abs_of_pos (Real.exp_pos _), pow_succ]
  have pay := mul_le_mul_of_nonneg_left hs.le (pow_nonneg hu.1.le B)
  linarith [hl.trans exp]

end Hilbert16.CleanRoom.Segment

#print axioms Hilbert16.CleanRoom.Segment.maps_start_sel
#print axioms Hilbert16.CleanRoom.Segment.lower_at_start_sel
