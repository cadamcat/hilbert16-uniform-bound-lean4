import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.AnchorTests
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreezeClose
import Hilbert16.CleanRoom.FreezeRoom
import Hilbert16.CleanRoom.FrozenSegment
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionRoom
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # Admission of the frozen balls in a comparison

Selecting the common inputs of two charts is a coordinate selection, so
it moves no two points further apart. When it carries the anchors of the
later chart to those of the earlier one and frozen points to frozen
points, it selects the cut balls about the later anchors into the room of
the earlier chart as soon as the cut balls about the earlier anchors lie
there. Together with the room of the later chart, the frozen image of a
whole power ball is then admitted by the comparison, and componentwise
comparisons at the frozen points give the comparison of the inputs.
Source: `05-elimination.tex:96–98,241–245,319–332,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Two rooms give a room in their intersection. -/
theorem RoomIn.inter {N : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {power : ℕ}
    {slice : ℕ → Set (Space N)} {U₁ U₂ : Set (Space N)}
    (h₁ : RoomIn a ρ power slice U₁) (h₂ : RoomIn a ρ power slice U₂)
    (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) : RoomIn a ρ power slice (U₁ ∩ U₂) := by
  obtain ⟨c₁, hc₁, ev₁⟩ := h₁
  obtain ⟨c₂, hc₂, ev₂⟩ := h₂
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  filter_upwards [ev₁, ev₂, nonneg] with i e₁ e₂ hρ x hx
  have s : 0 ≤ ρ i ^ power := pow_nonneg hρ power
  exact ⟨e₁ (mem_region_of_le s (min_le_left _ _) hx),
    e₂ (mem_region_of_le s (min_le_right _ _) hx)⟩

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace CommonInputs

variable {U W : Endpoint source} {extra : ℕ} (p : CommonInputs U W extra)

/-- Selecting the common inputs moves no two points further apart. -/
theorem dist_project_le (x y : Space (W.n + W.k)) :
    dist (p.project x) (p.project y) ≤ dist x y := by
  refine (dist_pi_le_iff dist_nonneg).2 fun l => ?_
  induction l using Fin.addCases with
  | left j =>
    simp only [project, Fin.append_left]
    exact dist_le_pi_dist x y _
  | right j =>
    simp only [project, Fin.append_right]
    exact dist_le_pi_dist x y _

/-- The selection reads every free input at the same index, so it carries
frozen points about one anchor to frozen points about its selection. -/
theorem project_frozenSlice {k' : ℕ} (free : Fin k' → Fin W.k) (free' : Fin k' → Fin U.k)
    (same : ∀ j, (free j).val = (free' j).val) {a : ℕ → Space (W.n + W.k)}
    {a' : ℕ → Space (U.n + U.k)} {i i' : ℕ} (anchor : p.project (a i) = a' i')
    {y : Space (W.n + W.k)} (hy : y ∈ frozenSlice free a i) :
    p.project y ∈ frozenSlice free' a' i' := by
  intro j
  have back : Fin.cast p.free.symm (free' j) = free j := Fin.ext (same j).symm
  show p.project y (Fin.natAdd U.n (free' j)) = a' i' (Fin.natAdd U.n (free' j))
  rw [← anchor]
  simp only [project, Fin.append_right, back]
  exact hy j

/-- The selection pulls a room of the earlier chart back to the later
chart along aligned anchors. -/
theorem roomIn_project {ρ : ℕ → ℝ} {power : ℕ} {a : ℕ → Space (W.n + W.k)}
    {a' : ℕ → Space (U.n + U.k)} {slice : ℕ → Set (Space (W.n + W.k))}
    {slice' : ℕ → Set (Space (U.n + U.k))} {S : Set (Space (U.n + U.k))}
    (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop) (room : RoomIn a' ρ power slice' S)
    (anchor : ∀ᶠ i in atTop, p.project (a i) = a' (σ i))
    (into : ∀ᶠ i in atTop, ∀ y ∈ slice i, p.project y ∈ slice' (σ i))
    (unit : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1) :
    RoomIn a (ρ ∘ σ) power slice (p.project ⁻¹' S) := by
  refine RoomIn.of_map σ hσ room (fun _ => p.project) one_pos ?_ into
    ⟨1, one_pos, Eventually.of_forall fun _ _ _ _ h => h⟩ unit
  filter_upwards [anchor] with i hi y _
  rw [one_mul, ← hi]
  exact p.dist_project_le y (a i)

end CommonInputs

namespace Segment

variable {X I E : Endpoint source} (V : Segment X I E)

/-- The frozen image of a whole power ball is admitted by a comparison as
soon as the frozen cut balls lie in the room of the later chart and are
selected into the room of the earlier one. -/
theorem compare_admitted {U W : Endpoint source} {extra : ℕ} (p : CommonInputs U W extra)
    (hW : ∀ j, (V.retention.free j).val < W.k) {ρ : ℕ → ℝ} {power : ℕ}
    (roomW : RoomIn W.anchors.point ρ power
      (frozenSlice (fun j => (⟨(V.retention.free j).val, hW j⟩ : Fin W.k)) W.anchors.point)
      W.field.core.realDomain)
    (roomU : RoomIn W.anchors.point ρ power
      (frozenSlice (fun j => (⟨(V.retention.free j).val, hW j⟩ : Fin W.k)) W.anchors.point)
      (p.project ⁻¹' U.field.core.realDomain))
    (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ i in atTop, ∀ x ∈ ball (W.anchors.point i) (c₀ * ρ i ^ power),
      x ∈ {x | let y := V.freeze W i x
               y ∈ W.field.core.realDomain ∧ p.project y ∈ U.field.core.realDomain} := by
  have e : V.frozen W = frozenSlice (fun j => (⟨(V.retention.free j).val, hW j⟩ : Fin W.k))
      W.anchors.point := funext (V.frozen_eq_frozenSlice W hW)
  obtain ⟨c, hc, ev⟩ := roomW.inter roomU nonneg
  obtain ⟨c₀, hc₀, ev₀⟩ := V.freeze_ball_room W
    (U := fun _ => W.field.core.realDomain ∩ p.project ⁻¹' U.field.core.realDomain)
    ⟨c, hc, ev.mono fun i hi => by rw [e]; exact hi⟩
  exact ⟨c₀, hc₀, ev₀.mono fun i hi x hx => hi x hx⟩

end Segment

namespace LiftRequest

variable {X I Y J D E : Endpoint source} {C : Segment Y J D} {L : Layout C e r}
  (R : LiftRequest X I L)

/-- Componentwise comparisons of the inputs at the frozen points, with
the frozen cut balls in both rooms, give the comparison of the inputs. -/
theorem inputsAtAnchor_of_near (V : Segment X I E) {U W : Endpoint source} {ρ : ℕ → ℝ}
    {power order accuracy : ℕ} (old : J.Earlier U) (new : I.Earlier W)
    (p : CommonInputs U W R.mode.fresh) (proj : CommonInputs J I 1) (retains : p.retains)
    (lower : ∀ i, (proj.ordinary i).val = i.val)
    (hW : ∀ j, (V.retention.free j).val < W.k)
    (near : ∀ l, NearIn W.anchors.point (ρ ∘ I.indexAt W new) power (V.frozen W) order accuracy
      (fun _ x => proj.project (I.inputAt W new x) l)
      (fun _ x => J.inputAt U old (p.project x) l))
    (roomW : RoomIn W.anchors.point (ρ ∘ I.indexAt W new) power
      (frozenSlice (fun j => (⟨(V.retention.free j).val, hW j⟩ : Fin W.k)) W.anchors.point)
      W.field.core.realDomain)
    (roomU : RoomIn W.anchors.point (ρ ∘ I.indexAt W new) power
      (frozenSlice (fun j => (⟨(V.retention.free j).val, hW j⟩ : Fin W.k)) W.anchors.point)
      (p.project ⁻¹' U.field.core.realDomain))
    (nonneg' : ∀ᶠ i in atTop, 0 ≤ (ρ ∘ I.indexAt W new) i) :
    R.inputsAtAnchor V U W ρ power order accuracy := by
  exact ⟨old, new, p, proj, retains, lower,
    V.closeOn_freeze (f := fun _ x => proj.project (I.inputAt W new x))
      (g := fun _ x => J.inputAt U old (p.project x)) near
      (V.compare_admitted p hW roomW roomU nonneg') nonneg'⟩

end LiftRequest

#print axioms RoomIn.inter
#print axioms CommonInputs.dist_project_le
#print axioms CommonInputs.project_frozenSlice
#print axioms CommonInputs.roomIn_project
#print axioms Segment.compare_admitted
#print axioms LiftRequest.inputsAtAnchor_of_near

end Hilbert16.CleanRoom
