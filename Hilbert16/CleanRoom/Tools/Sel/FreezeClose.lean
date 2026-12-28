import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreezeClose
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.Tools.TaylorSliceSel
/-! # From comparisons at frozen points to comparisons of frozen maps, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
-/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric

open scoped Topology ContDiff

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {power : ℕ} {slice : ℕ → Set (Space N)}

namespace Segment

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E : Endpoint source} (C : Segment X I E)

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

/-- The points whose original free inputs are those of the anchor. -/

def frozenSel (fr : Fin kF → Fin X.k) (W : Endpoint source) (a : ℕ) : Set (Space (W.n + W.k)) := {x | C.freezeSel fr W a x = x}

theorem freeze_freeze_sel (W : Endpoint source) (a : ℕ) (x : Space (W.n + W.k)) :
    C.freezeSel fr W a (C.freezeSel fr W a x) = C.freezeSel fr W a x := by
  classical
  funext i
  by_cases fixed : ∃ j, i.val = W.n + (C.retention.free (fr j)).val
  · simp [freezeSel, fixed]
  · simp [freezeSel, fixed]

theorem dist_freeze_le_sel (W : Endpoint source) (a : ℕ) (x : Space (W.n + W.k)) :
    dist (C.freezeSel fr W a x) (W.anchors.point a) ≤ dist x (W.anchors.point a) := by
  classical
  refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
  by_cases fixed : ∃ j, i.val = W.n + (C.retention.free (fr j)).val
  · have e : C.freezeSel fr W a x i = W.anchors.point a i := by simp [freezeSel, fixed]
    rw [e, dist_self]
    exact dist_nonneg
  · have e : C.freezeSel fr W a x i = x i := by simp [freezeSel, fixed]
    rw [e]
    exact dist_le_pi_dist x _ i

/-- Componentwise comparisons at the frozen points give the comparison of
the frozen maps used by `compareAt` and `compareTrial`.
Source: `05-elimination.tex:96–98,241–245,495–506`. -/

theorem closeOn_freeze_sel {p : ℕ} {W : Endpoint source} {ρ : ℕ → ℝ} {power order accuracy : ℕ}
    {f g : ℕ → Space (W.n + W.k) → Space p} {admitted : ℕ → Set (Space (W.n + W.k))}
    (near : ∀ l, NearIn W.anchors.point ρ power (C.frozenSel fr W) order accuracy
      (fun i x => f i x l) (fun i x => g i x l))
    (adm : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ i in atTop,
      ∀ x ∈ ball (W.anchors.point i) (c₀ * ρ i ^ power), x ∈ admitted i)
    (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) :
    CloseOn W.anchors.point ρ power order accuracy admitted
      (fun i x => f i (C.freezeSel fr W i x)) (fun i x => g i (C.freezeSel fr W i x)) := by
  have ef : (fun i x => f i (C.freezeSel fr W i x)) =
      fun i x => f i (C.freezeSel fr W i 0 + C.freezeLinearSel fr W x) := by
    funext i x
    rw [C.freeze_affine_sel]
  have eg : (fun i x => g i (C.freezeSel fr W i x)) =
      fun i x => g i (C.freezeSel fr W i 0 + C.freezeLinearSel fr W x) := by
    funext i x
    rw [C.freeze_affine_sel]
  rw [ef, eg]
  refine closeOn_of_nearIn near (fun _ => Segment.norm_freezeLinearSel_le (C := C) (fr := fr) W) (fun i x => ?_) adm nonneg
  rw [← C.freeze_affine_sel]
  exact ⟨C.freeze_freeze_sel W i x, C.dist_freeze_le_sel W i x⟩

end Segment

end Hilbert16.CleanRoom

#print axioms Hilbert16.CleanRoom.Segment.freeze_freeze_sel
#print axioms Hilbert16.CleanRoom.Segment.dist_freeze_le_sel
#print axioms Hilbert16.CleanRoom.Segment.closeOn_freeze_sel
