import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CarriedTools
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FillHit
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreeThrough
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PlacedHitRoom
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectAdjustment
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
/-! # A continuation with the transported hit as its selected input

Once the first replacement and reorder are complete, a subsequence and
a correction of the lifted anchors place the transported hit in every
common coordinate. The extra coordinates keep their previous values.
These steps preserve the actual input map and the two power domains.
Source: `05-elimination.tex:233–245,254–262,387–400,425–435,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r l : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I Y J D W : Endpoint source}
  {C : Segment Y J D}

/-- The reverse Taylor stores, any further stores, the selection and
the opening substitution and reorder contain no explicit domain cut. -/
theorem Segment.keeps_opening {X : Endpoint source} (V : Segment X I W)
    (mode : Transverse I.m I.k e) (depth count stored : ℕ)
    (extra perm : List (Change I.m I.k))
    (stores : ∀ c ∈ extra, ∃ (d n : ℕ) (f : PacketFormula d n I.m I.k), c = .store f)
    (reorder : mode.reorder perm)
    (changes : V.changes = reverseBlock J.n count I.m I.k depth ++ extra ++ [.select] ++
      mode.withStored stored :: perm) :
    I.KeepsFreeDomain W := by
  apply V.earlier.keepsFreeDomain
  rw [← V.expands, List.drop_left, changes]
  intro i hi
  obtain ⟨c, hc, mem⟩ := List.mem_flatMap.mp hi
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with ((h | h) | rfl) | (rfl | h)
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
    simp [Change.instructions] at mem
    subst i
    trivial
  · obtain ⟨_, _, _, rfl⟩ := stores c h
    simp [Change.instructions] at mem
    subst i
    trivial
  · simp [Change.instructions] at mem
    subst i
    trivial
  · cases mode <;> simp [Transverse.withStored, Change.instructions, Replacement.thickness,
      Replacement.withFresh, Replacement.promotion] at mem
    · rcases mem with rfl | rfl | rfl | rfl | rfl <;> trivial
    · rcases mem with rfl | rfl | rfl <;> trivial
  · cases mode with
    | thickness =>
      obtain ⟨_, _, _, rfl⟩ := reorder
      obtain rfl := List.mem_singleton.mp h
      simp [Change.instructions] at mem
      subst i
      trivial
    | promotion =>
      change perm = [] at reorder
      simp [reorder] at h

/-- The selected common coordinates now equal the image of the final
center anchors under the center history. -/
theorem CommonInputs.place_selected (p : CommonInputs J W l)
    (L : Layout C e r) (hC : C.Hits)
    {ρ : ℕ → ℝ} {order : ℕ} {powers : Powers} {accuracy : Option ℕ}
    (bounds : L.Bounds ρ order powers accuracy) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (hIJ : I.Earlier J) (hIW : I.Earlier W) (kept : I.KeepsFreeDomain W)
    (time : ℕ → ℕ) (ht : Tendsto time atTop atTop)
    (aligned : ∀ᶠ i in atTop, p.project (W.anchors.point i) =
      J.anchors.point (J.indexAt D C.earlier (time i)))
    (frozen : Fin Y.k → Fin W.k) (same : ∀ j, (frozen j).val = (C.retention.free j).val) :
    ∃ (s : ℕ → ℕ) (B' : PacketRegimeWitness W.field.core) (H' : StageHistory source W.slots B')
      (S : Segment W W H'.endpoint),
      StrictMono s ∧ (S.retention = Retention.identity W ∧ S.clock = id) ∧ S.changes = [.select, .adjust] ∧
      W.indexAt H'.endpoint S.earlier = s ∧ W.inputAt H'.endpoint S.earlier = id ∧
      B'.point = p.placedHit C.earlier time ∘ s ∧
      (∀ a, p.project (B'.point a) = J.inputAt D C.earlier (D.anchors.point (time (s a)))) ∧
      ∀ pw, powers.availableSource ≤ pw →
        RoomIn B'.point (ρ ∘ time ∘ s) pw (frozenSlice frozen B'.point) W.field.core.realDomain ∧
        RoomIn B'.point (ρ ∘ time ∘ s) pw (frozenSlice frozen B'.point)
          (p.project ⁻¹' J.field.core.realDomain) := by
  have tr := p.placedHit_tracks C.earlier time ht aligned
  have fix := p.placedHit_fixed C.earlier time hIJ hIW aligned
  have rooms := fun pw (hpw : powers.availableSource ≤ pw) =>
    p.placedHit_rooms L hC bounds unit hIJ kept time ht aligned frozen same hpw
  have inside := (rooms powers.availableSource le_rfl).1.centers (frozenSlice_anchor _ _)
    (ht.eventually (unit.mono fun _ h => h.1))
  obtain ⟨s, B', H', S, hs, eq, plain, ch, idx, inp⟩ :=
    W.history.select_adjustment tr inside fix
  refine ⟨s, B', H', S, hs, plain, ch, idx, inp, eq, ?_, ?_⟩
  · intro a
    rw [eq, Function.comp_apply, placedHit, project_replaceCommon]
  · intro pw hpw
    rw [eq]
    obtain ⟨rW, rJ⟩ := rooms pw hpw
    exact ⟨rW.comp hs.tendsto_atTop, rJ.comp hs.tendsto_atTop⟩

#print axioms Segment.keeps_opening
#print axioms CommonInputs.place_selected

end Hilbert16.CleanRoom
