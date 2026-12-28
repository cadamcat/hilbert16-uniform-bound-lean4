import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreeThrough
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SingleChange
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Tools.CopiedStartRoom
import Hilbert16.CleanRoom.Tools.KeepsFromReads
import Hilbert16.CleanRoom.Tools.MemberStartRoom
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.PromotionFinalRetainedRanges
import Hilbert16.CleanRoom.Tools.PromotionSectionIndex
import Hilbert16.CleanRoom.Tools.PromotionSectionRowLibrary
import Hilbert16.CleanRoom.Tools.PromotionSelectedLogRoom
import Hilbert16.CleanRoom.Tools.PromotionSelectedPhysicalSection
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.StartRoomWith
/-! # The start room and the height of the section parent of a member

A comparison of the parent of the section of a block base with the parent of the
section of a realization has the start room of the realization: the sections keep
the free room near their anchors, and the free inputs of the realization at its
anchors are those of the base at the clock of the member. A comparison along a
clock which sends the transverse input to the transverse input reads, on a
tail, the transverse anchor value of the old parent at the clock. The original
embeddings of the member lie in the retained comparison of the parents. A
section of a chart has a selected copy along any increasing clock: the selected
parent and its section, with the transverse anchor values read along the clock.
Source: `05-elimination.tex:84–98,233–245,598–605,636–673,838–858`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The comparison of the parent of the section of a base with the parent of the
section of a realization has the start room of the realization, read at the
clock of the member. The constant and the power of the room are kept. -/
theorem Retention.startRoomWith_of_member_section {Z Za J Ja : Endpoint source}
    (secZ : SectionOf Za Z) (secJ : SectionOf Ja J) (g : Retention Za Ja)
    {zclock : ℕ → ℕ} (hz : Tendsto zclock atTop atTop) {f : Fin Z.k → Fin J.k}
    (free : ∀ (j : Fin Za.k) (j' : Fin Z.k), j.val = j'.val → (g.free j).val = (f j').val)
    (base : ∀ᶠ b in atTop, ∀ j, J.field.freeInput (J.anchors.point b) (f j) =
      Z.field.freeInput (Z.anchors.point (zclock b)) j)
    {σ : ℕ → ℝ} (nonneg : ∀ a, 0 ≤ σ a) (le1 : ∀ᶠ a in atTop, σ a ≤ 1)
    {c : ℝ} {power : ℕ} (hc : 0 < c)
    (ev : ∀ᶠ b in atTop, ∀ w : Space J.k,
      dist w (J.field.freeInput (J.anchors.point b)) < c * σ b ^ power →
      (∀ j, w (J.oldFree j) = J.field.freeInput (J.anchors.point b) (J.oldFree j)) →
      segment ℝ (fun j => J.field.freeInput (J.anchors.point b) (f j)) (fun j => w (f j)) ⊆
        Z.field.core.freeDomain →
      w ∈ J.field.core.freeDomain) :
    g.StartRoomWith σ c power := by
  have hZ : Za.k = Z.k := secZ.2.1
  have hJ : Ja.k = J.k := secJ.2.1
  have keepZ := secZ.keepsFreeDomain hZ c
  obtain ⟨_, oldJa⟩ := secJ.2.2.2.1.oldFree
  unfold Retention.StartRoomWith
  filter_upwards [ev, le1, hz.eventually keepZ, base] with a hroom hle hkeep hbase w near frozen seg
  have anchorJ (j : Fin J.k) : Ja.field.freeInput (Ja.anchors.point a) (Fin.cast hJ.symm j) =
      J.field.freeInput (J.anchors.point a) j := secJ.anchor_free a j
  let w' : Space J.k := fun j => w (Fin.cast hJ.symm j)
  have powLe : σ a ^ power ≤ 1 := pow_le_one₀ (nonneg _) hle
  have distW : dist w' (J.field.freeInput (J.anchors.point a)) < c * σ a ^ power := by
    have eqA : J.field.freeInput (J.anchors.point a) =
        fun j => Ja.field.freeInput (Ja.anchors.point a) (Fin.cast hJ.symm j) := by
      funext j
      rw [anchorJ]
    rw [eqA, dist_comp_cast]
    exact near
  have frozenW (j) : w' (J.oldFree j) = J.field.freeInput (J.anchors.point a) (J.oldFree j) := by
    have back : Fin.cast hJ.symm (J.oldFree j) = Ja.oldFree j := by
      apply Fin.ext
      have e := congrArg Fin.val (oldJa j)
      simp only [Fin.val_cast] at e ⊢
      exact e.symm
    change w (Fin.cast hJ.symm (J.oldFree j)) = _
    rw [back, frozen j, ← anchorJ, back]
  have gf (j : Fin Z.k) : g.free (Fin.cast hZ.symm j) = Fin.cast hJ.symm (f j) :=
    Fin.ext (free _ j rfl)
  have segZ : segment ℝ (fun j => J.field.freeInput (J.anchors.point a) (f j)) (fun j => w' (f j)) ⊆
      Z.field.core.freeDomain := by
    rintro y ⟨α, β, hα, hβ, hαβ, rfl⟩
    let Y : Space Za.k := α • (fun i => Ja.field.freeInput (Ja.anchors.point a) (g.free i)) +
      β • (fun i => w (g.free i))
    have inZa : Y ∈ Za.field.core.freeDomain := seg ⟨α, β, hα, hβ, hαβ, rfl⟩
    have read (j : Fin Z.k) : (α • (fun j => J.field.freeInput (J.anchors.point a) (f j)) +
        β • (fun j => w' (f j))) j = Y (Fin.cast hZ.symm j) := by
      simp only [Y, w', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [gf, anchorJ]
    have yEq : (α • (fun j => J.field.freeInput (J.anchors.point a) (f j)) +
        β • (fun j => w' (f j))) = fun j => Y (Fin.cast hZ.symm j) := funext read
    rw [yEq]
    refine hkeep _ ?_ fun j => ?_
    · simpa only [Fin.cast_cast, Fin.cast_eq_self] using inZa
    · have hit : Z.anchors.point (zclock a) (Fin.natAdd Z.n j) =
          J.field.freeInput (J.anchors.point a) (f j) := (hbase j).symm
      change |Y (Fin.cast hZ.symm j) - Z.anchors.point (zclock a) (Fin.natAdd Z.n j)| ≤ c
      rw [hit, ← read]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hα' : α = 1 - β := by linarith
      have dj : |w' (f j) - J.field.freeInput (J.anchors.point a) (f j)| < c := by
        have d := dist_le_pi_dist w' (J.field.freeInput (J.anchors.point a)) (f j)
        rw [Real.dist_eq] at d
        exact d.trans_lt (distW.trans_le (mul_le_of_le_one_right hc.le powLe))
      calc |α * J.field.freeInput (J.anchors.point a) (f j) + β * w' (f j) -
            J.field.freeInput (J.anchors.point a) (f j)|
          = β * |w' (f j) - J.field.freeInput (J.anchors.point a) (f j)| := by
            have eq : α * J.field.freeInput (J.anchors.point a) (f j) + β * w' (f j) -
                J.field.freeInput (J.anchors.point a) (f j) =
                β * (w' (f j) - J.field.freeInput (J.anchors.point a) (f j)) := by
              rw [hα']
              ring
            rw [eq, abs_mul, abs_of_nonneg hβ]
        _ ≤ 1 * c := mul_le_mul (by linarith) dj.le (abs_nonneg _) zero_le_one
        _ = c := one_mul c
  have inJ : w' ∈ J.field.core.freeDomain := hroom w' distW frozenW segZ
  have inJa := secJ.2.2.2.1.free_mem hJ inJ
  have eqW : w = fun j => w' (Fin.cast hJ j) := by
    funext j
    change w j = w (Fin.cast hJ.symm (Fin.cast hJ j))
    rw [Fin.cast_cast, Fin.cast_eq_self]
  rw [eqW]
  exact inJa

/-- A comparison of two section parents which sends the transverse input to the
transverse input reads, on a tail, the old transverse anchor value at its clock. -/
theorem Retention.SameStage.section_height {X Y U J : Endpoint source} (center : SectionOf X Y)
    (sec : SectionOf U J) {g : Retention X U} {s : ℕ → ℕ} (same : g.SameStage s)
    (pos : (g.ordinary (Fin.cast center.1.symm (Fin.last Y.n))).val = J.n) :
    ∀ᶠ a in atTop, U.anchors.point a sec.transverseIndex =
      X.anchors.point (s a) center.transverseIndex := by
  filter_upwards [same.2.1] with a ha
  have e := congrFun ha (Fin.castAdd X.k (Fin.cast center.1.symm (Fin.last Y.n)))
  simp only [Retention.project, Fin.append_left] at e
  have idx : sec.transverseIndex =
      Fin.castAdd U.k (g.ordinary (Fin.cast center.1.symm (Fin.last Y.n))) := Fin.ext pos.symm
  rw [idx, e]
  rfl

private theorem member_range_of_composition {a b c a' b' c' : ℕ} (ha : a = a') (hb : b = b') (hc : c = c')
    {f : Fin a ↪o Fin c} {g : Fin b ↪o Fin c} {f' : Fin a' ↪o Fin c'} {g' : Fin b' ↪o Fin c'}
    (inner : Fin a' ↪o Fin b') (left : HEq f f') (right : HEq g g')
    (comp : ∀ i, f' i = g' (inner i)) : range f ⊆ range g := by
  subst a' b' c'
  rw [eq_of_heq left,eq_of_heq right]
  rintro _ ⟨i,rfl⟩
  exact ⟨inner i,(comp i).symm⟩

/-- The original embeddings of a member on the section of a base, read on the
section parent of its start, lie in the retained comparison of the parents. -/
theorem direct_retained_ranges {Xa Y G I J Um V E : Endpoint source} {B : Segment Y I V}
    {C : Segment Y J E} (center : SectionOf Xa Y) (oldF : G.frame = I.frame) (sec : SectionOf Um J)
    (p : Retention I J) (ret : Retention G Um) (g : Retention Xa Um)
    (node : HEq ret.node p.node) (free : HEq ret.free p.free)
    (ambientNode : HEq g.node C.retention.node) (ambientFree : HEq g.free C.retention.free)
    (keepsNode : ∀ i, C.retention.node i = p.node (B.retention.node i))
    (keepsFree : ∀ i, C.retention.free i = p.free (B.retention.free i)) :
    range g.node ⊆ range ret.node ∧ range g.free ⊆ range ret.free := by
  have centerF : Xa.frame = Y.frame := center.2.2.2.1.frame_eq
  have newF : Um.frame = J.frame := sec.2.2.2.1.frame_eq
  constructor
  · exact member_range_of_composition (congrArg (fun z : Σ a b : ℕ, FlagSignature a b => z.1) centerF)
      (congrArg (fun z : Σ a b : ℕ, FlagSignature a b => z.1) oldF)
      (congrArg (fun z : Σ a b : ℕ, FlagSignature a b => z.1) newF)
      B.retention.node ambientNode node keepsNode
  · exact member_range_of_composition (congrArg (fun z : Σ a b : ℕ, FlagSignature a b => z.2.1) centerF)
      (congrArg (fun z : Σ a b : ℕ, FlagSignature a b => z.2.1) oldF)
      (congrArg (fun z : Σ a b : ℕ, FlagSignature a b => z.2.1) newF)
      B.retention.free ambientFree free keepsFree

set_option backward.isDefEq.respectTransparency false in
/-- A section of a chart has a selected copy along any increasing clock: the
selection of the parent and its section, which carries the fields of the
section along the clock and the transverse anchor values of the parent along
the clock. -/
theorem SectionOf.selected_along {G D : Endpoint source} (sd : SectionOf G D) {v : ℕ → ℕ}
    (hv : StrictMono v) :
    ∃ (Gv K : Endpoint source) (secK : SectionOf Gv K), D.SelectedFields K v ∧
      G.SameCalculatedFields Gv ∧ G.Earlier Gv ∧
      ∀ a, Gv.anchors.point a secK.transverseIndex = G.anchors.point (v a) sd.transverseIndex := by
  let H := G.history.subsequence v hv
  let S : Segment G G H.endpoint := Segment.oneChange (G.history.subsequence_earlier v hv) .select
    (G.history.subsequence_instructions v hv)
  have index : G.indexAt H.endpoint S.earlier = G.indexAt D (sd.2.2.2.1.trans (Or.inl rfl)) ∘ v := by
    have e0 : G.indexAt H.endpoint S.earlier = v := G.history.subsequence_indexAt v hv S.earlier
    have e : G.indexAt D (sd.2.2.2.1.trans (Or.inl rfl)) = id := sd.index_id
    rw [e0, e]
    rfl
  have points : ∀ a, (reindex G.anchors v hv).point a =
      Function.update (G.anchors.point (G.indexAt D (sd.2.2.2.1.trans (Or.inl rfl)) (v a)))
        sd.transverseIndex (G.anchors.point (v a) sd.transverseIndex) := by
    intro a
    have e : G.indexAt D (sd.2.2.2.1.trans (Or.inl rfl)) (v a) = v a := congrFun sd.index_id (v a)
    rw [e, Function.update_eq_self]
    rfl
  obtain ⟨K, secK, fields, height⟩ := sd.selected_physical_section (Or.inl rfl) []
    (List.append_nil _).symm (fun _ h => (List.not_mem_nil h).elim) _ H S v hv
    (fun c => G.anchors.point c sd.transverseIndex) index points
  exact ⟨H.endpoint, K, secK, fields, ⟨_, H, rfl⟩, S.earlier, height⟩

#print axioms Retention.startRoomWith_of_member_section
#print axioms Retention.SameStage.section_height
#print axioms direct_retained_ranges
#print axioms SectionOf.selected_along

end Hilbert16.CleanRoom
