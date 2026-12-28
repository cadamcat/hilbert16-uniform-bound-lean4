import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Calculus.RetestDeterminations
import Hilbert16.CleanRoom.Calculus.RetestFreeCorrectionCase
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CurrentPrimitive
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FloorRoom
import Hilbert16.CleanRoom.FreeInputs
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.Tools.ActiveFloorAssembly
import Hilbert16.CleanRoom.Tools.CorrectedPrimitiveTests
import Hilbert16.CleanRoom.Tools.CorrectedSlice
import Hilbert16.CleanRoom.Tools.PrefixFreeDrift
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RetestRelation
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! The reference of the primitive extension has the same added
values as the floor on the completed active chart. The retained
free coordinates have only an absolute vanishing displacement.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:383–400,593–605,636–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Endpoint

theorem first_earlier_active (X : Endpoint source) : X.first.Earlier X := by
  unfold first
  split
  · exact Or.inl rfl
  · rename_i p ps h
    exact Or.inr ⟨p, by rw [h]; exact List.mem_cons_self, rfl⟩

end Endpoint

namespace FloorPlan

variable {X : Endpoint source} (R : FloorPlan X)
  {U : Type} {N d : ℕ} {c : Space N}
  {Z : Fin (d + 1) → RealPacketField U R.extension.signature N c}
  {D : PacketRegimeWitness (Z 0).core} (H : StageHistory source Z D)
  (g : Retention X.first H.endpoint)

/-- The enlarged primitive has a power room at the active reference
of the numerical plan, even if an earlier inserted free input has
been corrected in the chronological prefix. -/
theorem addedRoom_of_primitive_slice {s u v t : ℕ → ℕ} (prim : g.Primitive s)
    (free : HEq g.free R.free) (hu : StrictMono u) (hv : StrictMono v) (ht : StrictMono t)
    (matchActive : ∀ a, R.extension.subsequence (u a) = v a)
    (clock : ∀ a, H.endpoint.index (t a) = X.index (v a))
    (added : ∀ a j, j ∉ range g.free →
      H.endpoint.field.freeInput (D.point (t a)) j =
        R.extension.flag.sequence.scale (u a) (R.extension.signature.freeNode j))
    (slice : ∀ᶠ a in atTop, ∀ x : Space R.extension.freeCount,
      dist x (H.endpoint.field.freeInput (D.point a)) < 1 →
      (∀ j, x (H.oldFree j) = H.endpoint.field.freeInput (D.point a) (H.oldFree j)) →
      x ∈ (Z 0).core.freeDomain)
    (limit : Tendsto R.value atTop (𝓝 0)) : R.addedRoom (Z 0).core.freeDomain u := by
  let h := X.first_earlier_active
  obtain ⟨hk,fixed,drift⟩ := h.freeDrift
  let ref (a : ℕ) : Space R.extension.freeCount := fun j =>
    R.extension.flag.sequence.scale (u a) (R.extension.signature.freeNode j)
  let old (a : ℕ) : Space R.extension.freeCount := H.endpoint.field.freeInput (D.point (t a))
  have align (i : Fin X.first.k) : g.free i = R.free (Fin.cast hk i) := heq_apply hk free i _ rfl
  have rangeEq : range g.free = range R.free := heq_range hk free
  have refEq (a : ℕ) (i : Fin X.first.k) : ref a (g.free i) =
      X.field.freeInput (X.anchors.point (v a)) (Fin.cast hk i) := by
    rw [align]
    exact (R.old_free (u a) (Fin.cast hk i)).trans
      (congrArg (fun q => X.field.freeInput (X.anchors.point q) (Fin.cast hk i)) (matchActive a))
  have same := prim.2.2.2.1
  have oldEq : ∀ᶠ a in atTop, ∀ i : Fin X.first.k,
      old a (g.free i) = X.first.field.freeInput (X.first.anchors.point (X.first.indexAt X h (v a))) i := by
    filter_upwards [ht.tendsto_atTop.eventually same.2.1, ht.tendsto_atTop.eventually same.2.2.1] with a proj idx i
    have times : s (t a) = X.first.indexAt X h (v a) := X.first.history.strict.injective
      (idx.symm.trans ((clock a).trans (congrFun h.index_eq (v a))))
    rw [times] at proj
    change D.point (t a) (Fin.natAdd N (g.free i)) =
      X.first.anchors.point (X.first.indexAt X h (v a)) (Fin.natAdd X.first.n i)
    have e := congrFun proj (Fin.natAdd X.first.n i)
    simp only [Retention.project, Fin.append_right] at e
    exact e
  have small : Tendsto (fun a => ref a - old a) atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro j
    by_cases hj : j ∈ range g.free
    · obtain ⟨i,rfl⟩ := hj
      have near := (drift (Fin.cast hk i)).comp hv.tendsto_atTop
      have eq : ∀ᶠ a in atTop, (ref a - old a) (g.free i) =
          X.anchors.point (v a) (Fin.natAdd X.n (Fin.cast hk i)) -
          X.first.anchors.point (X.first.indexAt X h (v a)) (Fin.natAdd X.first.n i) := by
        filter_upwards [oldEq] with a he
        change ref a (g.free i) - old a (g.free i) = _
        rw [refEq, he i]
        rfl
      have near' : Tendsto (fun a => X.anchors.point (v a) (Fin.natAdd X.n (Fin.cast hk i)) -
          X.first.anchors.point (X.first.indexAt X h (v a)) (Fin.natAdd X.first.n i)) atTop (𝓝 0) := by
        simpa only [Fin.cast_cast, Fin.cast_eq_self, Function.comp_def] using near
      exact near'.congr' (eq.mono fun _ h => h.symm)
    · have eq (a : ℕ) : (ref a - old a) j = 0 := by
        change ref a j - old a j = 0
        exact sub_eq_zero.mpr (added a j hj).symm
      simpa only [eq, Pi.zero_apply] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have fixedRoot (a : ℕ) (j : Fin k) : ref a (H.oldFree j) = old a (H.oldFree j) := by
    have pfree : g.free (X.first.oldFree j) = H.oldFree j := g.oldFree j
    rw [← pfree, refEq, pfree]
    have he : Fin.cast hk (X.first.oldFree j) = X.oldFree j := h.oldFree.choose_spec j
    rw [he]
    exact (X.history.original_free j (v a)).trans
      ((congrArg (fun q => A.point q (Fin.natAdd n j)) (clock a).symm).trans
        (H.original_free j (t a)).symm)
  have near : ∀ᶠ a in atTop, dist (ref a) (old a) < 1 / 2 := by
    have bounded : ∀ᶠ a in atTop, ‖ref a - old a‖ < 1 / 2 := small.norm.eventually
      (gt_mem_nhds (by simp : ‖(0 : Space R.extension.freeCount)‖ < (1 : ℝ) / 2))
    simpa only [dist_eq_norm] using bounded
  refine ⟨1,1/2,le_rfl,by norm_num,?_⟩
  filter_upwards [near, ht.tendsto_atTop.eventually slice,
    (limit.comp hu.tendsto_atTop).eventually (gt_mem_nhds one_pos)] with a close room tiny _ x hx sameFree
  apply room x
  · have hsmall : dist x (ref a) < 1 / 2 := hx.trans_le (by
      rw [pow_one]
      change R.value (u a) < 1 at tiny
      linarith)
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add hsmall close).trans_eq (by norm_num))
  · intro j
    obtain ⟨i,hi⟩ : H.oldFree j ∈ range R.free := by rw [← rangeEq]; exact ⟨X.first.oldFree j,g.oldFree j⟩
    rw [← hi]
    exact (sameFree i).trans (by rw [hi]; exact fixedRoot a j)

/-- The selected primitive relative to the actual starting history.
The newly inserted coordinates and their ordinary rows are placed
on the common clock before retesting the corrected old inputs.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:593–605,636–673`. -/
def PrimitiveReference (R : FloorPlan X) : Prop :=
  let S := R.extension
  ∃ (U : Type) (N d : ℕ) (c : Space N)
    (Z : Fin (d + 1) → RealPacketField U S.signature N c)
    (D : PacketRegimeWitness (Z 0).core) (H : StageHistory source Z D),
    let Y := H.endpoint
    ∃ (g : Retention X.first Y) (s : ℕ → ℕ) (size : N - X.first.n = S.ordinaryCount - X.n),
      g.Primitive s ∧ g.CommonReal ∧ HEq g.node S.oldNode ∧ HEq g.free R.free ∧
      R.primitiveRows (Z 0).core (size ▸ Nat.sub_le N X.first.n) ∧
      ∃ (u v t : ℕ → ℕ), StrictMono u ∧ StrictMono v ∧ StrictMono t ∧
        (∀ a,
          X.index (S.subsequence (u a)) = X.index (v a) ∧
          S.subsequence (u a) = v a ∧
          Y.index (t a) = X.index (v a) ∧
          (∀ j : Fin Y.n, j ∉ range g.ordinary →
            ∀ l : Fin S.ordinaryCount, j.val = l.val →
            Y.field.ordinaryInput (Y.anchors.point (t a)) j = S.flag.ordinary (u a) l) ∧
          ∀ j : Fin S.freeCount, j ∉ range g.free →
            Y.field.freeInput (Y.anchors.point (t a)) j =
              S.flag.sequence.scale (u a) (S.signature.freeNode j)) ∧
        ∀ᶠ a in atTop, ∀ x : Space S.freeCount,
          dist x (Y.field.freeInput (D.point a)) < 1 →
          (∀ j, x (H.oldFree j) = Y.field.freeInput (D.point a) (H.oldFree j)) →
          x ∈ (Z 0).core.freeDomain

/-- The relative primitive test supplies both the corrected tests
and the power room required by the permitted realization. -/
theorem PrimitiveReference.permitted {R : FloorPlan X}
    (h : R.PrimitiveReference) (δ : NumericalWidth) (realizes : R.Realizes (Segment.identity X) δ) :
    R.Permitted (Segment.identity X) [] := by
  obtain ⟨U,N,d,c,Z,D,H,g,s,size,prim,common,node,free,rows,u,v,t,hu,hv,ht,eq,slice⟩ := h
  have same : Matching (E := X) (J := H.endpoint) t v := by
    intro a
    refine ⟨(eq a).2.2.1, fun i => ?_⟩
    exact (H.original_free i (t a)).trans ((congrArg (fun q => A.point q (Fin.natAdd n i))
      (eq a).2.2.1).trans (X.history.original_free i (v a)).symm)
  have corrected := g.correctedInputs_of_commonReal prim common slice
  have room := R.addedRoom_of_primitive_slice H g prim free hu hv ht (fun a => (eq a).2.1)
    (fun a => (eq a).2.2.1) (fun a => (eq a).2.2.2.2) slice realizes.1
  obtain ⟨w,hw,all⟩ := corrected_all corrected (X :: X.path.map Position.before) ht hv same
  refine ⟨U,N,d,c,Z,D,H,g,s,size,prim,node,free,rows,u ∘ w,v ∘ w,t ∘ w,
    hu.comp hw,hv.comp hw,ht.comp hw,(fun _ h => by cases h),?_,correctedAt_of_all all,room.along hw⟩
  intro a
  obtain ⟨time,active,primitive,ordinary,added⟩ := eq (w a)
  exact ⟨time,by rw [Endpoint.indexAt_self_RetestFreeCorrectionCase]; exact active,primitive,ordinary,added⟩

#print axioms addedRoom_of_primitive_slice
#print axioms PrimitiveReference.permitted

end FloorPlan

namespace InductionCases

/-- The remaining library obligation at the actual starting
expression of the reached chart, on the selected extension of its
active reference sequence. -/
def ActiveRelativePrimitive (source : RootCertificate P A) : Prop :=
  ∀ (X : Endpoint source) (δ : NumericalWidth), (activeFloorPlan X δ).PrimitiveReference

theorem insertFloor_of_relativePrimitive (primitive : ActiveRelativePrimitive source) : InsertFloor source := by
  intro _ X δ
  exact ⟨activeFloorPlan X δ, (activeFloorPlan_specs X δ).1,
    (primitive X δ).permitted δ (activeFloorPlan_specs X δ).1⟩

#print axioms insertFloor_of_relativePrimitive

end InductionCases

end Hilbert16.CleanRoom
