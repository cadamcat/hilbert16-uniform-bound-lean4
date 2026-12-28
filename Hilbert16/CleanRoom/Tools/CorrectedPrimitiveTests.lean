import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestCorrectionLift
import Hilbert16.CleanRoom.Calculus.RetestDeterminations
import Hilbert16.CleanRoom.Calculus.RetestFreeCorrectionCase
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CurrentPrimitive
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackPrefix
/-! Lift actual corrected prefix inputs through the primitive
retention. The geometric room and the germ comparison on the
common real chart supply the corrected tests.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:383–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Retention

variable {D J : Endpoint source} (g : Retention D J)

/-- The comparison of the two actual real determinations on the
intersection of their admitted independent inputs. -/
def CommonReal : Prop :=
  ∀ x ∈ J.field.core.realDomain, g.project x ∈ D.field.core.realDomain →
    J.input x = D.input (g.project x) ∧
      (∀ i, J.field.scale x (g.node i) = D.field.scale (g.project x) i) ∧
      ∀ i, (J.slots (g.slot i)).value x = (D.slots i).value (g.project x)

/-- On product domains, a common real comparison is a comparison
box around each actual matched center. The ordinary radius can
be chosen before the centers and their free neighborhoods. -/
theorem boxAt_of_commonReal (common : g.CommonReal) {y : ℕ → Space (J.n + J.k)}
    (inside : ∀ a, y a ∈ J.field.core.realDomain)
    (projected : ∀ a, g.project (y a) ∈ D.field.core.realDomain) : g.BoxAt y := by
  obtain ⟨rJ,hrJ,roomJ⟩ := Metric.mem_nhds_iff.mp
    (J.field.core.ordinaryDomain_open.mem_nhds J.field.core.ordinary_contains)
  obtain ⟨rD,hrD,roomD⟩ := Metric.mem_nhds_iff.mp
    (D.field.core.ordinaryDomain_open.mem_nhds D.field.core.ordinary_contains)
  refine ⟨min rJ rD,lt_min hrJ hrD,Eventually.of_forall fun a => ?_⟩
  have adJ := ((J.field.core.real_domain_product _).mp (inside a)).2
  have adD := ((D.field.core.real_domain_product _).mp (projected a)).2
  obtain ⟨εJ,hεJ,freeJ⟩ := Metric.mem_nhds_iff.mp (J.field.core.freeDomain_open.mem_nhds adJ)
  obtain ⟨εD,hεD,freeD⟩ := Metric.mem_nhds_iff.mp (D.field.core.freeDomain_open.mem_nhds adD)
  refine ⟨min εJ εD,lt_min hεJ hεD,fun x ho hf => ?_⟩
  have hx : x ∈ J.field.core.realDomain := (J.field.core.real_domain_product _).mpr
    ⟨roomJ (mem_ball.mpr (ho.trans_le (min_le_left _ _))),
      freeJ (mem_ball.mpr (hf.trans_le (min_le_left _ _)))⟩
  have pord : dist (D.field.ordinaryInput (g.project x)) D.b ≤ dist (J.field.ordinaryInput x) J.b := by
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro j
    have e := dist_le_pi_dist (J.field.ordinaryInput x) J.b (g.ordinary j)
    rw [g.base j] at e
    simpa only [RealPacketField.ordinaryInput, packetOrdinaryInput, project, Fin.append_left] using e
  have pfree : dist (D.field.freeInput (g.project x)) (D.field.freeInput (g.project (y a))) ≤
      dist (J.field.freeInput x) (J.field.freeInput (y a)) := by
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro j
    simpa only [RealPacketField.freeInput, packetFreeInput, project, Fin.append_right] using
      (dist_le_pi_dist (J.field.freeInput x) (J.field.freeInput (y a)) (g.free j))
  have hy : g.project x ∈ D.field.core.realDomain := (D.field.core.real_domain_product _).mpr
    ⟨roomD (mem_ball.mpr ((pord.trans_lt ho).trans_le (min_le_right _ _))),
      freeD (mem_ball.mpr ((pfree.trans_lt hf).trans_le (min_le_right _ _)))⟩
  exact ⟨hx,hy,common x hx hy⟩

/-- The actual old prefix, pulled to its primitive chart, supplies
corrected inputs on the enlarged primitive chart. The unit slice and
a comparison box at the resulting admitted centers suffice. -/
theorem correctedInputs_of_boxes {E : Endpoint source} (p : Retention E.first J)
    {sub : ℕ → ℕ} (initial : p.Primitive sub)
    (boxes : ∀ (y : ℕ → Space (J.n + J.k)), (∀ a, y a ∈ J.field.core.realDomain) →
      (∀ a, p.project (y a) ∈ E.first.field.core.realDomain) → p.BoxAt y)
    (slice : ∀ᶠ a in atTop, ∀ x : Space J.k,
      dist x (J.field.freeInput (J.anchors.point a)) < 1 →
      (∀ i, x (J.oldFree i) = J.field.freeInput (J.anchors.point a) (J.oldFree i)) →
      x ∈ J.field.core.freeDomain) : p.CorrectedInputsRetested (E := E) := by
  intro u v hu hv matching C start later last
  let w := C.indexAt E later ∘ v
  have hw : StrictMono w := (Endpoint.indexAt_strictMono later).comp hv
  let x := E.first.inputAt C start ∘ C.anchors.point ∘ w
  let q := E.first.indexAt C start ∘ w
  have eqClock (a : ℕ) : E.first.index (q a) = E.index (v a) := by
    change E.first.index (E.first.indexAt C start (C.indexAt E later (v a))) = _
    exact (congrFun start.index_eq (C.indexAt E later (v a))).symm.trans
      (congrFun later.index_eq (v a)).symm
  have tracks := start.tracks_anchors.tendsto_sub E.first.anchors.ordinary_converges
  have delta : Tendsto (fun a => x a - E.first.anchors.point (q a)) atTop (𝓝 0) :=
    tracks.comp hw.tendsto_atTop
  have same := initial.2.2.2.1
  have projected : ∀ᶠ a in atTop, p.project (J.anchors.point (u a)) = E.first.anchors.point (q a) := by
    filter_upwards [hu.tendsto_atTop.eventually same.2.1, hu.tendsto_atTop.eventually same.2.2.1] with a proj index
    have hq : sub (u a) = q a := E.first.history.strict.injective (index.symm.trans ((matching a).1.trans (eqClock a).symm))
    exact proj.trans (congrArg E.first.anchors.point hq)
  let shift := fun a => x a - p.project (J.anchors.point (u a))
  have small : Tendsto shift atTop (𝓝 0) := delta.congr' (projected.mono fun a h => by simp [shift,h])
  let y := fun a => J.anchors.point (u a) + p.liftCorrection (shift a)
  have yp (a : ℕ) : p.project (y a) = x a := by
    rw [show y a = _ from rfl, p.project_add, p.project_liftCorrection]
    simp [shift]
  have yo (a : ℕ) (i : Fin J.n) (fresh : i ∉ range p.ordinary) :
      y a (Fin.castAdd J.k i) = J.anchors.point (u a) (Fin.castAdd J.k i) := by
    simp only [y, Pi.add_apply, p.liftCorrection_addedOrdinary _ fresh, add_zero]
  have yf (a : ℕ) (i : Fin J.k) (fresh : i ∉ range p.free) :
      y a (Fin.natAdd J.n i) = J.anchors.point (u a) (Fin.natAdd J.n i) := by
    simp only [y, Pi.add_apply, p.liftCorrection_addedFree _ fresh, add_zero]
  have fix (a : ℕ) (i : Fin k) : y a (Fin.natAdd J.n (J.oldFree i)) = J.anchors.point (u a) (Fin.natAdd J.n (J.oldFree i)) := by
    have read := congrFun (yp a) (Fin.natAdd E.first.n (E.first.oldFree i))
    simp only [project, Fin.append_right] at read
    rw [p.oldFree] at read
    rw [read]
    change E.first.inputAt C start (C.anchors.point (C.indexAt E later (v a))) (Fin.natAdd E.first.n (E.first.oldFree i)) = _
    rw [start.input_original_free, later.anchor_original_free]
    exact ((matching a).2 i).symm
  have near : Tendsto (fun a => y a - J.anchors.point (u a)) atTop (𝓝 0) := by
    simpa only [y, add_sub_cancel_left] using p.liftCorrection_tendsto small
  have convergence : Tendsto (fun a => J.field.ordinaryInput (y a)) atTop (𝓝 J.b) := by
    apply tendsto_pi_nhds.mpr
    intro j
    have old := (tendsto_pi_nhds.mp J.anchors.ordinary_converges j).comp hu.tendsto_atTop
    have difference := tendsto_pi_nhds.mp near (Fin.castAdd J.k j)
    have h := old.add difference
    simp only [Pi.zero_apply, add_zero] at h
    apply h.congr
    intro a
    change J.anchors.point (u a) (Fin.castAdd J.k j) +
      (y a (Fin.castAdd J.k j) - J.anchors.point (u a) (Fin.castAdd J.k j)) = y a (Fin.castAdd J.k j)
    ring
  have distNear : ∀ᶠ a in atTop, dist (y a) (J.anchors.point (u a)) < 1 := by
    have bound : ∀ᶠ a in atTop, ‖y a - J.anchors.point (u a)‖ < 1 := near.norm.eventually
      (gt_mem_nhds (by simp : ‖(0 : Space (J.n + J.k))‖ < (1 : ℝ)))
    simpa only [dist_eq_norm] using bound
  have inside : ∀ᶠ a in atTop, y a ∈ J.field.core.realDomain := by
    filter_upwards [hu.tendsto_atTop.eventually slice, distNear,
      convergence.eventually (J.field.core.ordinaryDomain_open.mem_nhds J.field.core.ordinary_contains)] with a room close ord
    apply (J.field.core.real_domain_product _).mpr
    refine ⟨ord, room _ ?_ (fix a)⟩
    apply (dist_pi_lt_iff one_pos).mpr
    intro i
    exact (dist_le_pi_dist (y a) (J.anchors.point (u a)) (Fin.natAdd J.n i)).trans_lt close
  obtain ⟨N,tail⟩ := eventually_atTop.mp (inside.and distNear)
  let t (a : ℕ) := a + N
  have ht : StrictMono t := fun _ _ h => Nat.add_lt_add_right h _
  have late (a : ℕ) : N ≤ t a := Nat.le_add_left _ _
  obtain ⟨s,hs,regime⟩ := regimeAt_of_free_near (reindex J.anchors (u ∘ t) (hu.comp ht)) J.field.core (y ∘ t)
    (fun a => (tail _ (late a)).1) (convergence.comp ht.tendsto_atTop) (E := 1) (fun a i => by
      change |y (t a) (Fin.natAdd J.n i) - J.anchors.point (u (t a)) (Fin.natAdd J.n i)| ≤ 1
      rw [← Real.dist_eq]
      exact ((dist_le_pi_dist (y (t a)) (J.anchors.point (u (t a))) (Fin.natAdd J.n i)).trans_lt (tail _ (late a)).2).le)
  let z := t ∘ s
  refine ⟨z,y ∘ z,ht.comp hs,fun a => yp (z a),fun a i h => yo (z a) i h,
    fun a i h => yf (z a) i h,regime,?_⟩
  apply boxes
  · intro a
    obtain ⟨B,hB⟩ := regime
    exact (congrFun hB a) ▸ B.admissible a
  · intro a
    change p.project (y (z a)) ∈ _
    rw [yp]
    exact start.inside _ (C.anchors.admissible (w (z a)))

/-- The actual old prefix, pulled to its primitive chart, supplies
corrected inputs on the enlarged primitive chart. A unit slice
and comparison on the common admitted inputs suffice. -/
theorem correctedInputs_of_commonReal {E : Endpoint source} (p : Retention E.first J)
    {sub : ℕ → ℕ} (initial : p.Primitive sub) (common : p.CommonReal)
    (slice : ∀ᶠ a in atTop, ∀ x : Space J.k,
      dist x (J.field.freeInput (J.anchors.point a)) < 1 →
      (∀ i, x (J.oldFree i) = J.field.freeInput (J.anchors.point a) (J.oldFree i)) →
      x ∈ J.field.core.freeDomain) : p.CorrectedInputsRetested (E := E) := by
  exact p.correctedInputs_of_boxes initial (fun _ inside projected => p.boxAt_of_commonReal common inside projected) slice

end Retention

#print axioms Retention.boxAt_of_commonReal
#print axioms Retention.correctedInputs_of_boxes
#print axioms Retention.correctedInputs_of_commonReal

end Hilbert16.CleanRoom
