import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.PhysicalMatchedParent
import Hilbert16.CleanRoom.Tools.PhysicalTransverseReference
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRegimeMaps
import Hilbert16.CleanRoom.TrackedRegime
/-! # The common physical and refined reference regimes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {W U Z I E : Endpoint source} (S : Segment Z I E) (hits : S.Hits)
  (old : W.Earlier Z) (new : U.Earlier I) (q : Retention W U)
  {sub : ℕ → ℕ} (strict : StrictMono sub)
  (clock : ∀ᶠ i in atTop, sub (U.indexAt I new i) = W.indexAt Z old (S.clock i))
  (map : S.retention.AlongFree (fun x => q.project (U.inputAt I new x) = W.inputAt Z old (S.retention.project x)))
  (j : Fin W.n) (zero : U.b (q.ordinary j) = 0)
  (x : ℕ → Space (W.n+W.k)) (w : ℕ → ℝ) (small : Tendsto w atTop (𝓝 0))
  (track : Tracks W.anchors.point W.b x (W.indexAt Z old))
  (physical : ∀ i, x i (Fin.castAdd W.k j) = w i)
  (unchanged : ∀ i l, l ≠ Fin.castAdd W.k j → x i l = W.inputAt Z old (Z.anchors.point i) l)
  (admitted : ∀ᶠ i in atTop, x i ∈ W.field.core.realDomain)

include hits old strict clock map zero small track physical unchanged admitted

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restore the actual physical transverse value on the corresponding
earlier refined ambient chart. The projected new reference is exactly
the old physical point, and the original free inputs stay fixed in both
charts. Both resulting regimes can be selected on one physical clock. -/
theorem paired_physical_regimes (basePick : ℕ → ℕ) (hbase : StrictMono basePick) :
    let h := new.trans S.earlier
    let t := U.indexAt E h
    let y a := Function.update (U.inputAt E h (E.anchors.point a)) (Fin.castAdd U.k (q.ordinary j)) (w (S.index a))
    ∃ v : ℕ → ℕ, StrictMono v ∧ (∃ extra : ℕ → ℕ, StrictMono extra ∧ v = basePick ∘ extra) ∧
      Tracks W.anchors.point W.b (x ∘ S.index ∘ v) (sub ∘ (t ∘ v)) ∧
      Tracks U.anchors.point U.b (y ∘ v) (t ∘ v) ∧
      RegimeAt W.field.core (x ∘ S.index ∘ v) ∧ RegimeAt U.field.core (y ∘ v) ∧
      (∀ a i, x (S.index (v a)) (Fin.natAdd W.n (W.oldFree i)) =
        W.anchors.point (sub (t (v a))) (Fin.natAdd W.n (W.oldFree i))) ∧
      (∀ a i, y (v a) (Fin.natAdd U.n (U.oldFree i)) =
        U.anchors.point (t (v a)) (Fin.natAdd U.n (U.oldFree i))) ∧
      (∀ a, q.project (y (v a)) = x (S.index (v a))) := by
  dsimp only
  let h := new.trans S.earlier
  let t := U.indexAt E h
  let y a := Function.update (U.inputAt E h (E.anchors.point a)) (Fin.castAdd U.k (q.ordinary j)) (w (S.index a))
  have readClock : (W.indexAt Z old ∘ S.index) =ᶠ[atTop] (sub ∘ t) := by
    filter_upwards [(Endpoint.indexAt_strictMono S.earlier).tendsto_atTop.eventually clock] with a ha
    change W.indexAt Z old (S.clock (I.indexAt E S.earlier a)) = sub (U.indexAt E h a)
    rw [Endpoint.indexAt_trans new S.earlier]
    exact ha.symm
  have trOld : Tracks W.anchors.point W.b (x ∘ S.index) (sub ∘ t) :=
    (track.selected hits.strict).change_clock readClock
  have ⟨trNew,insideNew,fixedNew⟩ := h.transverse_reference (q.ordinary j) zero (w ∘ S.index)
    (small.comp hits.strict.tendsto_atTop)
  have oldFixed : ∀ᶠ a in atTop, ∀ i, x (S.index a) (Fin.natAdd W.n (W.oldFree i)) =
      W.anchors.point (sub (t a)) (Fin.natAdd W.n (W.oldFree i)) := by
    filter_upwards [readClock] with a ha i
    change W.indexAt Z old (S.index a) = sub (t a) at ha
    have ne : Fin.natAdd W.n (W.oldFree i) ≠ Fin.castAdd W.k j := by
      intro eq
      have r := congrArg Fin.val eq
      simp only [Fin.val_natAdd,Fin.val_castAdd] at r
      have := j.isLt
      omega
    rw [unchanged _ _ ne,old.transported_fixed,ha]
  have equal : ∀ᶠ a in atTop, q.project (y a) = x (S.index a) := by
    have comparison := map.on_earlier S.earlier E.anchors
    filter_upwards [comparison] with a ha
    have hit := hits.exact_hit a
    change S.retention.project (I.inputAt E S.earlier (E.anchors.point a)) = Z.anchors.point (S.index a) at hit
    have free : S.retention.FreeAdmitted (I.inputAt E S.earlier (E.anchors.point a)) := by
      unfold Retention.FreeAdmitted
      rw [hit]
      exact ((Z.field.core.real_domain_product _).mp (Z.anchors.admissible _)).2
    have ancestry := (ha free).self_of_nhds
    have input : q.project (U.inputAt E h (E.anchors.point a)) = W.inputAt Z old (Z.anchors.point (S.index a)) := by
      rw [Endpoint.inputAt_trans new S.earlier,Function.comp_apply,ancestry,hit]
    have pos : q.position (Fin.castAdd W.k j) = Fin.castAdd U.k (q.ordinary j) := by
      simp only [Retention.position,Fin.addCases_left]
    change q.project (Function.update (U.inputAt E h (E.anchors.point a)) (Fin.castAdd U.k (q.ordinary j)) (w (S.index a))) = _
    rw [← pos,q.project_update,input]
    funext l
    by_cases same : l = Fin.castAdd W.k j
    · subst l
      rw [Function.update_self,physical]
    · rw [Function.update_of_ne same,unchanged _ _ same]
  have insideOld := hits.strict.tendsto_atTop.eventually admitted
  have ht := Endpoint.indexAt_strictMono h
  obtain ⟨v,hv,newReg,keep⟩ := (trNew.selected hbase).select_on_clock (ht.comp hbase)
    (hbase.tendsto_atTop.eventually insideNew) (hbase.tendsto_atTop.eventually (oldFixed.and equal))
  have hv' := hbase.comp hv
  obtain ⟨r,hr,oldReg,_⟩ := (trOld.selected hv').select_on_clock (strict.comp (ht.comp hv'))
    (hv'.tendsto_atTop.eventually insideOld) (Eventually.of_forall fun _ => True.intro)
  obtain ⟨B,hB⟩ := newReg
  refine ⟨basePick ∘ v ∘ r,hv'.comp hr,⟨v ∘ r,hv.comp hr,rfl⟩,
    trOld.selected (hv'.comp hr),trNew.selected (hv'.comp hr),
    oldReg,⟨reindex B r hr,congrArg (· ∘ r) hB⟩,fun a => (keep (r a)).1,fun a => fixedNew (basePick (v (r a))),
    fun a => (keep (r a)).2⟩

#print axioms paired_physical_regimes

end Hilbert16.CleanRoom.Segment
