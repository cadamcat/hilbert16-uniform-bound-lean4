import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Calculus.RetestFiniteRecipe
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.SectionRoom
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.Tools.CompletedPrimitiveReceipt
import Hilbert16.CleanRoom.Tools.FullReferenceReceipt
import Hilbert16.CleanRoom.Tools.MatchedFloorRestriction
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The completed retest on the originally permitted extension

The permitted reference witness gives both the corrected primitive
and a power room at the completed old inputs. Retest the completed
ordinary list directly on that witness, keeping its added references
and the original numerical floor. Source: `04-calculus.tex:1107–1137`,
`05-elimination.tex:636–649,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I W : Endpoint source}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected completed retest has the original primitive and
added reference inputs, on the matched clock and with its numerical
power room there. No separate floor realization is needed. -/
theorem completed_reference_retest_with_free (R : FloorPlan I) (B : Segment X I W)
    (fixed : ∀ᶠ a in atTop, ∀ j : Fin W.k,
      W.field.freeInput (W.anchors.point a) j =
        I.field.freeInput (I.anchors.point (I.indexAt W B.earlier a)) (Fin.cast B.sameFree.symm j))
    (lim : Tendsto R.value atTop (𝓝 0)) (permitted : R.Permitted B [])
    (replay : ∀ (J : Endpoint source) (g : Retention W.first J), RetestAlong W J g) :
    ∃ (a v : ℕ → ℕ) (ha : StrictMono a), StrictMono v ∧
      let S := R.restrictPlan a ha
      ∃ (U : Type) (N d : ℕ) (c : Space N)
        (Z : Fin (d+1) → RealPacketField U S.extension.signature N c)
        (D : PacketRegimeWitness (Z 0).core) (H : StageHistory source Z D)
        (g : Retention W.first H.endpoint) (s : ℕ → ℕ) (size : N-W.first.n = S.extension.ordinaryCount-I.n),
        g.Primitive s ∧ HEq g.node S.extension.oldNode ∧ HEq g.free S.free ∧
        S.primitiveRows (Z 0).core (size ▸ Nat.sub_le N W.first.n) ∧
        ∃ (t : ℕ → ℕ), StrictMono t ∧
          (∀ q, S.extension.subsequence q = I.indexAt W B.earlier (v q) ∧ H.endpoint.index (t q) = W.index (v q) ∧
            (∀ j : Fin N, j ∉ range g.ordinary → ∀ l : Fin S.extension.ordinaryCount, j.val = l.val →
              H.endpoint.field.ordinaryInput (H.endpoint.anchors.point (t q)) j = S.extension.flag.ordinary q l) ∧
            ∀ j : Fin S.extension.freeCount, j ∉ range g.free →
              H.endpoint.field.freeInput (H.endpoint.anchors.point (t q)) j = S.extension.flag.sequence.scale q (S.extension.signature.freeNode j)) ∧
          Reached source fun K => K.first = H.endpoint ∧
            ∃ (p : Retention W K) (anchors w : ℕ → ℕ), StrictMono w ∧ p.sameInsertion g ∧ p.chronological anchors ∧
              p.KeepsAddedAt H.endpoint (t ∘ w) ∧
              (∃ pw : ℕ, 1 ≤ pw ∧ RoomIn K.anchors.point (S.value ∘ w) pw
                (frozenSlice p.free K.anchors.point) K.field.core.realDomain) := by
  obtain ⟨a,v,ha,hv,receipt⟩ := R.select_full_reference B permitted
  let S := R.restrictPlan a ha
  obtain ⟨U,N,d,c,Z,D,H,g,s,size,prim,node,free,rows,t,ht,points,corrected,slice⟩ := receipt
  let e : ℕ → ℕ := W.index ∘ v
  have he : StrictMono e := W.history.strict.comp hv
  obtain ⟨r,rpos,rlim,width⟩ := width_on_clock e he S.value S.positive
    ((lim.comp ha.tendsto_atTop).congr fun q => (restrictPlan_value R a ha q).symm)
  have oldFree : ∀ᶠ q in atTop, ∀ j : Fin W.k,
      W.field.freeInput (W.anchors.point (v q)) j = S.extension.flag.sequence.scale q (S.extension.signature.freeNode (S.free (Fin.cast B.sameFree.symm j))) := by
    filter_upwards [hv.tendsto_atTop.eventually fixed] with q fixedq j
    rw [S.old_free,(points q).2.1]
    exact fixedq j
  obtain ⟨_,reached⟩ := replay H.endpoint g s t v prim ht hv (fun q => (points q).2.2.1) corrected r rpos rlim (by
    obtain ⟨pw,C,hpw,hC,room⟩ := slice
    refine ⟨C,hC,pw,hpw,?_⟩
    filter_upwards [room,oldFree] with q allowed oldFreeq x fixed near
    have tick : r (H.endpoint.index (t q)) = S.value q := by rw [(points q).2.2.1]; exact width q
    rw [tick] at near
    have radius : 0 < C * S.value q ^ pw := mul_pos hC (pow_pos (S.positive _) _)
    have oldValue (i : Fin W.first.k) : x (g.free i) = S.extension.flag.sequence.scale q (S.extension.signature.freeNode (g.free i)) := by
      let l : Fin W.k := Fin.cast W.first_k i
      let j : Fin I.k := Fin.cast B.sameFree.symm l
      have ij : W.first.k = I.k := W.first_k.trans B.sameFree.symm
      have place : g.free i = S.free j := heq_apply ij free i j rfl
      rw [fixed i l rfl,oldFreeq l,place]
    refine allowed x ((dist_pi_lt_iff radius).mpr fun i => ?_) fun j => ?_
    · by_cases mem : i ∈ range g.free
      · obtain ⟨l,rfl⟩ := mem
        rw [Real.dist_eq,oldValue]
        change |S.extension.flag.sequence.scale q (S.extension.signature.freeNode (g.free l)) -
          S.extension.flag.sequence.scale q (S.extension.signature.freeNode (g.free l))| < C*S.value q^pw
        rwa [sub_self,abs_zero]
      · have h := near i mem
        rw [(points q).2.2.2.2 i mem] at h
        rwa [Real.dist_eq]
    · have ij : W.first.k = I.k := W.first_k.trans B.sameFree.symm
      let i := Fin.cast ij.symm j
      have place : g.free i = S.free j := heq_apply ij free i j rfl
      rw [← place]
      exact oldValue i)
  refine ⟨a,v,ha,hv,U,N,d,c,Z,D,H,g,s,size,prim,node,free,rows,t,ht,?_,?_⟩
  · intro q
    exact (points q).2
  apply Reached.elim reached
  intro K hK
  obtain ⟨first,p,anchors,w,hw,ins,chron,added,ball⟩ := hK
  obtain ⟨C,hC,pw,hpw,room⟩ := ball
  have unit : ∀ᶠ q in atTop, 0 ≤ (S.value ∘ w) q ∧ (S.value ∘ w) q ≤ 1 := by
    have dec : Tendsto (S.value ∘ w) atTop (𝓝 0) :=
      ((lim.comp ha.tendsto_atTop).congr (fun q => (restrictPlan_value R a ha q).symm)).comp hw.tendsto_atTop
    filter_upwards [dec.eventually (gt_mem_nhds zero_lt_one)] with q small
    exact ⟨(S.positive _).le,small.le⟩
  have ball' : ∀ᶠ q in atTop, ∀ x : Space K.k,
      dist x (K.field.freeInput (K.anchors.point q)) < C * (S.value ∘ w) q ^ pw →
      (∀ i, x (p.free i) = K.field.freeInput (K.anchors.point q) (p.free i)) → x ∈ K.field.core.freeDomain := by
    filter_upwards [room] with q inside x close fixed
    apply inside x ?_ fixed
    rw [(added q).1]
    change dist x (K.field.freeInput (K.anchors.point q)) < C * r (H.endpoint.index (t (w q))) ^ pw
    rw [(points (w q)).2.2.1]
    change dist x (K.field.freeInput (K.anchors.point q)) < C * r (e (w q)) ^ pw
    rw [width]
    exact close
  have freeMap (x y : Space (K.n+K.k)) : dist (K.field.freeInput x) (K.field.freeInput y) ≤ dist x y := by
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro j
    exact dist_le_pi_dist x y (Fin.natAdd K.n j)
  obtain ⟨c,hc,ordinary⟩ := RoomIn.of_lipschitz_open (a := K.anchors.point) (pw := pw)
    (slice := frozenSlice p.free K.anchors.point)
    (fun z : Space (K.n+K.k) => fun j : Fin K.n => z (Fin.castAdd K.k j))
    (fun z y => (dist_pi_le_iff dist_nonneg).2 fun j => dist_le_pi_dist z y _)
    K.field.core.ordinaryDomain_open K.field.core.ordinary_contains K.anchors.ordinary_converges
    (ρ := S.value ∘ w) unit
  have powerRoom : RoomIn K.anchors.point (S.value ∘ w) pw (frozenSlice p.free K.anchors.point) K.field.core.realDomain := by
    refine ⟨min c C,lt_min hc hC,?_⟩
    filter_upwards [ordinary,ball',unit] with q ord fr un x hx
    refine (K.field.core.real_domain_product _).mpr ⟨ord (mem_region_of_le (pow_nonneg un.1 _) (min_le_left _ _) hx),?_⟩
    apply fr (K.field.freeInput x) ?_ (fun i => hx.2 i)
    exact (freeMap x (K.anchors.point q)).trans_lt
      ((Metric.mem_ball.mp hx.1).trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg un.1 _)))
  apply K.reached
  exact ⟨first,p,anchors,w,hw,ins,chron,added,pw,hpw,powerRoom⟩

/-- At the selected reference records of a retested center, the
next primitive retest keeps the existing free inputs and the added
reference inputs on the same completed clock. -/
theorem completed_reference_retest_of_aligned (R : FloorPlan I) (B : Segment X I W)
    (aligned : B.ReferenceAligned)
    (lim : Tendsto R.value atTop (𝓝 0)) (permitted : R.Permitted B [])
    (replay : ∀ (J : Endpoint source) (g : Retention W.first J), RetestAlong W J g) :
    ∃ (a v : ℕ → ℕ) (ha : StrictMono a), StrictMono v ∧
      let S := R.restrictPlan a ha
      ∃ (U : Type) (N d : ℕ) (c : Space N)
        (Z : Fin (d+1) → RealPacketField U S.extension.signature N c)
        (D : PacketRegimeWitness (Z 0).core) (H : StageHistory source Z D)
        (g : Retention W.first H.endpoint) (s : ℕ → ℕ) (size : N-W.first.n = S.extension.ordinaryCount-I.n),
        g.Primitive s ∧ HEq g.node S.extension.oldNode ∧ HEq g.free S.free ∧
        S.primitiveRows (Z 0).core (size ▸ Nat.sub_le N W.first.n) ∧
        ∃ (t : ℕ → ℕ), StrictMono t ∧
          (∀ q, S.extension.subsequence q = I.indexAt W B.earlier (v q) ∧ H.endpoint.index (t q) = W.index (v q) ∧
            (∀ j : Fin N, j ∉ range g.ordinary → ∀ l : Fin S.extension.ordinaryCount, j.val = l.val →
              H.endpoint.field.ordinaryInput (H.endpoint.anchors.point (t q)) j = S.extension.flag.ordinary q l) ∧
            ∀ j : Fin S.extension.freeCount, j ∉ range g.free →
              H.endpoint.field.freeInput (H.endpoint.anchors.point (t q)) j = S.extension.flag.sequence.scale q (S.extension.signature.freeNode j)) ∧
          Reached source fun K => K.first = H.endpoint ∧
            ∃ (p : Retention W K) (anchors w : ℕ → ℕ), StrictMono w ∧ p.sameInsertion g ∧ p.chronological anchors ∧
              p.KeepsAddedAt H.endpoint (t ∘ w) ∧
              (∃ pw : ℕ, 1 ≤ pw ∧ RoomIn K.anchors.point (S.value ∘ w) pw
                (frozenSlice p.free K.anchors.point) K.field.core.realDomain) := by
  refine R.completed_reference_retest_with_free B ?_ lim permitted replay
  filter_upwards [aligned] with a fixed j
  change W.anchors.point a (Fin.natAdd W.n j) =
    I.anchors.point (I.indexAt W B.earlier a) (Fin.natAdd I.n (Fin.cast B.sameFree.symm j))
  rw [← fixed, B.earlier.read_free B.sameFree, Fin.cast_cast, Fin.cast_eq_self]

/-- The plain block reads its earlier free anchors from its exact hits. -/
theorem completed_reference_retest (R : FloorPlan X) (B : Segment X X W) (plain : B.Plain) (hits : B.Hits)
    (lim : Tendsto R.value atTop (𝓝 0)) (permitted : R.Permitted B [])
    (replay : ∀ (J : Endpoint source) (g : Retention W.first J), RetestAlong W J g) :
    ∃ (a v : ℕ → ℕ) (ha : StrictMono a), StrictMono v ∧
      let S := R.restrictPlan a ha
      ∃ (U : Type) (N d : ℕ) (c : Space N)
        (Z : Fin (d+1) → RealPacketField U S.extension.signature N c)
        (D : PacketRegimeWitness (Z 0).core) (H : StageHistory source Z D)
        (g : Retention W.first H.endpoint) (s : ℕ → ℕ) (size : N-W.first.n = S.extension.ordinaryCount-X.n),
        g.Primitive s ∧ HEq g.node S.extension.oldNode ∧ HEq g.free S.free ∧
        S.primitiveRows (Z 0).core (size ▸ Nat.sub_le N W.first.n) ∧
        ∃ (t : ℕ → ℕ), StrictMono t ∧
          (∀ q, S.extension.subsequence q = B.index (v q) ∧ H.endpoint.index (t q) = W.index (v q) ∧
            (∀ j : Fin N, j ∉ range g.ordinary → ∀ l : Fin S.extension.ordinaryCount, j.val = l.val →
              H.endpoint.field.ordinaryInput (H.endpoint.anchors.point (t q)) j = S.extension.flag.ordinary q l) ∧
            ∀ j : Fin S.extension.freeCount, j ∉ range g.free →
              H.endpoint.field.freeInput (H.endpoint.anchors.point (t q)) j = S.extension.flag.sequence.scale q (S.extension.signature.freeNode j)) ∧
          Reached source fun K => K.first = H.endpoint ∧
            ∃ (p : Retention W K) (anchors w : ℕ → ℕ), StrictMono w ∧ p.sameInsertion g ∧ p.chronological anchors ∧
              p.KeepsAddedAt H.endpoint (t ∘ w) ∧
              (∃ pw : ℕ, 1 ≤ pw ∧ RoomIn K.anchors.point (S.value ∘ w) pw
                (frozenSlice p.free K.anchors.point) K.field.core.realDomain) := by
  have fixed : ∀ᶠ a in atTop, ∀ j : Fin W.k,
      W.field.freeInput (W.anchors.point a) j =
        X.field.freeInput (X.anchors.point (X.indexAt W B.earlier a)) (Fin.cast B.sameFree.symm j) := by
    refine Eventually.of_forall fun a j => ?_
    have read := hits.explicit (W.anchors.point a) (W.anchors.admissible _) (Fin.cast B.sameFree.symm j)
    simpa only [hits.exact_hit,plain.oldFree,plain.index,Fin.cast_cast,Fin.cast_eq_self] using read.symm
  simpa only [plain.index] using R.completed_reference_retest_with_free B fixed lim permitted replay

#print axioms completed_reference_retest_with_free
#print axioms completed_reference_retest_of_aligned
#print axioms completed_reference_retest

end Hilbert16.CleanRoom.FloorPlan
