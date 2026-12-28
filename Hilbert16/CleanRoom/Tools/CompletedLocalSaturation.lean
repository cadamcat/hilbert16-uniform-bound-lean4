import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.CompletedPrimitiveEligibility
import Hilbert16.CleanRoom.Tools.CompletedReferenceSaturation
import Hilbert16.CleanRoom.Tools.CompletedRowNeighborhood
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # A numerical completed saturation on an open chart of its retained rows -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

namespace FlagSaturation

variable {m n k : ℕ} {F : FlagSignature m k} {O : OrdinaryFlag F n}

/-- The selected flag, all its ordinary inputs and prescribed
backgrounds are unaffected by restricting its open analytic chart. -/
def restrictChart (S : FlagSaturation O) (U : Set (Space (S.ordinaryCount+S.scaleCount)))
    (op : IsOpen U) (sub : U ⊆ S.flag.chart)
    (keep : ∀ a, Fin.append (S.flag.ordinary a) (S.flag.sequence.scale a) ∈ U) : FlagSaturation O where
  scaleCount := S.scaleCount
  freeCount := S.freeCount
  ordinaryCount := S.ordinaryCount
  signature := S.signature
  flag := { S.flag with
    chart := U
    chart_open := op
    selected_inside := keep
    background_analytic := fun i => (S.flag.background_analytic i).mono sub }
  subsequence := S.subsequence
  strictMono := S.strictMono
  oldNode := S.oldNode
  old_scale := S.old_scale
  old_dependent := S.old_dependent
  old_background := S.old_background
  old_coefficient := S.old_coefficient
  no_new_old_terms := S.no_new_old_terms
  saturated := S.saturated
  retainedOrdinary := S.retainedOrdinary
  retained_values := S.retained_values

end FlagSaturation

namespace Segment

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- If the added rows of a retested history are functions of its
passive block along every admitted regime, then the numerical flag
of its completed references is eligible on a suitable open chart.
The entire reference tuple and old physical hit clock are retained. -/
theorem completed_local_saturation (B : Segment X I E) (hits : B.Hits)
    {t : ℕ → ℕ} (ht : StrictMono t) (W : PacketRegimeWitness I.field.core)
    (points : W.point = B.atStart ∘ E.anchors.point ∘ t) (pass : B.retention.Passive)
    (rows : ∀ i, i ∉ range B.retention.node → i ∉ range I.F.freeNode →
      ∃ f : Space (I.n-X.n) → ℝ, AnalyticAt ℝ f 0 ∧ RowAlong I.field.core (I.n-X.n) f i) :
    ∃ (v : ℕ → ℕ) (hv : StrictMono v),
      ∃ (W' : PacketRegimeWitness I.field.core)
        (points' : W'.point = B.atStart ∘ E.anchors.point ∘ (t ∘ v)),
        W'.point = W.point ∘ v ∧
        let S := B.completedSaturation hits (ht.comp hv) W' points'
        ∃ (U : Set (Space (I.n+I.m))) (op : IsOpen U) (sub : U ⊆ S.flag.chart)
          (keep : ∀ a, Fin.append (S.flag.ordinary a) (S.flag.sequence.scale a) ∈ U),
          FloorPlan.eligible (FlagSaturation.restrictChart S U op sub keep) B.retention.free := by
  classical
  let e := I.n-X.n
  let π := coordinateSelector (𝕜 := ℝ) (Fin.castLE (Nat.sub_le I.n X.n))
  have allRows (i : Fin I.m) : ∃ f : Space e → ℝ, AnalyticAt ℝ f 0 ∧
      ∀ V : PacketRegimeWitness I.field.core, ∀ᶠ a in atTop,
        i ∉ range B.retention.node → i ∉ range I.F.freeNode →
        I.field.core.realBackgroundFunction (V.point a) i = f (π (I.field.ordinaryInput (V.point a))) := by
    by_cases kept : i ∈ range B.retention.node
    · exact ⟨fun _ => 0,analyticAt_const,fun _ => Eventually.of_forall fun _ h _ => (h kept).elim⟩
    by_cases free : i ∈ range I.F.freeNode
    · exact ⟨fun _ => 0,analyticAt_const,fun _ => Eventually.of_forall fun _ _ h => (h free).elim⟩
    obtain ⟨f,an,row⟩ := rows i kept free
    exact ⟨f,an,fun V => (row.choose_spec V).mono fun _ h _ _ => h⟩
  choose f an equal using allRows
  let p (x : Space (I.n+I.k)) := ∀ i, i ∉ range B.retention.node → i ∉ range I.F.freeNode →
    I.field.core.realBackgroundFunction x i = f i (π (I.field.ordinaryInput x))
  have eventual (V : PacketRegimeWitness I.field.core) : ∀ᶠ a in atTop, p (V.point a) :=
    eventually_all.mpr fun i => equal i V
  obtain ⟨L,late⟩ := eventually_atTop.mp (PacketRegimeWitness.eventually_interior_of_regimes W p eventual)
  let v (a : ℕ) := a+L
  have hv : StrictMono v := fun _ _ h => Nat.add_lt_add_right h _
  let W' := reindex W v hv
  have points' : W'.point = B.atStart ∘ E.anchors.point ∘ (t ∘ v) := congrArg (· ∘ v) points
  let S := B.completedSaturation hits (ht.comp hv) W' points'
  let D := interior {x | x ∈ I.field.core.realDomain ∧ p x}
  let U := (packetFlagProjection I.F I.n) ⁻¹' D
  have op : IsOpen U := isOpen_interior.preimage (packetFlagProjection I.F I.n).continuous
  have sub : U ⊆ S.flag.chart := fun x hx => (interior_subset hx).1
  have keep (a : ℕ) : Fin.append (S.flag.ordinary a) (S.flag.sequence.scale a) ∈ U := by
    change packetFlagProjection I.F I.n
      (Fin.append (fun j => W'.point a (Fin.castAdd I.k j)) (W'.flag.scale a)) ∈ D
    rw [packetFlagProjection_anchor I.field.core W' a]
    exact late (v a) (Nat.le_add_left _ _)
  let S' := FlagSaturation.restrictChart S U op sub keep
  have newRows : FloorPlan.Rows S' (fun _ _ => True) := by
    intro i fresh dep
    refine ⟨f i,an i,Eventually.of_forall fun u z hz => ?_,trivial⟩
    have read := (interior_subset hz).2 i fresh dep
    change I.field.core.realBackgroundFunction (packetFlagProjection I.F I.n (Fin.append u z)) i = _
    rw [read,packetFlagProjection_append]
    have ord : I.field.ordinaryInput (Fin.append u (fun j => z (I.F.freeNode j))) = u :=
      funext fun j => Fin.append_left _ _ _
    rw [ord]
    rfl
  have zero : FloorPlan.additions S' S'.flag.ordinaryLimit = 0 := by
    funext j
    change I.b (Fin.castLE (Nat.sub_le I.n X.n) j) = 0
    apply pass.2
    rintro ⟨i,eq⟩
    have val := congrArg Fin.val eq
    rw [pass.1 i,Fin.val_castLE] at val
    exact (Nat.not_le_of_lt j.isLt) (by omega)
  have eligible : FloorPlan.eligible S' B.retention.free :=
    ⟨B.retention.freeNode,newRows.ordinary_backgrounds zero,pass.1,pass.2,newRows⟩
  exact ⟨v,hv,W',points',rfl,U,op,sub,keep,eligible⟩

#print axioms completed_local_saturation

end Segment
end Hilbert16.CleanRoom
