import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RowGerm
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.CompletedPrimitiveStart
import Hilbert16.CleanRoom.Tools.CompletedReferenceSaturation
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Eligibility of the same inserted row functions at completed references -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

namespace FloorPlan

variable {m n k : ℕ} {F : FlagSignature m k} {O : OrdinaryFlag F n}
  {S : FlagSaturation O}

set_option maxHeartbeats 6000000 in
/-- The individual ordinary row germs admit one common open ordinary
neighborhood. -/
theorem Rows.ordinary_backgrounds (rows : Rows S (fun _ _ => True))
    (zero : additions S S.flag.ordinaryLimit = 0) : S.OrdinaryAddedBackgrounds := by
  classical
  have localRows (i : Fin S.scaleCount) : ∃ g : Space S.ordinaryCount → ℝ,
      AnalyticAt ℝ g S.flag.ordinaryLimit ∧ ∀ᶠ u in 𝓝 S.flag.ordinaryLimit,
        i ∉ range S.oldNode → i ∉ range S.signature.freeNode →
        ∀ z, Fin.append u z ∈ S.flag.chart → S.flag.backgroundValue i (Fin.append u z) = g u := by
    by_cases fresh : i ∈ range S.oldNode
    · exact ⟨fun _ => 0,analyticAt_const,Eventually.of_forall fun _ h _ _ _ => (h fresh).elim⟩
    by_cases dep : i ∈ range S.signature.freeNode
    · exact ⟨fun _ => 0,analyticAt_const,Eventually.of_forall fun _ _ h _ _ => (h dep).elim⟩
    obtain ⟨f,an,eq,_⟩ := rows i fresh dep
    have gAn : AnalyticAt ℝ (f ∘ additions S) S.flag.ordinaryLimit :=
      (show AnalyticAt ℝ f (additions S S.flag.ordinaryLimit) by rw [zero]; exact an).comp
        ((additions S).analyticAt _)
    exact ⟨f ∘ additions S,gAn,eq.mono fun _ h _ _ => h⟩
  choose g an eq using localRows
  have all : ∀ᶠ u in 𝓝 S.flag.ordinaryLimit, ∀ i, AnalyticAt ℝ (g i) u ∧
      (i ∉ range S.oldNode → i ∉ range S.signature.freeNode →
       ∀ z, Fin.append u z ∈ S.flag.chart → S.flag.backgroundValue i (Fin.append u z) = g i u) :=
    eventually_all.mpr fun i => (an i).eventually_analyticAt.and (eq i)
  obtain ⟨U,good,openU,base⟩ := mem_nhds_iff.mp all
  refine ⟨U,openU,base,fun i fresh dep => ⟨g i,fun u hu => (good hu i).1,?_⟩⟩
  intro x hx hu
  have e := (good hu i).2 fresh dep (packetFreeInput x)
  have joined : Fin.append (fun j : Fin S.ordinaryCount => x (Fin.castAdd S.scaleCount j))
      (packetFreeInput (n := S.ordinaryCount) (k := S.scaleCount) x) = x := Fin.append_castAdd_natAdd
  rw [joined] at e
  exact e hx

#print axioms Rows.ordinary_backgrounds

end FloorPlan

namespace Segment

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The current numerical completed saturation inherits its
centered passive ordinary block and the retained free-node placement.
The remaining eligibility test is precisely the analytic dependence
of added rows on that block. -/
theorem completedSaturation_eligible (B : Segment X I E) (hits : B.Hits)
    {t : ℕ → ℕ} (ht : StrictMono t) (W : PacketRegimeWitness I.field.core)
    (points : W.point = B.atStart ∘ E.anchors.point ∘ t) (pass : B.retention.Passive)
    (rows : FloorPlan.Rows (B.completedSaturation hits ht W points) (fun _ _ => True)) :
    FloorPlan.eligible (B.completedSaturation hits ht W points) B.retention.free := by
  let S := B.completedSaturation hits ht W points
  have zero : FloorPlan.additions S S.flag.ordinaryLimit = 0 := by
    funext j
    change I.b (Fin.castLE (Nat.sub_le I.n X.n) j) = 0
    apply pass.2
    rintro ⟨i,eq⟩
    have val := congrArg Fin.val eq
    rw [pass.1 i,Fin.val_castLE] at val
    exact (Nat.not_le_of_lt j.isLt) (by omega)
  exact ⟨B.retention.freeNode,rows.ordinary_backgrounds zero,pass.1,pass.2,rows⟩

#print axioms completedSaturation_eligible

end Segment
end Hilbert16.CleanRoom
