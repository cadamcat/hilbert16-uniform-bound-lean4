import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.CompletedPullbackRegimes
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The saturated numerical flag at the completed reference points -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I V : Endpoint source}
  (B : Segment X I V) (hits : B.Hits)

include hits

/-- The current scales at the pulled completed point retain exactly
those of the original physical hit. -/
theorem completed_scale (a : ℕ) (i : Fin X.m) :
    I.field.scale (B.atStart (V.anchors.point a)) (B.retention.node i) =
      X.field.scale (X.anchors.point (B.index a)) i := by
  obtain ⟨eq,read⟩ := B.earlier.current
  have actual := read (V.anchors.point a) (V.anchors.admissible a) (B.oldNode i)
  simp only [Segment.oldNode,Fin.cast_cast,Fin.cast_eq_self] at actual
  exact actual.trans ((hits.current _ (V.anchors.admissible a) i).trans (by rw [hits.exact_hit]))

variable {t : ℕ → ℕ} (ht : StrictMono t) (W : PacketRegimeWitness I.field.core)
  (points : W.point = B.atStart ∘ V.anchors.point ∘ t)

include points

private theorem completed_flag_scale (a : ℕ) (i : Fin X.m) :
    W.flag.scale a (B.retention.node i) = X.anchors.flag.scale (B.index (t a)) i := by
  have lhs : W.flag.scale a (B.retention.node i) = I.field.scale (W.point a) (B.retention.node i) := by
    rw [W.flag_scale,RealPacketField.scale_eq_real I.field _ (W.admissible a)]
    exact (I.field.core.realScale_identity _ (W.admissible a) (B.retention.node i)).symm
  have rhs : X.anchors.flag.scale (B.index (t a)) i = X.field.scale (X.anchors.point (B.index (t a))) i := by
    rw [X.anchors.flag_scale,RealPacketField.scale_eq_real X.field _ (X.anchors.admissible _)]
    exact (X.field.core.realScale_identity _ (X.anchors.admissible _) i).symm
  rw [lhs,rhs,points]
  exact B.completed_scale hits (t a) i

private theorem completed_flag_background (a : ℕ) (i : Fin X.m)
    (dep : i ∉ range X.F.freeNode) :
    W.flag.background a (B.retention.node i) = X.anchors.flag.background (B.index (t a)) i := by
  classical
  let p := B.retention
  have sums : ∑ j, I.F.coefficient (p.node i) j * W.flag.scale a j =
      ∑ j, X.F.coefficient i j * X.anchors.flag.scale (B.index (t a)) j := by
    let used := Finset.univ.map p.node.toEmbedding
    calc
      _ = ∑ j ∈ used, I.F.coefficient (p.node i) j * W.flag.scale a j := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        have outside : j ∉ range p.node := by
          rintro ⟨j,rfl⟩
          exact hj (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
        rw [p.unused i dep j outside,zero_mul]
      _ = _ := by
        rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro j _
        change I.F.coefficient (p.node i) (p.node j) * W.flag.scale a (p.node j) = _
        rw [p.coefficients i dep j,B.completed_flag_scale hits W points]
  have old := X.anchors.flag.exact_dependency (B.index (t a)) i dep
  have new := W.flag.exact_dependency a (p.node i) (p.dependent i dep)
  change Real.log (W.flag.scale a (B.retention.node i)) = _ at new
  rw [sums,B.completed_flag_scale hits W points] at new
  linarith

/-- The actual completed reference regime on the active start gives a
saturated extension of the physical chart's numerical flag. All old
ordinary inputs, scales and dependent backgrounds are retained at the
original selected hit clock, with the original retained embeddings. -/
def completedSaturation : FlagSaturation (packetOrdinaryFlag X.field.core X.anchors) where
  scaleCount := I.m
  freeCount := I.k
  ordinaryCount := I.n
  signature := I.F
  flag := packetOrdinaryFlag I.field.core W
  subsequence := B.index ∘ t
  strictMono := hits.strict.comp ht
  oldNode := B.retention.node
  old_scale := B.completed_flag_scale hits W points
  old_dependent := B.retention.dependent
  old_background := B.completed_flag_background hits W points
  old_coefficient := B.retention.coefficients
  no_new_old_terms := B.retention.unused
  saturated := W.flag_saturated
  retainedOrdinary := B.retention.ordinary
  retained_values := by
    intro a i
    change W.point a (Fin.castAdd I.k (B.retention.ordinary i)) = X.anchors.point (B.index (t a)) (Fin.castAdd X.k i)
    have read := congrFun (hits.exact_hit (t a)) (Fin.castAdd X.k i)
    rw [points]
    simpa only [Segment.input,Retention.project,Fin.append_left,Function.comp_apply] using read

#print axioms completed_scale
#print axioms completedSaturation

end Hilbert16.CleanRoom.Segment
