import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.CompletedRecordSegmentHits
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetestChargesAtHits
import Hilbert16.FlagSequences.ExponentTransport
/-! # The retained monomial at a mixed record hit

The projected hit fixes all earlier flag values through the actual
segment and the common selected product. Thus moderation of a
retained factor is inherited on the selected width clock.
Source: `05-elimination.tex:264–281,383–401,818–834`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E J K D : Endpoint source}

private theorem mixed_node_value {m m' n n' : ℕ} (hm : m = m') (hn : n = n')
    {f : Fin m ↪o Fin n} {g : Fin m' ↪o Fin n'} (eq : HEq f g) (j : Fin m) :
    Fin.cast hn (f j) = g (Fin.cast hm j) := by
  subst m' n'
  exact congrArg (fun (t : Fin m ↪o Fin n) => t j) (eq_of_heq eq)

/-- The factor keeps the scale of every node of the earlier flag,
including the nodes introduced before the first active change. -/
theorem mixed_record_scale_at_hit (B : Segment X I E) (C : Segment X J K)
    (S : Segment E K D) (q : Retention I J) (ins : S.retention.sameInsertion q)
    (hits : S.Hits) (a : ℕ) (j : Fin I.m) :
    J.field.scale ((C.extend S.suffix).atStart (D.anchors.point a)) (q.node j) =
      I.field.scale (B.atStart (E.anchors.point (S.index a))) j := by
  let V := C.extend S.suffix
  let i := Fin.cast B.sameFlag j
  have node : Fin.cast V.sameFlag (q.node j) = S.oldNode i := by
    change Fin.cast (C.sameFlag.trans S.sameFlag) (q.node j) =
      Fin.cast S.sameFlag (S.retention.node (Fin.cast B.sameFlag j))
    rw [← mixed_node_value B.sameFlag C.sameFlag ins.1 j,Fin.cast_cast]
  obtain ⟨eqV, new⟩ := V.earlier.current
  obtain ⟨eqB, old⟩ := B.earlier.current
  have now := new (D.anchors.point a) (D.anchors.admissible a) (Fin.cast V.sameFlag (q.node j))
  have earlier := old (E.anchors.point (S.index a)) (E.anchors.admissible _) i
  change J.field.scale (V.atStart (D.anchors.point a))
    (Fin.cast eqV (Fin.cast V.sameFlag (q.node j))) = _ at now
  change I.field.scale (B.atStart (E.anchors.point (S.index a)))
    (Fin.cast eqB (Fin.cast B.sameFlag j)) = _ at earlier
  rw [Fin.cast_cast,Fin.cast_eq_self,node] at now
  rw [Fin.cast_cast,Fin.cast_eq_self] at earlier
  exact now.trans ((hits.current _ (D.anchors.admissible a) i).trans (by rw [hits.exact_hit]; exact earlier.symm))

/-- A moderate retained divisor carries over to the independent new
record input with the same bound on the selected terminal clock. -/
theorem mixed_record_charge_at_hits (B : Segment X I E) (C : Segment X J K)
    (S : Segment E K D) (q : Retention I J) (ins : S.retention.sameInsertion q)
    (hits : S.Hits) (γ : Space I.m) {ρ : ℕ → ℝ}
    (paid : Factors.moderate γ (fun a => I.field.scale (B.atStart (E.anchors.point a))) ρ) :
    Factors.moderate (extendScaleCoefficient q.node γ)
      (fun a => J.field.scale ((C.extend S.suffix).atStart (D.anchors.point a))) (ρ ∘ S.index) := by
  obtain ⟨N,moderate⟩ := paid
  refine ⟨N,?_⟩
  filter_upwards [hits.strict.tendsto_atTop.eventually moderate] with a old
  have same : Factors.exponential (extendScaleCoefficient q.node γ)
      (J.field.scale ((C.extend S.suffix).atStart (D.anchors.point a))) =
      Factors.exponential γ (I.field.scale (B.atStart (E.anchors.point (S.index a)))) := by
    unfold Factors.exponential
    rw [extendScaleCoefficient_sum]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    rw [B.mixed_record_scale_at_hit C S q ins hits a i]
  change (ρ (S.index a))^N ≤ Factors.exponential (extendScaleCoefficient q.node γ) _ ∧
    (ρ (S.index a))^N ≤ (Factors.exponential (extendScaleCoefficient q.node γ) _)⁻¹
  rw [same]
  exact old

#print axioms mixed_record_scale_at_hit
#print axioms mixed_record_charge_at_hits

end Hilbert16.CleanRoom.Segment
