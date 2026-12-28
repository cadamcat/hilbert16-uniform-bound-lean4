import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExponentBound
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.CompletedCalibrationReplay
import Hilbert16.FlagSequences.ExponentTransport
/-! # Transport of a retained divisor at the exact physical hits

Both computations read the same old scale values at the original
selected anchors. A power comparison of the two radii therefore
preserves a moderate bound. Source: `05-elimination.tex:264–281,383–401`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y I D : Endpoint source}

private theorem retained_scale_at_hit (V : Segment X I D) (hits : V.Hits) (a : ℕ) (j : Fin X.m) :
    I.field.scale (V.atStart (D.anchors.point a)) (V.retention.node j) =
      X.field.scale (X.anchors.point (V.index a)) j := by
  obtain ⟨hm, read⟩ := V.earlier.current
  have actual := read (D.anchors.point a) (D.anchors.admissible a) (V.oldNode j)
  change I.field.scale (V.atStart (D.anchors.point a))
    (Fin.cast hm (Fin.cast V.sameFlag (V.retention.node j))) =
      D.field.scale (D.anchors.point a) (V.oldNode j) at actual
  rw [Fin.cast_cast,Fin.cast_eq_self,hits.current _ (D.anchors.admissible a),hits.exact_hit] at actual
  exact actual

/-- The same divisor has the same value at the matched original and
retested hits, even if the passive extension has larger exponents on
other nodes. -/
theorem exponential_retested_at_hit (B : Segment X X Y) (V : Segment X I D)
    (plain : B.Plain) (hB : B.Hits) (hV : V.Hits) {a j : ℕ} (clock : V.index a = B.index j)
    (ν : Space X.m) :
    Factors.exponential (extendScaleCoefficient V.retention.node ν)
      (I.field.scale (V.atStart (D.anchors.point a))) =
    Factors.exponential ν (X.field.scale (B.atStart (Y.anchors.point j))) := by
  have input := hB.exact_hit j
  rw [plain.input] at input
  rw [input]
  unfold Factors.exponential
  rw [extendScaleCoefficient_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [V.retained_scale_at_hit hV a i,clock]

/-- A moderate bound is inherited by the extended divisor on a
selected physical clock, with a single power comparison of radii. -/
theorem moderate_retested_at_hits (B : Segment X X Y) (V : Segment X I D)
    (plain : B.Plain) (hB : B.Hits) (hV : V.Hits) {t : ℕ → ℕ} (ht : StrictMono t)
    (clock : ∀ a, V.index a = B.index (t a)) {ν : Space X.m} {ρ σ : ℕ → ℝ} (power : ℕ)
    (width : ∀ᶠ a in atTop, 0 ≤ V.hitScale σ a ∧ (V.hitScale σ a)^power ≤ B.hitScale ρ (t a))
    (paid : Factors.moderate ν (fun a => X.field.scale (B.atStart (Y.anchors.point a))) (B.hitScale ρ)) :
    Factors.moderate (extendScaleCoefficient V.retention.node ν)
      (fun a => I.field.scale (V.atStart (D.anchors.point a))) (V.hitScale σ) := by
  obtain ⟨N,moderate⟩ := paid
  refine ⟨power*N,?_⟩
  filter_upwards [width,ht.tendsto_atTop.eventually moderate] with a wr bound
  have factor := pow_le_pow_left₀ (pow_nonneg wr.1 _) wr.2 N
  rw [← pow_mul] at factor
  change V.hitScale σ a^(power*N) ≤ Factors.exponential (extendScaleCoefficient V.retention.node ν)
      (I.field.scale (V.atStart (D.anchors.point a))) ∧
    _ ≤ (Factors.exponential (extendScaleCoefficient V.retention.node ν)
      (I.field.scale (V.atStart (D.anchors.point a))))⁻¹
  rw [B.exponential_retested_at_hit V plain hB hV (clock a) ν]
  exact ⟨factor.trans bound.1,factor.trans bound.2⟩

#print axioms exponential_retested_at_hit
#print axioms moderate_retested_at_hits

end Hilbert16.CleanRoom.Segment
