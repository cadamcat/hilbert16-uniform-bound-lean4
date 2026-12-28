import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargeRows
import Hilbert16.CleanRoom.ChargeScan
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExponentBound
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.Tools.CompletedFloorScales
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.DirectFactorInventory
import Hilbert16.CleanRoom.Tools.DirectPromotionCharges
import Hilbert16.CleanRoom.Tools.LocalWidthTransport
import Hilbert16.CleanRoom.Tools.StoredWidthUnit
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The charges of the ordinary normalization and regular multiplier

The single inverse leading monomial is paid by visibility on the
common reference clock. The regular width multiplier is stored
using its collected divisor bound, and the triangular derivative
rows of those divisors obey the same power comparison.
Source: `05-elimination.tex:264–281,419–423,636–659,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X J U E : Endpoint source}

set_option backward.isDefEq.respectTransparency false in
/-- The selected visibility of the leading monomial pays all
charges of the actual structural regular block. -/
theorem leading_normalization_charges (Q : Segment X J U) (hits : Q.Hits)
    (i : Fin (X.d+1)) (nz : ¬ (X.slots i).core.tree.array.IsZero)
    (structural : ∀ c ∈ Q.changes, c.Structural)
    (literal : Q.literalFactors = [-extendScaleCoefficient Q.retention.node (exponentCoordinates X.m (X.firstExponent i nz))])
    (ρ : ℕ → ℝ) (unit : ∀ᶠ a in atTop, 0 < ρ a ∧ ρ a ≤ 1)
    (lower : ∃ K : ℕ, ∀ᶠ a in atTop, ρ a ^ K ≤ X.leadingSize i nz (Q.clock a)) : Q.chargesAtHits ρ := by
  let α := extendScaleCoefficient Q.retention.node (exponentCoordinates X.m (X.firstExponent i nz))
  let scale := fun a => J.field.scale (Q.atStart (U.anchors.point a))
  have lead (a : ℕ) : Factors.exponential α (scale a) = X.leadingSize i nz (Q.index a) := by
    change Real.exp (-(∑ v, α v * scale a v)) = X.leadingSize i nz (Q.index a)
    rw [show α = extendScaleCoefficient Q.retention.node (exponentCoordinates X.m (X.firstExponent i nz)) from rfl,extendScaleCoefficient_sum]
    change Real.exp (-(∑ v, exponentCoordinates X.m (X.firstExponent i nz) v * scale a (Q.retention.node v))) =
      Real.exp (-(∑ v, exponentCoordinates X.m (X.firstExponent i nz) v * X.field.scale (X.anchors.point (Q.index a)) v))
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    apply congrArg (exponentCoordinates X.m (X.firstExponent i nz) j * ·)
    obtain ⟨eq,read⟩ := Q.earlier.current
    have readOld := read _ (U.anchors.admissible a) (Q.oldNode j)
    change J.field.scale (Q.atStart (U.anchors.point a)) (Fin.cast eq (Fin.cast Q.sameFlag (Q.retention.node j))) =
      U.field.scale (U.anchors.point a) (Q.oldNode j) at readOld
    rw [Fin.cast_cast,Fin.cast_eq_self,hits.current _ (U.anchors.admissible a),hits.exact_hit] at readOld
    exact readOld
  have cofinal := (Endpoint.indexAt_strictMono Q.earlier).tendsto_atTop
  apply Q.charges_from_literals ρ (cofinal.eventually unit)
  · intro γ mem
    rw [literal] at mem
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨K,power⟩ := lower
    refine ⟨K,?_⟩
    filter_upwards [cofinal.eventually power] with a ha
    change (Q.hitScale ρ a)^K ≤ Factors.exponential (-(-α)) (scale a)
    rw [neg_neg,lead]
    exact ha
  · intro c mem γ charge
    have hc := structural c mem
    cases c <;> simp_all [Change.Structural,Factors.widthCosts]

set_option backward.isDefEq.respectTransparency false in
/-- A sole scalar store has exactly the collected charges of the
stored regular multiplier on its actual retained anchor clock. -/
theorem width_unit_store_charges (S : Segment U U E) (v : StageWidth U)
    (plain : S.Plain) (hits : S.Hits) (steps : S.changes = [.store v.unit])
    (moderate : v.moderateUnit U) (ρ : ℕ → ℝ)
    (same : ∀ᶠ a in atTop, ρ a = v.current U (U.anchors.point a)) : S.chargesAtHits ρ := by
  intro γ mem
  rw [steps] at mem
  change γ ∈ Factors.inventory U.F U.instructions [.store v.unit] at mem
  simp only [Factors.inventory,Factors.change,Factors.widthCosts,List.nil_append,List.append_nil,Change.instructions,Factors.scan,Factors.charge,
    dif_pos rfl,Fin.cast_refl,Function.comp_id] at mem
  obtain ⟨ν,hν,cost⟩ := List.mem_flatMap.mp mem
  have negative : exponentOfCoordinates U.m ν < 0 := by
    by_contra hn
    simp [Factors.costs,hn] at cost
  have paid := moderate ν hν negative
  have read (a : ℕ) (j : Fin U.m) : (U.field.scale ∘ U.anchors.point) a j = U.anchors.flag.scale a (Fin.cast rfl j) := by
    exact (U.flag_scale_eq_field a j).symm
  have charge : Factors.moderate γ (U.field.scale ∘ U.anchors.point) (v.current U ∘ U.anchors.point) := by
    rw [Factors.costs,if_pos negative] at cost
    rcases List.mem_cons.mp cost with rfl | row
    · exact paid
    · have both : Factors.moderate ν (U.field.scale ∘ U.anchors.point) (v.current U ∘ U.anchors.point) := by
        simpa only [neg_neg] using paid.neg
      exact both.rows U.anchors.flag rfl read row
  obtain ⟨N,comparison⟩ := charge
  refine ⟨N,?_⟩
  filter_upwards [hits.strict.tendsto_atTop.eventually same,hits.strict.tendsto_atTop.eventually comparison] with a ha hb
  change (S.hitScale ρ a)^N ≤ Factors.exponential γ (U.field.scale (S.atStart (E.anchors.point a))) ∧
    (S.hitScale ρ a)^N ≤ (Factors.exponential γ (U.field.scale (S.atStart (E.anchors.point a))))⁻¹
  rw [← plain.input,hits.exact_hit,show S.hitScale ρ a = ρ (S.index a) from congrFun (congrArg (ρ ∘ ·) plain.index.symm) a,ha]
  exact hb

#print axioms leading_normalization_charges
#print axioms width_unit_store_charges

end Hilbert16.CleanRoom.Segment
