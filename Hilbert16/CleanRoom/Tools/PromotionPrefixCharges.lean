import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExponentBound
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.KnownOrder
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.OrdinaryCharge
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.ScanPositions
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralCharges
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.DirectChargeNumerics
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.DirectFactorInventory
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionPhysicalCosts
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Unit
import Hilbert16.CleanRoom.WrittenSlot
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The original normalization charge on the final physical scale

The regular prefix can contain the divisor of the original first
monomial even when that monomial is smaller than the promoted width.
The original scalar size pays this divisor and its differentiation
rows at the completed physical hits.
Source: `05-elimination.tex:120–175,264–306,710–729,836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X U I₀ I E : Endpoint source}

namespace Segment

variable (G : Segment X I₀ I) (V : Segment U I E)

/-- The stores in the structural prefix have their actual earlier
named slots, and their factors are evaluated at the final selected
images, rather than at an uncorrected intermediate reference. -/
theorem prefix_charges_of_literals (η : ℕ → ℝ)
    (structural : ∀ c ∈ G.changes, c.Structural)
    (unit : ∀ᶠ a in atTop, 0 < (G.extend V.suffix).hitScale η a ∧ (G.extend V.suffix).hitScale η a ≤ 1)
    (literal : ∀ γ ∈ G.literalFactors, Factors.upper γ
      (fun a => I₀.field.scale ((G.extend V.suffix).atStart (E.anchors.point a))) ((G.extend V.suffix).hitScale η)) :
    ∀ γ ∈ Factors.inventory I₀.F I₀.instructions G.changes,
      Factors.moderate γ (fun a => I₀.field.scale ((G.extend V.suffix).atStart (E.anchors.point a)))
        ((G.extend V.suffix).hitScale η) := by
  intro γ member
  rcases Factors.inventory_width_or_store I₀.instructions G.changes member with wd | store
  · obtain ⟨c,hc,seen⟩ := List.mem_flatMap.mp wd
    have hs := structural c hc
    cases c <;> simp_all [Change.Structural,Factors.widthCosts]
  obtain ⟨j,u,lower,atj,seen⟩ := Factors.scan_position store
  have inRest := atj
  rw [List.getElem?_append_right lower] at inRest
  rw [G.expands] at atj seen
  have length := (List.getElem?_eq_some_iff.mp atj).choose
  rw [Endpoint.instructions,List.length_map] at length
  rw [← I.atStep_instructions length.le] at seen
  have slot : ∃ d, u.writesSlot = some d := by
    cases u <;> first | exact ⟨_,rfl⟩ | exact False.elim (List.not_mem_nil seen)
  obtain ⟨d,hd⟩ := slot
  obtain ⟨_,_,f,eq,_⟩ := I.each_write _ _ atj d hd
  let Z := I.atStep j
  have same : Z.m = I₀.m := (I.atStep_earlier j).current.choose.symm.trans G.sameFlag.symm
  rw [eq] at seen inRest
  obtain ⟨hm,scales⟩ := (G.extend V.suffix).earlier.scale_positions
  apply Factors.charge_of_literals E.anchors.flag hm scales unit same f Z.instructions ?_ ?_ seen
  · intro l ν named
    exact Z.named_order l ν named
  · intro ν mem
    apply literal
    apply List.mem_flatMap.mpr
    refine ⟨.absorb f,List.mem_of_getElem? inRest,?_⟩
    rw [Instruction.literalExponents,dif_pos same]
    exact List.mem_map.mpr ⟨ν,mem,rfl⟩

/-- The selected original sample pays the original normalization
charge in the actual retained scale table. -/
theorem leading_width_charge_of_samples (C : Segment X I₀ E) (calculus : Packages.FormulaPacketClosure source)
    (hits : C.Hits) (i : Fin (X.d+1)) (nz : ¬ (X.slots i).core.tree.array.IsZero)
    (decay : Tendsto (C.hitScale (fun a => min 1 |X.samples i (C.clock a)|)) atTop (𝓝 0))
    (positive : ∀ᶠ a in atTop, 0 < C.hitScale (fun a => min 1 |X.samples i (C.clock a)|) a) :
    Factors.upper (-extendScaleCoefficient C.retention.node (exponentCoordinates X.m (X.firstExponent i nz)))
      (fun a => I₀.field.scale (C.atStart (E.anchors.point a)))
      (C.hitScale (fun a => min 1 |X.samples i (C.clock a)|)) := by
  let η := C.hitScale (fun a => min 1 |X.samples i (C.clock a)|)
  let ν := X.firstExponent i nz
  let γ := extendScaleCoefficient C.retention.node (exponentCoordinates X.m ν)
  have mono (a : ℕ) : Factors.exponential γ (I₀.field.scale (C.atStart (E.anchors.point a))) =
      X.leadingSize i nz (C.index a) := by
    change Real.exp (-(∑ j, γ j * I₀.field.scale (C.atStart (E.anchors.point a)) j)) = _
    rw [extendScaleCoefficient_sum]
    change Real.exp (-(∑ j, exponentCoordinates X.m ν j *
      I₀.field.scale (C.atStart (E.anchors.point a)) (C.retention.node j))) =
      Real.exp (-(∑ j, exponentCoordinates X.m ν j * X.field.scale (X.anchors.point (C.index a)) j))
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    obtain ⟨eq,read⟩ := C.earlier.current
    have old := read _ (E.anchors.admissible a) (C.oldNode j)
    change I₀.field.scale (C.atStart (E.anchors.point a)) (Fin.cast eq (Fin.cast C.sameFlag (C.retention.node j))) =
      E.field.scale (E.anchors.point a) (C.oldNode j) at old
    rw [Fin.cast_cast,Fin.cast_eq_self,hits.current _ (E.anchors.admissible a),hits.exact_hit] at old
    rw [old]
  obtain ⟨ok,_,_,⟨limit⟩,_,actual⟩ := X.leading_normalization calculus i nz
  let R := (X.history.packet (X.division i nz)).get ok
  let d := Germ.value ((R.core.tree.array true).coeff 0 : Germ (𝓝 X.b) ℂ)
  let K := ‖d‖+1
  have hK : 0 < K := by dsimp [K]; positivity
  have result := X.history.packet_result _ (Option.some_get ok).symm
  have lim : Tendsto (fun a => (R.value (X.anchors.point a) : ℂ)) atTop (𝓝 d) :=
    limit_at_anchors (P := X.field) (A := X.anchors) result.1 limit true
  have pay : ∀ᶠ a in atTop, |X.samples i a| ≤ K * X.leadingSize i nz a := by
    filter_upwards [PacketFormula.result_tail X.slots X.anchors result,
      lim.norm.eventually (gt_mem_nhds (lt_add_one ‖d‖))] with a inside bound
    change |(X.slots i).value (X.anchors.point a)| ≤ K * X.leadingSize i nz a
    have monomial : 0 < X.field.monomial ν (X.anchors.point a) := Real.exp_pos _
    rw [actual _ inside,abs_mul,abs_of_pos monomial,mul_comm K]
    change _ ≤ X.field.monomial ν (X.anchors.point a) * K
    rw [Complex.norm_real,Real.norm_eq_abs] at bound
    exact mul_le_mul_of_nonneg_left bound.le (Real.exp_pos _).le
  refine ⟨2,?_⟩
  filter_upwards [positive,decay.eventually (gt_mem_nhds (one_div_pos.mpr hK)),
    hits.strict.tendsto_atTop.eventually pay] with a hη small paid
  change η a^2 ≤ Factors.exponential (- -γ) (I₀.field.scale (C.atStart (E.anchors.point a)))
  rw [neg_neg,mono]
  have compare : η a ≤ K * X.leadingSize i nz (C.index a) := (min_le_right _ _).trans paid
  calc
    η a^2 = η a * η a := sq _
    _ ≤ η a * (K * X.leadingSize i nz (C.index a)) := mul_le_mul_of_nonneg_left compare hη.le
    _ = (η a * K) * X.leadingSize i nz (C.index a) := by ring
    _ ≤ _ := mul_le_of_le_one_left (Real.exp_pos _).le ((lt_div_iff₀ hK).mp small).le

#print axioms leading_width_charge_of_samples

end Segment

namespace InductionCases.PromotionCall

variable {origin : RootCertificate P A} (Q : PromotionCall origin)
  {I E : Endpoint origin.prepared} (C : Segment Q.X I E)

/-- The positive size of the original scalar bounds the inverse of
its retained first monomial at the exact completed physical inputs. -/
theorem original_leading_charge (hits : C.Hits) (nz : ¬ (Q.X.slots Q.i).core.tree.array.IsZero)
    (s : ℕ → ℕ) (_hs : StrictMono s) (_clock : ∀ a, C.index a = Q.clock (s a))
    (decay : Tendsto (C.hitScale (fun a => min 1 |Q.X.samples Q.i (C.clock a)|)) atTop (𝓝 0))
    (unit : ∀ᶠ a in atTop, 0 < C.hitScale (fun a => min 1 |Q.X.samples Q.i (C.clock a)|) a) :
    Factors.upper (-extendScaleCoefficient C.retention.node (exponentCoordinates Q.X.m (Q.X.firstExponent Q.i nz)))
      (fun a => I.field.scale (C.atStart (E.anchors.point a)))
      (C.hitScale (fun a => min 1 |Q.X.samples Q.i (C.clock a)|)) :=
  C.leading_width_charge_of_samples Q.available.1 hits Q.i nz decay unit

#print axioms Segment.prefix_charges_of_literals
#print axioms original_leading_charge

end InductionCases.PromotionCall
end Hilbert16.CleanRoom
