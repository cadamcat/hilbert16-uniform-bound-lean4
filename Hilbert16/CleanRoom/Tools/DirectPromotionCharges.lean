import Hilbert16.Blueprint.Controls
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
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Division
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExponentBound
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HitLogPullback
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.OrdinaryCharge
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.DirectChargeNumerics
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.DirectFactorInventory
import Hilbert16.CleanRoom.Tools.UnboundedAxisRead
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The entire charge inventory of the promoted simple zero

The regular prefix stores only the inverse old first monomial as
a literal factor. The final promotion contributes its strict
width monomial and its triangular derivative rows. Exact original
and promotion hits identify both monomials in the size of the
original scalar. Source: `05-elimination.tex:120–175,264–306,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

theorem extendScaleCoefficient_neg' {n m : ℕ} (e : Fin n ↪o Fin m) (x : Space n) :
    extendScaleCoefficient e (-x) = -extendScaleCoefficient e x := by
  funext j
  simp only [extendScaleCoefficient,Pi.neg_apply,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

private theorem promotion_cast_exponent {m k m' k' l : ℕ} (hm : m = m') (hk : k = k')
    (d : ℕ) (c : Space l) (q : Promotion l m k) :
    ∃ q' : Promotion l m' k', Change.cast hm hk (.promotion d c q none) = .promotion d c q' none ∧
      q'.exponent = q.exponent ∘ Fin.cast hm.symm := by
  subst m'
  subst k'
  exact ⟨q,rfl,rfl⟩

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X J K E : Endpoint source}

namespace Segment

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected signed promotion pays every generator of its actual
finite list, at the distinguished original field's absolute size. -/
theorem direct_promotion_charges (C : Segment X J K) (S : Segment K K E)
    (i : Fin (X.d+1)) (nz : ¬ (X.slots i).core.tree.array.IsZero)
    (structural : ∀ c ∈ C.changes, c.Structural)
    (l : ℕ) (d : ℕ) (c : Space l) (q : Promotion l K.m K.k)
    (steps : S.changes = [.promotion d c q none])
    (w : StageWidth K) (reg : w.Regular K) (sign : Bool) (exp : q.exponent = w.exponent)
    (hQ : (C.extend S).Hits) (plainS : S.Plain) (hitsS : S.Hits)
    (normalized : ∀ x ∈ E.field.core.realDomain,
      X.history.value (X.division i nz) ((C.extend S).input x) = w.current K (S.input x) * lateralSign sign)
    (literal : C.literalFactors = [-extendScaleCoefficient C.retention.node (exponentCoordinates X.m (X.firstExponent i nz))])
    (lim : Tendsto ((C.extend S).hitScale (fun a => min 1 |X.samples i ((C.extend S).clock a)|)) atTop (𝓝 0))
    (unit : ∀ᶠ a in atTop, 0 < (C.extend S).hitScale (fun a => min 1 |X.samples i ((C.extend S).clock a)|) a ∧
      (C.extend S).hitScale (fun a => min 1 |X.samples i ((C.extend S).clock a)|) a ≤ 1) :
    (C.extend S).chargesAtHits (fun a => min 1 |X.samples i ((C.extend S).clock a)|) := by
  let Q := C.extend S
  let ρ := fun a => min 1 |X.samples i (Q.clock a)|
  let a := fun j => J.field.scale (Q.atStart (E.anchors.point j))
  let α := extendScaleCoefficient C.retention.node (exponentCoordinates X.m (X.firstExponent i nz))
  let β := w.exponent ∘ Fin.cast C.sameFlag
  have lead (j : ℕ) : Factors.exponential α (a j) = X.leadingSize i nz (Q.index j) := by
    change Real.exp (-(∑ v, α v * a j v)) = X.leadingSize i nz (Q.index j)
    rw [show α = extendScaleCoefficient Q.retention.node (exponentCoordinates X.m (X.firstExponent i nz)) from rfl,
      extendScaleCoefficient_sum]
    change Real.exp (-(∑ v, exponentCoordinates X.m (X.firstExponent i nz) v * a j (Q.retention.node v))) =
      Real.exp (-(∑ v, exponentCoordinates X.m (X.firstExponent i nz) v * X.field.scale (X.anchors.point (Q.index j)) v))
    congr 2
    apply Finset.sum_congr rfl
    intro v _
    apply congrArg (exponentCoordinates X.m (X.firstExponent i nz) v * ·)
    obtain ⟨e,read⟩ := Q.earlier.current
    have readOld := read _ (E.anchors.admissible j) (Q.oldNode v)
    change J.field.scale (Q.atStart (E.anchors.point j)) (Fin.cast e (Fin.cast Q.sameFlag (Q.retention.node v))) =
      E.field.scale (E.anchors.point j) (Q.oldNode v) at readOld
    rw [Fin.cast_cast,Fin.cast_eq_self,hQ.current _ (E.anchors.admissible j),hQ.exact_hit] at readOld
    exact readOld
  have promoted (j : ℕ) : Factors.exponential β (a j) = K.field.monomial (exponentOfCoordinates K.m w.exponent) (K.anchors.point (S.index j)) := by
    change monomialValue J.field β (Q.atStart (E.anchors.point j)) = _
    rw [Segment.extend_atStart,Function.comp_apply]
    have eq := C.earlier.read_monomial C.sameFlag.symm w.exponent (S.atStart (E.anchors.point j))
      (S.earlier.inside _ (E.anchors.admissible j))
    change monomialValue J.field β (C.atStart (S.atStart (E.anchors.point j))) = _ at eq
    rw [eq,← plainS.input,hitsS.exact_hit]
    simp only [monomialValue,RealPacketField.monomial,exponentCoordinates_ofCoordinates]
  let u := fun j => K.history.value w.unit (K.anchors.point (S.index j))
  obtain ⟨b,hb,limit⟩ := reg.2.2
  have unitLim : Tendsto u atTop (𝓝 b) := limit.comp hitsS.strict.tendsto_atTop
  have upper : ∀ᶠ j in atTop, u j ≤ b+1 ∧ Factors.exponential α (a j) ≤ 1 ∧ Factors.exponential β (a j) ≤ 1 := by
    filter_upwards [unitLim.eventually (gt_mem_nhds (lt_add_one b)),
      hQ.strict.tendsto_atTop.eventually (monomial_eventually_le X.field X.anchors (X.first_nonnegative i nz)),
      hitsS.strict.tendsto_atTop.eventually (monomial_eventually_le K.field K.anchors w.strict.le)] with j hu hl hp
    refine ⟨hu.le,?_,?_⟩
    · rw [lead]
      exact (le_abs_self _).trans hl
    · rw [promoted]
      exact (le_abs_self _).trans hp
  have absSign : |lateralSign sign| = 1 := by cases sign <;> simp [lateralSign]
  have fact : ∀ᶠ j in atTop, Q.hitScale ρ j ≤ u j * Factors.exponential α (a j) * Factors.exponential β (a j) := by
    filter_upwards [unitLim.eventually (lt_mem_nhds hb)] with j hpos
    have eq := normalized (E.anchors.point j) (E.anchors.admissible j)
    rw [hQ.exact_hit,hitsS.exact_hit,X.division_value] at eq
    have no : X.leadingSize i nz (Q.index j) ≠ 0 := Real.exp_ne_zero _
    have hf : X.samples i (Q.index j) = w.current K (K.anchors.point (S.index j)) * lateralSign sign *
        X.leadingSize i nz (Q.index j) := (div_eq_iff no).mp eq
    change min 1 |X.samples i (Q.index j)| ≤ _
    rw [hf,Width.current_product,abs_mul,abs_mul,abs_mul,absSign,mul_one,← promoted,← lead]
    change min 1 (|u j| * |Factors.exponential β (a j)| * |Factors.exponential α (a j)|) ≤ _
    rw [abs_of_pos hpos,abs_of_pos (Factors.exponential_pos _ _),abs_of_pos (Factors.exponential_pos _ _)]
    exact (min_le_right _ _).trans_eq (by ring)
  obtain ⟨paidα,paidβ⟩ := Factors.moderate_product_factors u (by linarith : 0 < b+1) lim unit upper fact
  obtain ⟨q',qEq,qExp⟩ := promotion_cast_exponent C.sameFlag.symm C.sameFree.symm d c q
  have expβ : q'.exponent = β := by rw [qExp,exp]
  have list : Q.changes = C.changes ++ [.promotion d c q' none] := by
    rw [Segment.extend_changes,steps,List.map_singleton,qEq]
  apply Q.charges_from_literals ρ unit
  · intro γ mem
    have factors : Q.literalFactors = [-α,β] := by
      rw [Segment.literalFactors,list,List.flatMap_append,List.flatMap_append]
      change C.literalFactors ++ _ = _
      rw [literal]
      simp [Change.instructions,Replacement.promotion,Width.corrected,Promotion.width,Width.formula,
        PacketFormula.logUnit,PacketFormula.literalExponents,Instruction.literalExponents,PacketFormula.diff,expβ,α]
    rw [factors] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact paidα.neg.upper_bound
    · exact paidβ.upper_bound
  · intro v mem γ cost
    rw [list] at mem
    rcases List.mem_append.mp mem with old | new
    · have h := structural v old
      cases v <;> simp_all [Change.Structural,Factors.widthCosts]
    · obtain rfl := List.mem_singleton.mp new
      change γ ∈ Factors.width J.F q'.exponent at cost
      rw [expβ] at cost
      rcases List.mem_cons.mp cost with rfl | row
      · exact paidβ
      · obtain ⟨same,read⟩ := Q.earlier.scale_positions
        exact paidβ.rows E.anchors.flag same read row

#print axioms direct_promotion_charges

end Segment
end Hilbert16.CleanRoom
