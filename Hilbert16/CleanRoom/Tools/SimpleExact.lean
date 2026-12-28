import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DifferentiatedFormulas
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixInput
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.SectionInput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Through
import Hilbert16.CleanRoom.Tools.OrderOneRegularBlock
import Hilbert16.CleanRoom.Tools.PlainOrdinaryLayout
import Hilbert16.CleanRoom.Tools.ProjectSection
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RestrictionThrough
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The order-one exact exit at the zero section

The normalized scalar is the last ordinary input of the regular
block. Its selected anchors lie on the zero section, where the paid
normalization shows that the original scalar vanishes on the real
room. Source: `05-elimination.tex:623–626,687–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private theorem division_value_factor (X : Endpoint source) (i : Fin (X.d+1))
    (nz : ¬ (X.slots i).core.tree.array.IsZero) (x : Space (X.n+X.k)) :
    (X.slots i).value x =
      X.field.monomial (X.firstExponent i nz) x * X.history.value (X.division i nz) x := by
  simp only [StageHistory.value,PacketFormula.value,Endpoint.division,PacketFormula.eval,
    RealPacketField.monomial,Endpoint.field]
  rw [mul_left_comm,← Real.exp_add]
  simp [Finset.sum_neg_distrib]

set_option backward.isDefEq.respectTransparency false in
/-- A scalar that vanishes throughout the actual real room has no
first nonzero signed formal coefficient. -/
theorem Endpoint.formal_zero_of_real_domain_zero (X : Endpoint source)
    (calculus : Packages.FormulaPacketClosure source) (i : Fin (X.d+1))
    (zero : ∀ x ∈ X.field.core.realDomain, (X.slots i).value x = 0) :
    (X.slots i).core.tree.array.IsZero := by
  by_contra nz
  obtain ⟨ok,_,_,⟨L⟩,coeff,factor⟩ := X.leading_normalization calculus i nz
  let R := (X.history.packet (X.division i nz)).get ok
  have result := X.history.packet_result _ (Option.some_get ok).symm
  have vanishes (x : Space (X.n+X.k)) (hx : x ∈ R.core.realDomain) : R.value x = 0 := by
    have mul := (factor x hx).symm.trans (zero x (result.1.real_subset hx))
    exact (mul_eq_zero.mp mul).resolve_left (Real.exp_pos _).ne'
  let B := result.complex.choose.regime
  obtain ⟨r,hr,room,uniform⟩ := Hilbert16.CleanRoom.OrdinaryPacketLimit.uniform_on_anchors L B
  have zeroLimit (y : Space X.n) (hy : y ∈ ball X.b r) : L.value y = 0 := by
    by_contra nonzero
    obtain ⟨N,tail⟩ := eventually_atTop.mp (uniform |L.value y| (abs_pos.mpr nonzero))
    have error := tail N le_rfl y hy
    have admit : Fin.append y (packetFreeInput (B.point N)) ∈ R.core.realDomain := by
      exact (R.core.real_domain_product _).2 (by
        simpa only [Fin.append_left,Fin.append_right,packetFreeInput] using
          And.intro (room hy) ((R.core.real_domain_product _).1 (B.admissible N)).2)
    rw [vanishes _ admit,zero_sub,abs_neg] at error
    exact (lt_irrefl _ error).elim
  obtain ⟨sign,nonzero⟩ := (first_paired_exponent (X.slots i).core nz).choose_spec.1
  apply nonzero
  change ((X.slots i).core.tree.array sign).coeff (X.firstExponent i nz) = 0
  rw [← coeff sign,L.zero_coefficient]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards [ball_mem_nhds X.b hr] with y hy
  simp [zeroLimit y hy]

namespace InductionCases

set_option backward.isDefEq.respectTransparency false in
/-- The order-one regular block followed by its actual section is one
calculation from the given chart, and the scalar has zero data there. -/
theorem simple_zero_segment (calculus : Packages.FormulaPacketClosure source) (X : Endpoint source)
    (i : Fin (X.d+1)) (active : active X i .zeros 1) :
    Reached source fun Z => ∃ (C : Segment X X Z) (hits : C.Hits), C.Plain ∧
      (∀ j c, C.changes[j]? = some c → C.validChange j c) ∧ Z.n ≤ X.n ∧
      (Z.slots (C.outputSlot i hits.slots)).core.tree.array.IsZero := by
  apply Reached.elim (order_one_regular_block calculus X i active.2.2.1)
  intro W data
  obtain ⟨B,l,dim,nz,plain,same,regular,center,_,structural,read⟩ := data
  have hits := regular.1
  have zero (a : ℕ) : W.anchors.point a (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l))) = 0 := by
    have factor := division_value_factor X i nz (B.input (W.anchors.point a))
    rw [read _ (W.anchors.admissible a),hits.exact_hit] at factor
    change X.samples i (B.index a) = _ at factor
    rw [active.1] at factor
    exact (mul_eq_zero.mp factor.symm).resolve_left (Real.exp_pos _).ne'
  obtain ⟨Z,S,plainS,hitsS,changes,rank⟩ := W.exact_section_of_last_zero calculus dim center zero
  let C := B.extend S
  have plainC : C.Plain := plain
  have hitsC := hits.extend hitsS plainS
  have instructions : Z.instructions = W.instructions ++ [.restrict l] := by
    rw [← S.expands,changes]
    rfl
  have sectionZero := (Endpoint.restrict_inputAt S.earlier instructions).2.2.2.2
  have realZero (x : Space (Z.n+Z.k)) (hx : x ∈ Z.field.core.realDomain) :
      (Z.slots (C.outputSlot i hitsC.slots)).value x = 0 := by
    rw [hitsC.values i x hx,Segment.extend_input,Function.comp_apply]
    have atStartAdmit : S.atStart x ∈ W.field.core.realDomain := S.earlier.inside x hx
    have readAtStart := read (S.atStart x) atStartAdmit
    have transverse : S.atStart x (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l))) = 0 :=
      sectionZero x _ (by simp)
    exact (division_value_factor X i nz (B.input (S.atStart x))).trans
      (mul_eq_zero.mpr (Or.inr (readAtStart.trans transverse)))
  apply Z.reached
  refine ⟨C,hitsC,plainC,?_,by omega,?_⟩
  · intro j c existsStep
    apply C.validChange_of_structural j c
    have mem := List.mem_of_getElem? existsStep
    rw [Segment.extend_changes] at mem
    rcases List.mem_append.mp mem with old | new
    · exact structural c old
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp new
      rw [changes] at hv
      obtain rfl := List.mem_singleton.mp hv
      exact (show (Change.restrict (m := W.m) (k := W.k) l).Structural from trivial).cast _ _
  · exact Z.formal_zero_of_real_domain_zero calculus _ realZero

/-- The exact arm of the elimination assertion at order one. -/
theorem simple_zero (origin : RootCertificate P A) : SimpleZero origin := by
  intro given X i active
  apply Reached.elim (simple_zero_segment given.1 X i active)
  rintro Z ⟨C,hits,plain,valid,dim,zero⟩
  exact X.reached _ (Z.reached _ ⟨C,hits,valid,dim,zero,plain.through_hits hits,
    Or.inl ⟨rfl,heq_of_eq plain.1,plain.2⟩⟩)

#print axioms simple_zero_segment
#print axioms simple_zero

end InductionCases
end Hilbert16.CleanRoom
