import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.CoupledGrowthPropagation
import Hilbert16.Separation.DefectCorrection
import Hilbert16.Separation.Pending.ForwardReadyClock
import Hilbert16.Separation.Pending.LateFarThreshold
import Hilbert16.Separation.Pending.ReferenceBackstep
import Hilbert16.Separation.Pending.UniformTerminalCutoff
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.SourceEnvelopePackage
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
import Hilbert16.ZeroTargets.Pending.TerminalBarrierOfReady
import Hilbert16.ZeroTargets.Pending.TerminalInputsBasic
import Hilbert16.ZeroTargets.Pending.TerminalSourceExists
import Hilbert16.ZeroTargets.TerminalIsolation
import Hilbert16.ZeroTargets.TerminalSourceInputs
/-!
# Terminal source inputs of the late members with common constants

Along a uniform prefix family at the last band with the terminal room, uses and transition, whose
coupling's far threshold waits for the forward window, the late members have terminal source inputs
read from family data: one growth, one source envelope, one free-logarithm barrier and one set of
forward shifts of the family coupling, one choice of budgets, compact sets and majorants, and left
edges one allowance after the working anchors. Their field constants, precisions and left edges are
then bounded in common.
Source: 03-separation.tex:91–112,435–500,1065–1147,1226–1238,1335–1374,1380–1392.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem packetTest_property_of_request_heq
    {R₁ R₂ : PacketRequest m n k b}
    {T₁ : PacketTest F n b R₁} {T₂ : PacketTest F n b R₂}
    (hrequest : R₁ = R₂) (htest : HEq T₁ T₂)
    (Q : ∀ {R : PacketRequest m n k b}, PacketTest F n b R → Prop)
    (hQ : Q T₂) : Q T₁ := by
  cases hrequest
  have h := eq_of_heq htest
  cases h
  exact hQ

private theorem uniform_member_property {D : PacketData C} {ell : Space m}
    (P : UniformPrefixFamily D (packetLastBand C) ell) (q : ℕ)
    (Q : ∀ {R : PacketRequest m n k b}, PacketTest F n b R → Prop)
    (hQ : Q (P.source.family.test q)) : Q (P.member q).test :=
  packetTest_property_of_request_heq (P.coupling.selection.request q)
    (P.coupling.selection.tests q) Q hQ

private theorem uniform_family_property {D : PacketData C} {ell : Space m}
    (P : UniformPrefixFamily D (packetLastBand C) ell) (q : ℕ)
    (Q : ∀ {R : PacketRequest m n k b}, PacketTest F n b R → Prop)
    (hQ : Q (P.member q).test) : Q (P.source.family.test q) :=
  packetTest_property_of_request_heq (P.coupling.selection.request q).symm
    (HEq.symm (P.coupling.selection.tests q)) Q hQ

set_option maxHeartbeats 0 in
/-- Terminal source inputs of the late members of a uniform terminal family with common bounds.
Source: 03-separation.tex:91–112,435–500,1065–1147,1226–1238,1335–1374,1380–1392. -/
theorem exists_uniform_terminal_inputs (D : PacketData C) {ell : Space m}
    (P : UniformPrefixFamily D (packetLastBand C) ell) (a : ℝ)
    (hroom : ∀ sign, P.request.ordinary.larger ⊆
      (C.coefficient sign (Function.update ell (packetLastBand C) a)).domain)
    (hearlier : ∀ c, c ∈ earlierChildSet C (packetLastBand C) ell a → ∀ sign t,
      t ∈ P.request.ordinary.larger →
      (C.coefficient sign (Function.update ell (packetLastBand C) c)).value t = 0)
    (huses : ∀ sign, (⟨sign, PacketLabel.child (packetLastBand C)
        (prefixCoefficients ell (packetLastBand C)) a, none, packetLastBand C, .collar⟩ :
        PacketDomainUse m) ∈ P.request.domainUses)
    (htransition : ∀ sign, ∃ budget, a < budget ∧
      (⟨sign, packetLastBand C, prefixCoefficients ell (packetLastBand C), budget⟩ :
        TransitionRequest m) ∈ P.request.transitions ∧
      ∃ K : Set (ComplexSpace n), IsCompact K ∧ P.request.ordinary.larger ⊆ K ∧
        ∀ c, (c = a ∨ c ∈ C.tree.children sign (packetLastBand C)
            (prefixCoefficients ell (packetLastBand C))) →
          c < max 0 budget + 1 →
            K ⊆ (C.coefficient sign (Function.update ell (packetLastBand C) c)).domain)
    (floor : P.source.StartFloor)
    (hfar : LateFarDominance P.source.family P.coupling.control.far.threshold) :
    ∃ (N : ℕ) (Φ Ψ Λ cost : ℝ), 0 < Ψ ∧ 0 < cost ∧ ∀ q, N ≤ q →
      ∃ I : ZeroTargets.TerminalSourceInputs (P.member q) a (packetLastBand_last C),
        I.fieldConstant ≤ Φ ∧ Ψ ≤ I.sourcePrecision ∧
        I.fieldLeft ≤ (P.source.family.test q).workingAnchor + Λ ∧
        I.cutoff.start ≤ I.fieldLeft ∧ I.envelope.costConstant = cost := by
  classical
  let p := packetLastBand C
  have hlast : p.val + 1 = m := by simpa [p] using packetLastBand_last C
  let A := P.source.family

  have hcommon_le_anchor (q : ℕ) :
      (A.test q).geometry.commonStart ≤ (A.test q).workingAnchor := by
    exact (A.test q).commonStart_lt_workingAnchor.le
  have hpath_le_anchor (q : ℕ) :
      (A.test q).path.start ≤ (A.test q).workingAnchor := by
    have h := (A.test q).path_backstep
    linarith [P.request.backstep_nonnegative]

  have hready : ∀ H : RateThreshold m, familyGate A H →
      ∃ s : ℝ, 0 ≤ s ∧ ∀ q u, (A.test q).geometry.commonStart + s ≤ u →
        H.Ready (A.test q).path u := by
    intro H hgate
    exact forward_ready_of_floor_clock A P.source.forward P.source.clock_split
      floor H hgate

  let growth : CoupledGrowth P.coupling.coupled :=
    (exists_coupled_raw_growth P.coupling.coupled P.coupling.control).some
  let envelope : CoupledSourceEnvelope P.coupling.coupled :=
    (Hilbert16.Blueprint.Packages.separation_source_envelope_proof
      P.coupling.coupled P.coupling.control).some
  let restrictedGrowth : ∀ q, CoupledGrowth (P.member q).coupled :=
    fun q => Classical.choose (P.coupling.growth_restrict growth q)
  have restrictedGrowth_spec (q : ℕ) :
      (restrictedGrowth q).constant = growth.constant ∧
        (restrictedGrowth q).backstep = growth.backstep ∧
        (restrictedGrowth q).threshold = growth.threshold :=
    Classical.choose_spec (P.coupling.growth_restrict growth q)
  let restrictedEnvelope : ∀ q, CoupledSourceEnvelope (P.member q).coupled :=
    fun q => Classical.choose (P.coupling.envelope_restrict envelope q)
  have restrictedEnvelope_spec (q : ℕ) :
      (restrictedEnvelope q).costConstant = envelope.costConstant ∧
        (restrictedEnvelope q).amplitude = envelope.amplitude ∧
        (restrictedEnvelope q).far.threshold = envelope.far.threshold :=
    Classical.choose_spec (P.coupling.envelope_restrict envelope q)
  obtain ⟨growthShift, growthShift_nonneg, growthReady⟩ :=
    hready growth.threshold growth.threshold_expressions
  obtain ⟨farShift, farShift_nonneg, farReady⟩ :=
    hready P.coupling.control.far.threshold P.coupling.control.far.expressions
  obtain ⟨envelopeShift, envelopeShift_nonneg, envelopeReady⟩ :=
    hready envelope.far.threshold envelope.far.expressions
  obtain ⟨lastFree, hlastFree⟩ := ZeroTargets.terminalLevel_free F p hlast
  obtain ⟨barrierRate, barrierShift, barrierRate_pos, barrierShift_nonneg, barrier⟩ :=
    ZeroTargets.terminal_freeLog_barrier_of_ready P.coupling.coupled P.coupling.control
      lastFree hlastFree hready
  obtain ⟨backShift, backShift_nonneg, back⟩ :=
    exists_reference_backstep A p 3 (by norm_num)

  obtain ⟨Ncut, hcut⟩ := exists_uniform_terminal_cutoff D P a floor hfar
  have herrorEventually : ∀ᶠ u : ℝ in atTop,
      A.geometry_error.value u ≤ 1 / 100 :=
    A.geometry_error.tends_zero.eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100))
  obtain ⟨Uerror, herror⟩ := Filter.eventually_atTop.1 herrorEventually
  obtain ⟨Nerror, hNerror⟩ := Filter.eventually_atTop.1
    (P.source.anchors_far.eventually (eventually_ge_atTop Uerror))
  let N₀ := max Ncut Nerror

  let budget : Bool → ℝ := fun sign => Classical.choose (htransition sign)
  have htransitionSpec (sign : Bool) :
      a < budget sign ∧
        (⟨sign, p, prefixCoefficients ell p, budget sign⟩ : TransitionRequest m) ∈
          P.request.transitions ∧
        ∃ K : Set (ComplexSpace n), IsCompact K ∧
          P.request.ordinary.larger ⊆ K ∧
          ∀ c, (c = a ∨ c ∈ C.tree.children sign p (prefixCoefficients ell p)) →
            c < max 0 (budget sign) + 1 →
              K ⊆ (C.coefficient sign (Function.update ell p c)).domain := by
    exact Classical.choose_spec (htransition sign)
  let compact : Bool → Set (ComplexSpace n) :=
    fun sign => Classical.choose (htransitionSpec sign).2.2
  have hcompact (sign : Bool) : IsCompact (compact sign) ∧
      P.request.ordinary.larger ⊆ compact sign ∧
      ∀ c, (c = a ∨ c ∈ C.tree.children sign p (prefixCoefficients ell p)) →
        c < max 0 (budget sign) + 1 →
          compact sign ⊆ (C.coefficient sign (Function.update ell p c)).domain := by
    exact Classical.choose_spec (htransitionSpec sign).2.2

  let boundedChildSet (sign : Bool) : Set ℝ :=
    C.tree.children sign p (prefixCoefficients ell p) ∩ Set.Iio (max 0 (budget sign) + 1)
  have boundedChildSet_finite (sign : Bool) : (boundedChildSet sign).Finite := by
    apply (C.tree.children_left_finite sign p (prefixCoefficients ell p)
      (max 0 (budget sign) + 1)).subset
    intro c hc
    change c ∈ C.tree.children sign p (prefixCoefficients ell p) ∩
      Set.Iio (max 0 (budget sign) + 1) at hc
    exact ⟨hc.1, le_of_lt (by simpa only [Set.mem_Iio] using hc.2)⟩
  let boundedChildren (sign : Bool) : Finset ℝ :=
    (boundedChildSet_finite sign).toFinset
  have hcoefficientMajorant : ∀ sign, ∃ B : ℝ, 0 ≤ B ∧
      ∀ c ∈ boundedChildren sign, ∀ x ∈ compact sign,
        ‖(C.coefficient sign (Function.update ell p c)).value x‖ ≤ B := by
    intro sign
    apply ZeroTargets.terminalFiniteCoefficient_value_majorant
    · exact (hcompact sign).1
    · intro c hc
      have hcset := (boundedChildSet_finite sign).mem_toFinset.mp hc
      exact (hcompact sign).2.2 c (Or.inr hcset.1)
        (by simpa only [Set.mem_Iio] using hcset.2)
  choose coefficientBoundBySign coefficientBound_nonnegBySign coefficientBound_specBySign
    using hcoefficientMajorant
  let coefficientBound : ℝ := max (coefficientBoundBySign true) (coefficientBoundBySign false)
  have coefficientBound_nonneg : 0 ≤ coefficientBound := by
    exact (coefficientBound_nonnegBySign true).trans (le_max_left _ _)
  have coefficientBound_spec (sign : Bool) (c : ℝ) (hc : c ∈ boundedChildren sign)
      (x : ComplexSpace n) (hx : x ∈ compact sign) :
      ‖(C.coefficient sign (Function.update ell p c)).value x‖ ≤ coefficientBound := by
    have hbound := coefficientBound_specBySign sign c hc x hx
    cases sign
    · exact hbound.trans (le_max_right _ _)
    · exact hbound.trans (le_max_left _ _)
  have hjetMajorant : ∀ sign, ∃ B : ℝ, 0 ≤ B ∧
      ∀ c ∈ boundedChildren sign, ∀ word ∈ P.request.derivatives,
        ∀ x : ComplexSpace (n + k), ZeroTargets.terminalOrdinaryProjection x ∈ compact sign →
          ‖complexIndependentJet word
            (fun y => (C.coefficient sign (Function.update ell p c)).value
              (ZeroTargets.terminalOrdinaryProjection y)) x‖ ≤ B := by
    intro sign
    apply ZeroTargets.terminalFiniteCoefficient_jet_majorant
    · exact (hcompact sign).1
    · intro c hc
      have hcset := (boundedChildSet_finite sign).mem_toFinset.mp hc
      exact (hcompact sign).2.2 c (Or.inr hcset.1)
        (by simpa only [Set.mem_Iio] using hcset.2)
  choose jetBoundBySign jetBound_nonnegBySign jetBound_specBySign using hjetMajorant
  let jetBound : ℝ := max (jetBoundBySign true) (jetBoundBySign false)
  have jetBound_nonneg : 0 ≤ jetBound := by
    exact (jetBound_nonnegBySign true).trans (le_max_left _ _)
  have jetBound_spec (sign : Bool) (c : ℝ) (hc : c ∈ boundedChildren sign)
      (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ P.request.derivatives)
      (x : ComplexSpace (n + k)) (hx : ZeroTargets.terminalOrdinaryProjection x ∈ compact sign) :
      ‖complexIndependentJet word
        (fun y => (C.coefficient sign (Function.update ell p c)).value
          (ZeroTargets.terminalOrdinaryProjection y)) x‖ ≤ jetBound := by
    have hbound := jetBound_specBySign sign c hc word hw x hx
    cases sign
    · exact hbound.trans (le_max_right _ _)
    · exact hbound.trans (le_max_left _ _)

  have hmemberRequest (q : ℕ) := P.coupling.selection.request q
  have hmemberCommonStart (q : ℕ) :
      (P.member q).test.geometry.commonStart = (A.test q).geometry.commonStart :=
    uniform_member_property P q
      (fun T => T.geometry.commonStart = (A.test q).geometry.commonStart) rfl
  have hmemberPathStart (q : ℕ) :
      (P.member q).test.path.start = (A.test q).path.start :=
    uniform_member_property P q
      (fun T => T.path.start = (A.test q).path.start) rfl
  have hmemberGeometryConstant (q : ℕ) :
      (P.member q).test.geometry.constant = (A.test q).geometry.constant :=
    uniform_member_property P q
      (fun T => T.geometry.constant = (A.test q).geometry.constant) rfl
  have hmemberEpsilon (q : ℕ) (j : Fin m) :
      (P.member q).test.geometry.epsilon j = (A.test q).geometry.epsilon j :=
    uniform_member_property P q
      (fun T => T.geometry.epsilon j = (A.test q).geometry.epsilon j) rfl

  have hNcut (q : ℕ) (hq : Ncut ≤ q) :
      ∃ cutoff : ZeroTargets.TerminalCutoffReady (P.member q).coupled
          (P.member q).control a (P.member q).coupled.sourcePrecision,
        cutoff.start ≤ (A.test q).workingAnchor ∧
          ZeroTargets.TerminalCutoffAt (P.member q) a cutoff := hcut q hq
  let cutoffChoice : ∀ q (hq : Ncut ≤ q),
      ZeroTargets.TerminalCutoffReady (P.member q).coupled
        (P.member q).control a (P.member q).coupled.sourcePrecision :=
    fun q hq => Classical.choose (hNcut q hq)
  have cutoffChoice_spec (q : ℕ) (hq : Ncut ≤ q) :
      (cutoffChoice q hq).start ≤ (A.test q).workingAnchor ∧
        ZeroTargets.TerminalCutoffAt (P.member q) a (cutoffChoice q hq) :=
    Classical.choose_spec (hNcut q hq)

  let makeInputs : ∀ q, N₀ ≤ q →
      ZeroTargets.TerminalSourceInputs (P.member q) a (packetLastBand_last C) := by
    intro q hq
    have hqcut : Ncut ≤ q := (le_max_left Ncut Nerror).trans hq
    have hqerror : Nerror ≤ q := (le_max_right Ncut Nerror).trans hq
    let Gq := P.member q
    let left : ℝ := (A.test q).workingAnchor + farShift
    have hleftReady : ∀ u, left ≤ u →
      Gq.control.far.threshold.Ready Gq.test.path u := by
      intro u hu
      have hu' : (A.test q).geometry.commonStart + farShift ≤ u := by
        dsimp [left] at hu ⊢
        linarith [hcommon_le_anchor q]
      have hreadyq := farReady q u hu'
      rw [P.coupling.far q]
      exact uniform_member_property P q
        (fun T => P.coupling.control.far.threshold.Ready T.path u) hreadyq
    have hleftError : ∀ u, left ≤ u →
        Gq.test.geometry.error.value u ≤ 1 / 100 := by
      intro u hu
      have huU : Uerror ≤ u := by
        dsimp [left] at hu
        have hanchor := hNerror q hqerror
        linarith [farShift_nonneg]
      have herrorq := herror u huU
      have hbound := A.geometry_error_bound q u (by
        dsimp [left] at hu
        linarith [farShift_nonneg, P.request.backstep_nonnegative])
      exact uniform_member_property P q
        (fun T => T.geometry.error.value u ≤ 1 / 100) (hbound.trans herrorq)
    refine {
      lastFree := lastFree
      last_free := hlastFree
      coefficient_room := ?_
      earlier_room := ?_
      uses := ?_
      budget := budget
      budget_gt := fun sign => (htransitionSpec sign).1
      budget_transition := fun sign => by
        simpa [p, hmemberRequest q] using (htransitionSpec sign).2.1
      compact := compact
      compact_isCompact := fun sign => (hcompact sign).1
      larger_subset := ?_
      compact_domain := fun sign c hc hlt => (hcompact sign).2.2 c hc hlt
      left := left
      left_ready := hleftReady
      left_error := hleftError
      cutoff := cutoffChoice q hqcut
      source_points := (cutoffChoice_spec q hqcut).2
      coefficientBound := coefficientBound
      coefficientBound_nonneg := coefficientBound_nonneg
      coefficient_bound := ?_
      jetBound := jetBound
      jetBound_nonneg := jetBound_nonneg
      jet_bound := ?_
      growth := restrictedGrowth q
      barrierRate := barrierRate
      barrierShift := barrierShift
      barrierRate_pos := barrierRate_pos
      barrierShift_nonneg := barrierShift_nonneg
      barrier := ?_
      envelope := restrictedEnvelope q
      growthShift := growthShift
      growthShift_nonneg := growthShift_nonneg
      growth_ready := ?_
      farShift := farShift
      farShift_nonneg := farShift_nonneg
      far_ready := ?_
      envelopeShift := envelopeShift
      envelopeShift_nonneg := envelopeShift_nonneg
      envelope_ready := ?_
      backShift := backShift
      backShift_nonneg := backShift_nonneg
      back := ?_ }
    · intro sign
      simpa only [hmemberRequest q] using hroom sign
    · intro c hc sign t ht
      have ht' : t ∈ P.request.ordinary.larger := by
        simpa only [hmemberRequest q] using ht
      exact hearlier c hc sign t ht'
    · intro sign
      simpa only [hmemberRequest q] using huses sign
    · intro sign
      simpa only [hmemberRequest q] using (hcompact sign).2.1
    · intro sign c hc hlt x hx
      have hcJ : c ∈ boundedChildren sign := by
        apply (boundedChildSet_finite sign).mem_toFinset.mpr
        refine ⟨hc, ?_⟩
        exact Set.mem_Iio.mpr hlt
      exact coefficientBound_spec sign c hcJ x hx
    · intro sign c hc hlt word hword x hx
      have hcJ : c ∈ boundedChildren sign := by
        apply (boundedChildSet_finite sign).mem_toFinset.mpr
        refine ⟨hc, ?_⟩
        exact Set.mem_Iio.mpr hlt
      have hword' : word ∈ P.request.derivatives := by
        simpa only [hmemberRequest q] using hword
      exact jetBound_spec sign c hcJ word hword' x hx
    · intro i z hz hgood
      cases i
      have hbarrier := uniform_member_property P q
        (fun T => (T.geometry.commonStart + barrierShift ≤ z.re) →
          (∀ sign, signedHeight sign z ≤ (T.geometry.room sign p).good z.re) →
          |(T.path.freeLog z lastFree).im| < Real.pi / 2 ∧
            |(T.path.freeLog z lastFree).re - T.path.referenceLog p z.re| ≤ 1 ∧
            Real.exp (barrierRate * z.re) / 2 *
                (Complex.exp (T.path.freeLog z lastFree)).re ≤
              (Complex.exp (T.path.freeLog z lastFree) *
                Complex.exp ((barrierRate : ℂ) * z)).re ∧
            2 ≤ (Complex.exp (T.path.freeLog z lastFree)).re)
        (barrier q z)
      exact hbarrier hz hgood
    · intro i u hu
      cases i
      have huMember :
          (P.member q).test.geometry.commonStart + growthShift ≤ u := by
        simpa only [SelectedCoupledPrefix.test] using hu
      have hu' : (A.test q).geometry.commonStart + growthShift ≤ u := by
        rw [← hmemberCommonStart q]
        exact huMember
      rw [(restrictedGrowth_spec q).2.2]
      exact uniform_member_property P q
        (fun T => growth.threshold.Ready T.path u) (growthReady q u hu')
    · intro i u hu
      cases i
      have huMember : (P.member q).test.geometry.commonStart + farShift ≤ u := by
        simpa only [SelectedCoupledPrefix.test] using hu
      have hu' : (A.test q).geometry.commonStart + farShift ≤ u := by
        rw [← hmemberCommonStart q]
        exact huMember
      rw [P.coupling.far q]
      exact uniform_member_property P q
        (fun T => P.coupling.control.far.threshold.Ready T.path u) (farReady q u hu')
    · intro i u hu
      cases i
      have huMember : (P.member q).test.geometry.commonStart + envelopeShift ≤ u := by
        simpa only [SelectedCoupledPrefix.test] using hu
      have hu' : (A.test q).geometry.commonStart + envelopeShift ≤ u := by
        rw [← hmemberCommonStart q]
        exact huMember
      rw [(restrictedEnvelope_spec q).2.2]
      exact uniform_member_property P q
        (fun T => envelope.far.threshold.Ready T.path u) (envelopeReady q u hu')
    · intro i v u hv hvu
      cases i
      have hvMember : (P.member q).test.geometry.commonStart < v := by
        simpa only [SelectedCoupledPrefix.test] using hv
      have hv' : (A.test q).geometry.commonStart < v := by
        rw [← hmemberCommonStart q]
        exact hvMember
      have hvu' : v + backShift ≤ u := by simpa using hvu
      have hback' := back q v u hv' hvu'
      exact uniform_member_property P q
        (fun T => 3 * T.path.referenceLog p v ≤ T.path.referenceLog p u) hback'

  let I₀ := makeInputs N₀ le_rfl
  have hI₀Gap : 0 < I₀.globalGap := by
    unfold ZeroTargets.TerminalSourceInputs.globalGap
    have hmin (sign : Bool) :
        0 < (I₀.positiveGaps sign).min'
          ⟨I₀.budget sign - a, Finset.mem_insert_self _ _⟩ := by
      have hmem := Finset.min'_mem (I₀.positiveGaps sign)
        ⟨I₀.budget sign - a, Finset.mem_insert_self _ _⟩
      rcases Finset.mem_insert.mp hmem with heq | hgap
      · rw [heq]
        linarith [I₀.budget_gt sign]
      · obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp hgap
        rw [← heq]
        exact sub_pos.mpr (of_decide_eq_true (Finset.mem_filter.mp hc).2)
    exact lt_min (hmin true) (hmin false)
  have hI₀Margin : 0 < I₀.marginLower := by
    unfold ZeroTargets.TerminalSourceInputs.marginLower
    exact div_pos (mul_pos (Real.exp_pos _)
      ((P.member N₀).test.geometry.epsilon_positive p))
      (by norm_num)
  have hI₀Precision : 0 < I₀.sourcePrecision := by
    unfold ZeroTargets.TerminalSourceInputs.sourcePrecision
    exact lt_min (div_pos (P.member N₀).coupled.sourcePrecision_positive (by norm_num))
      (div_pos (mul_pos hI₀Gap hI₀Margin) (by norm_num))

  let correctionCeiling := Real.log
    (max (ZeroTargets.TerminalSourceInputs.correctionConstant *
      (1 + 2 * P.source.family.commonBound ^ 2) * I₀.defectAmplitude) 1)
  obtain ⟨Ncorrection, hNcorrection⟩ := Filter.eventually_atTop.1
    (P.source.anchors_far.eventually (eventually_ge_atTop correctionCeiling))
  let N := max N₀ Ncorrection

  refine ⟨N, I₀.fieldConstant, I₀.sourcePrecision,
    farShift + I₀.shiftBundle + I₀.backShift + |P.request.safeIntervalLength| + 2,
    envelope.costConstant, hI₀Precision, envelope.costConstant_positive, ?_⟩
  intro q hq
  let I := makeInputs q ((le_max_left N₀ Ncorrection).trans hq)
  have hq₀ : N₀ ≤ q := (le_max_left N₀ Ncorrection).trans hq
  have hqcorrection : Ncorrection ≤ q := (le_max_right N₀ Ncorrection).trans hq
  have hrequest : (P.member q).request = P.request := hmemberRequest q
  have hrequest₀ : (P.member N₀).request = P.request := hmemberRequest N₀
  let Gq := P.member q
  let G₀ := P.member N₀
  have hpathStart : Gq.test.path.start = (A.test q).path.start := hmemberPathStart q
  have hgeometryConstant : Gq.test.geometry.constant = (A.test q).geometry.constant :=
    hmemberGeometryConstant q
  have hcommonStart : Gq.test.geometry.commonStart = (A.test q).geometry.commonStart :=
    hmemberCommonStart q
  have hbudgetEq : I.budget = I₀.budget := rfl
  have hchildrenEq (sign : Bool) : I.boundedChildren sign = I₀.boundedChildren sign := by
    have hfinite : I.boundedChildren_finite sign = I₀.boundedChildren_finite sign :=
      Subsingleton.elim _ _
    change (I.boundedChildren_finite sign).toFinset =
      (I₀.boundedChildren_finite sign).toFinset
    rw [hfinite]
  have hmarginEq : I.marginLower = I₀.marginLower := by
    simp only [ZeroTargets.TerminalSourceInputs.marginLower]
    rw [hmemberEpsilon q p, hmemberEpsilon N₀ p,
      P.source.geometry.epsilon_fixed q p,
      P.source.geometry.epsilon_fixed N₀ p]
  have hcoupledPrecision : Gq.coupled.sourcePrecision = G₀.coupled.sourcePrecision := by
    rw [P.coupling.source_precision_eq q, P.coupling.source_precision_eq N₀]
  have hgapEq : I.globalGap = I₀.globalGap := by
    have hgapSetEq (sign : Bool) : I.positiveGaps sign = I₀.positiveGaps sign := by
      simp [ZeroTargets.TerminalSourceInputs.positiveGaps, hbudgetEq, hchildrenEq]
    have hminEq (sign : Bool) :
        (I.positiveGaps sign).min' ⟨I.budget sign - a, Finset.mem_insert_self _ _⟩ =
          (I₀.positiveGaps sign).min'
            ⟨I₀.budget sign - a, Finset.mem_insert_self _ _⟩ := by
      cases hgapSetEq sign
      rfl
    unfold ZeroTargets.TerminalSourceInputs.globalGap
    rw [hminEq true, hminEq false]
  have hprecisionEq : I.sourcePrecision = I₀.sourcePrecision := by
    simp only [ZeroTargets.TerminalSourceInputs.sourcePrecision]
    rw [hcoupledPrecision, hgapEq, hmarginEq]
  have hgrowthConstant := (restrictedGrowth_spec q).1
  have hgrowthConstant₀ := (restrictedGrowth_spec N₀).1
  have hgrowthBackstep := (restrictedGrowth_spec q).2.1
  have hgrowthBackstep₀ := (restrictedGrowth_spec N₀).2.1
  have henvelopeCost := (restrictedEnvelope_spec q).1
  have henvelopeCost₀ := (restrictedEnvelope_spec N₀).1
  have henvelopeCostEq : I.envelope.costConstant = I₀.envelope.costConstant := by
    rw [henvelopeCost, henvelopeCost₀]
  have hcoupledBound : Gq.coupled.commonBound = G₀.coupled.commonBound := by
    rw [P.coupling.common_bound q, P.coupling.common_bound N₀]
  have hboundsConstant : Gq.coupled.bounds.constant = G₀.coupled.bounds.constant := by
    rw [P.coupling.bounds_constant q, P.coupling.bounds_constant N₀]
  have hsourceCount : Gq.coupled.sourceCount = G₀.coupled.sourceCount := by
    rw [P.coupling.source_count_eq q, P.coupling.source_count_eq N₀]
  have hcoeffBound : I.coefficientBound = I₀.coefficientBound := rfl
  have hjetBound : I.jetBound = I₀.jetBound := rfl
  have hrequestDerivatives : Gq.request.derivatives = G₀.request.derivatives :=
    congrArg PacketRequest.derivatives (hrequest.trans hrequest₀.symm)
  have hfieldConstant : I.fieldConstant = I₀.fieldConstant := by
    simp only [ZeroTargets.TerminalSourceInputs.fieldConstant,
      ZeroTargets.TerminalSourceInputs.terminalConstant,
      ZeroTargets.TerminalSourceInputs.sourceFactor,
      ZeroTargets.TerminalSourceInputs.jetInflation,
      ZeroTargets.TerminalSourceInputs.wordInflation,
      ZeroTargets.TerminalSourceInputs.scaleFactor,
      ZeroTargets.TerminalSourceInputs.childCount,
      ZeroTargets.TerminalSourceInputs.growthSlope]
    rw [hcoupledBound, hboundsConstant, hcoeffBound, hjetBound,
      hgrowthConstant, hgrowthConstant₀, hchildrenEq true, hchildrenEq false,
      hrequestDerivatives]
  have hdefectAmplitude : I.defectAmplitude = I₀.defectAmplitude := by
    simp only [ZeroTargets.TerminalSourceInputs.defectAmplitude,
      ZeroTargets.TerminalSourceInputs.sourceAmplitude,
      ZeroTargets.TerminalSourceInputs.sourceFactor]
    rw [hcoupledBound, hprecisionEq, henvelopeCostEq, hsourceCount]
  have hstrip : I.stripWidth ≤ P.source.family.commonBound ^ 2 := by
    have hgeom := A.geometry_bound q
    have hgeomNonneg := (A.test q).geometry.constant_positive.le
    change (P.member q).test.geometry.constant ^ 2 ≤ P.source.family.commonBound ^ 2
    rw [hgeometryConstant]
    exact pow_le_pow_left₀ hgeomNonneg hgeom 2
  have hIprecision : 0 < I.sourcePrecision := by
    rw [hprecisionEq]
    exact hI₀Precision
  have hsourceAmplitudeNonneg : 0 ≤ I.sourceAmplitude := by
    unfold ZeroTargets.TerminalSourceInputs.sourceAmplitude
      ZeroTargets.TerminalSourceInputs.sourceFactor
    exact mul_nonneg
      (mul_nonneg Gq.coupled.commonBound_positive.le (Real.exp_pos _).le)
      (inv_nonneg.mpr
        (mul_nonneg hIprecision.le I.envelope.costConstant_positive.le))
  have hdefectNonneg : 0 ≤ I.defectAmplitude := by
    unfold ZeroTargets.TerminalSourceInputs.defectAmplitude
    exact mul_nonneg (Nat.cast_nonneg _) hsourceAmplitudeNonneg
  have hcorrectionConstantPos :
      0 < ZeroTargets.TerminalSourceInputs.correctionConstant := by
    unfold ZeroTargets.TerminalSourceInputs.correctionConstant
    exact (Classical.choose_spec
      Hilbert16.Separation.exists_zeroExtendedPathDefect_correction_bound).1
  have hcorrection : I.correctionFloor ≤ correctionCeiling := by
    unfold ZeroTargets.TerminalSourceInputs.correctionFloor correctionCeiling
    apply Real.log_le_log
    · positivity
    · apply max_le_max
      · have hwidth : 1 + 2 * I.stripWidth ≤
            1 + 2 * P.source.family.commonBound ^ 2 := by linarith [hstrip]
        calc
          _ ≤ ZeroTargets.TerminalSourceInputs.correctionConstant *
              (1 + 2 * P.source.family.commonBound ^ 2) * I.defectAmplitude := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hwidth hcorrectionConstantPos.le)
              hdefectNonneg
          _ = ZeroTargets.TerminalSourceInputs.correctionConstant *
              (1 + 2 * P.source.family.commonBound ^ 2) * I₀.defectAmplitude := by
            rw [hdefectAmplitude]
      · exact le_rfl
  have hcommonCorrection : I.correctionFloor ≤ (A.test q).workingAnchor :=
    hcorrection.trans (hNcorrection q hqcorrection)
  have hleftStart : (A.test q).workingAnchor ≤ I.left := by
    change (A.test q).workingAnchor ≤ (A.test q).workingAnchor + farShift
    exact le_add_of_nonneg_right farShift_nonneg
  have hleftEdgeBound : I.leftEdge ≤
      (A.test q).workingAnchor + farShift + 1 := by
    simp only [ZeroTargets.TerminalSourceInputs.leftEdge]
    rw [hpathStart, hcommonStart]
    apply max_le
    apply max_le
    · linarith [hpath_le_anchor q, farShift_nonneg]
    · linarith [hcommon_le_anchor q, farShift_nonneg]
    · have hmember : Gq.test.workingAnchor = (A.test q).workingAnchor :=
        uniform_member_property P q (fun T => T.workingAnchor = (A.test q).workingAnchor) rfl
      refine max_le ?_ ?_
      · change (A.test q).workingAnchor + farShift ≤ _
        linarith
      · rw [hmember]
        linarith [Gq.request.backstep_nonnegative]
  have hleftEdge_ge_anchor : (A.test q).workingAnchor ≤ I.leftEdge :=
    hleftStart.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hinnerBound : I.innerShift ≤ I.leftEdge + I.shiftBundle + I.backShift +
      |P.request.safeIntervalLength| + 1 := by
    simp only [ZeroTargets.TerminalSourceInputs.innerShift]
    have hmax : max (max I.leftEdge (P.member q).test.geometry.commonStart) I.correctionFloor =
        I.leftEdge := by
      have hcommonLeft : (P.member q).test.geometry.commonStart ≤ I.leftEdge := by
        rw [hcommonStart]
        exact (hcommon_le_anchor q).trans hleftEdge_ge_anchor
      calc
        _ = max I.leftEdge I.correctionFloor := by rw [max_eq_left hcommonLeft]
        _ = I.leftEdge := max_eq_left (hcommonCorrection.trans hleftEdge_ge_anchor)
    rw [hmax]
    have hsafeEq : Gq.request.safeIntervalLength = P.request.safeIntervalLength := by
      exact congrArg PacketRequest.safeIntervalLength (hmemberRequest q)
    rw [hsafeEq]
  have hshiftBundle : I.shiftBundle = I₀.shiftBundle := by
    simp only [ZeroTargets.TerminalSourceInputs.shiftBundle]
    rw [(restrictedGrowth_spec q).2.1, (restrictedGrowth_spec N₀).2.1]
  have hbackShiftEq : I.backShift = I₀.backShift := rfl
  have hshiftBundleNonneg : 0 ≤ I₀.shiftBundle := by
    unfold ZeroTargets.TerminalSourceInputs.shiftBundle
    positivity [I₀.growthShift_nonneg, I₀.farShift_nonneg,
      I₀.envelopeShift_nonneg, I₀.barrierShift_nonneg,
      I₀.growth.backstep_nonnegative]
  have hfieldLeftBound : I.fieldLeft ≤
      (A.test q).workingAnchor +
        (farShift + I₀.shiftBundle + I₀.backShift +
          |P.request.safeIntervalLength| + 2) := by
    simp only [ZeroTargets.TerminalSourceInputs.fieldLeft]
    apply max_le
    · linarith [hleftEdgeBound, farShift_nonneg, hshiftBundleNonneg,
        I₀.backShift_nonneg, abs_nonneg P.request.safeIntervalLength]
    · have hinner := hinnerBound
      rw [hshiftBundle, hbackShiftEq] at hinner
      linarith [hleftEdgeBound, farShift_nonneg, hshiftBundleNonneg,
        I₀.backShift_nonneg, abs_nonneg P.request.safeIntervalLength]
  refine ⟨I, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfieldConstant]
  · rw [hprecisionEq]
  · simpa only [ZeroTargets.TerminalSourceInputs.fieldLeft] using hfieldLeftBound
  · have hqcut : Ncut ≤ q :=
      (le_max_left Ncut Nerror).trans ((le_max_left N₀ Ncorrection).trans hq)
    have hcut := (cutoffChoice_spec q hqcut).1
    have hanchorLeft : (A.test q).workingAnchor ≤ I.leftEdge := hleftEdge_ge_anchor
    have hleftEdgeField : I.leftEdge ≤ I.fieldLeft := le_max_left _ _
    exact hcut.trans (hanchorLeft.trans hleftEdgeField)
  · exact henvelopeCost

end Hilbert16.Separation
