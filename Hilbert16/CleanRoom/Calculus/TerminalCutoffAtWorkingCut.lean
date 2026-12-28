import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.Separation.BelowGoodTail
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.Pending.LateFarThreshold
import Hilbert16.Separation.Pending.UniformTerminalCutoff
import Hilbert16.Separation.SecondaryCosine
import Hilbert16.Separation.UniformFamilies
import Hilbert16.ZeroTargets.Pending.TerminalSourceExists
import Hilbert16.ZeroTargets.TerminalSourceInputs
/-! # Terminal cutoffs on selected working windows
Source: `03-separation.tex:91–112,1065–1147,1335–1374`.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

open private uniform_terminal_linear_le_exp_over_poly
  uniform_terminal_stored_at
  uniform_terminal_later_real_le
  uniformTerminalTailProp
  uniformTerminalTailProp_of_heq
  uniformTerminalCosineLogProp
  uniformTerminalCosineLogProp_of_heq
  uniformTerminalAfterProp
  uniformTerminalAfterProp_of_heq
  uniformTerminalSourceErrorProp
  uniformTerminalSourceErrorProp_of_heq
  samePacketPath_from_heq
  uniform_rateExpr_eval_same_referenceLog
  uniformReady_of_samePacketPath
  room_mem_of_test_heq
  uniformTerminalIndexLeLast
  from Hilbert16.Separation.Pending.UniformTerminalCutoff

set_option maxHeartbeats 0 in
theorem exists_terminal_cutoff_atWorkingCut (D : PacketData C) {ell : Space m}
    (P : TerminalWorkingPrefix D (packetLastBand C) ell) (a : ℝ)
    (floor : P.source.StartFloor)
    (hfar : LateFarDominance P.source.family P.coupling.control.far.threshold) :
    ∃ N : ℕ, ∀ q, N ≤ q →
      ∃ cutoff : ZeroTargets.TerminalCutoffReady (P.member q).coupled (P.member q).control a
          (P.member q).coupled.sourcePrecision,
        cutoff.start ≤ (P.source.family.test q).workingAnchor ∧
        ZeroTargets.TerminalCutoffAt (P.member q) a cutoff := by
  classical
  let A := P.source.family
  let G := P.coupling.coupled
  let Q := P.coupling.control
  let last := packetLastBand C
  have hlast : last.val + 1 = m := packetLastBand_last C

  obtain ⟨δ, hδ, hcoeff⟩ := exists_coefficient_tail_tolerance F.coefficient
  let positiveCoeff : Finset (Fin m × Fin m) :=
    (Finset.univ : Finset (Fin m × Fin m)).filter fun t => 0 < F.coefficient t.1 t.2
  let coeffValues := positiveCoeff.image fun t => F.coefficient t.1 t.2
  let coeffMin : ℝ := if h : coeffValues.Nonempty then coeffValues.min' h else 1
  have hcoeffMinPos : 0 < coeffMin := by
    by_cases h : coeffValues.Nonempty
    · rw [show coeffMin = coeffValues.min' h by simp [coeffMin, h]]
      have hmem := Finset.min'_mem coeffValues h
      obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hmem
      rw [← heq]
      exact (Finset.mem_filter.mp ht).2
    · rw [show coeffMin = 1 by simp [coeffMin, h]]
      exact zero_lt_one
  have hcoeffMinLe : ∀ r child, 0 < F.coefficient r child → coeffMin ≤ F.coefficient r child := by
    intro r child hpos
    have hmem : F.coefficient r child ∈ coeffValues :=
      Finset.mem_image.mpr ⟨(r, child), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩, rfl⟩
    have hne : coeffValues.Nonempty := ⟨F.coefficient r child, hmem⟩
    rw [show coeffMin = coeffValues.min' hne by simp [coeffMin, hne]]
    exact Finset.min'_le _ _ hmem

  obtain ⟨eMin, heMin, heps⟩ := exists_common_epsilon_lower Q
  obtain ⟨K, hK, hsec⟩ := exists_secondary_reference_log_bound A
  have hKgap : 0 ≤ 2 * A.commonBound / eMin :=
    div_nonneg (mul_nonneg (by norm_num) A.commonBound_positive.le) heMin.le
  obtain ⟨T, hT1, hscalar⟩ := exists_exp_gap_polynomial_small A.commonBound
    (2 * A.commonBound / eMin) Q.polylogPower A.commonBound_positive hKgap hδ

  let Mbg : ℝ := (P.request.taylorOrder + 2 : ℝ) * A.commonBound
  let Bpow : ℝ := (Q.bufferPower : ℝ)
  let A0 : ℝ := Real.log (1 + |a|) - Real.log (G.sourcePrecision ^ 2 / 2) +
    1 + Bpow * Real.log K + Mbg
  let B0 : ℝ := A.commonBound + Bpow
  have hB0 : 0 ≤ B0 := add_nonneg A.commonBound_positive.le (Nat.cast_nonneg _)
  have hD : 0 < 2 * (A.commonBound + 1) := by
    exact mul_pos (by norm_num) (by linarith [A.commonBound_positive])
  have hlin := uniform_terminal_linear_le_exp_over_poly
    (M := Q.bufferPower + 5) (c := coeffMin) (D := 2 * (A.commonBound + 1))
    (A0 := A0) (B0 := B0) hcoeffMinPos hD hB0
  obtain ⟨Tlin, hTlin⟩ := Filter.eventually_atTop.mp hlin

  have herrorTolPos : 0 < min (min δ (1 / 2))
      (G.sourcePrecision ^ 2 / (2 * (1 + |a|))) := by
    apply lt_min
    · exact lt_min hδ (by norm_num)
    · apply div_pos (sq_pos_of_pos G.sourcePrecision_positive)
      positivity
  let errorTol := min (min δ (1 / 2))
    (G.sourcePrecision ^ 2 / (2 * (1 + |a|)))
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds herrorTolPos))

  let level : ℝ := max A.commonBound (max (max Tlin 1) T)
  have hcommonLevel : A.commonBound ≤ level := le_max_left _ _
  have hTlinLevel : Tlin ≤ level :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have honeLevel : 1 ≤ level := by
    dsimp [level]
    exact (le_max_right Tlin 1).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hTLevel : T ≤ level := by
    dsimp [level]
    exact (le_max_right (max Tlin 1) T).trans (le_max_right _ _)
  let H : RateThreshold m :=
    ⟨(A.threshold.comparisons.filter fun e => e.1.ClockFree).map
      (fun e => (e.1, max e.2 level))⟩
  have hHClockFree : H.ClockFree := by
    intro e he
    rcases List.mem_map.mp he with ⟨e₀, he₀, heq⟩
    rcases List.mem_filter.mp he₀ with ⟨_, hfree⟩
    have hfst : e.1 = e₀.1 := (congrArg Prod.fst heq).symm
    rw [hfst]
    exact of_decide_eq_true hfree
  have hHGate : familyGate A H := by
    intro e he
    rcases List.mem_map.mp he with ⟨e₀, he₀, heq⟩
    rcases List.mem_filter.mp he₀ with ⟨heA, _⟩
    exact ⟨e₀, heA, (congrArg Prod.fst heq).symm⟩
  have hLevel (q : ℕ) (u : ℝ) (e : RateExpression m × ℝ)
      (he : e ∈ A.threshold.comparisons) (hfree : e.1.ClockFree)
      (hready : H.Ready (A.test q).path u) :
      level ≤ e.1.eval (A.test q).path u := by
    have hfiltered : e ∈ A.threshold.comparisons.filter fun x => x.1.ClockFree := by
      simp only [List.mem_filter]
      exact ⟨he, by simpa using hfree⟩
    have hmem : (e.1, max e.2 level) ∈ H.comparisons := by
      simp only [H, List.mem_map]
      exact ⟨e, hfiltered, rfl⟩
    exact (le_max_right _ _).trans (hready _ hmem)

  obtain ⟨Nforward, hforward⟩ := P.source.forward H hHClockFree hHGate
    (P.request.backstep + 1) le_rfl
  obtain ⟨Nfar, hfarH⟩ := hfar H hHClockFree hHGate
  let Herr : RateThreshold m := ⟨[(RateExpression.logarithm last, Real.exp U)]⟩
  have hErrClockFree : Herr.ClockFree := by
    intro e he
    simp only [Herr, List.mem_singleton] at he
    rcases he with rfl
    simp [RateExpression.ClockFree]
  have hErrGate : familyGate A Herr := by
    intro e he
    simp only [Herr, List.mem_singleton] at he
    rcases he with rfl
    obtain ⟨e, he, heq⟩ := A.logarithm_comparisons last
    exact ⟨e, he, heq.symm⟩
  obtain ⟨Nerr, hfarErr⟩ := hfar Herr hErrClockFree hErrGate

  have hstartEventually : ∀ᶠ q : ℕ in atTop,
      U + P.request.backstep + 1 ≤ (A.test q).workingAnchor :=
    P.source.anchors_far.eventually
      (eventually_ge_atTop (U + P.request.backstep + 1))
  obtain ⟨Nstart, hstartEventually⟩ := Filter.eventually_atTop.mp hstartEventually

  have hsmallestLast (q : ℕ) : (A.test q).path.smallestNode = last := by
    apply Fin.ext
    have hsmall := (A.test q).path.smallest_last
    omega

  have hafterFamily (q : ℕ) (u : ℝ) (hf : (A.test q).workingAnchor - P.request.backstep ≤ u)
      (hready : H.Ready (A.test q).path u)
      (herr : A.geometry_error.value u ≤ min δ (1 / 2)) :
      uniformTerminalAfterProp (A.test q) last u a δ T K coeffMin G.sourcePrecision
        A.commonBound Q.bufferPower := by
    have herrq : (A.test q).geometry.error.value u ≤ min δ (1 / 2) :=
      (A.geometry_error_bound q u hf).trans herr
    have hgap (i l : Fin m) (hil : i < l) :
        T ≤ (A.test q).path.referenceLog i u - (A.test q).path.referenceLog l u := by
      obtain ⟨e, he, heq⟩ := A.gap_comparisons i l hil
      have h := hLevel q u e he (by rw [heq]; simp [RateExpression.ClockFree]) hready
      rw [heq] at h
      change level ≤ (A.test q).path.referenceLog i u +
        (-1) * (A.test q).path.referenceLog l u at h
      nlinarith [hTLevel]
    have hlog (j : Fin m) : max Tlin 1 ≤ (A.test q).path.referenceLog j u := by
      obtain ⟨e, he, heq⟩ := A.logarithm_comparisons j
      have h := hLevel q u e he (by rw [heq]; simp [RateExpression.ClockFree]) hready
      rw [heq] at h
      change level ≤ (A.test q).path.referenceLog j u at h
      have hmax : max Tlin 1 ≤ level := by
        dsimp [level]
        exact (le_max_left (max Tlin 1) T).trans (le_max_right _ _)
      exact hmax.trans h
    have hanti : Antitone (fun t => (A.test q).path.referenceLog t u) := by
      intro i l hil
      rcases lt_or_eq_of_le hil with hlt | heq
      · exact sub_nonneg.mp (zero_le_one.trans (hT1.trans (hgap i l hlt)))
      · simp [heq]
    refine ⟨herrq, ?_, ?_, hanti, ?_⟩
    · intro sign j z hzu hz
      have hstart : ((A.test q).geometry.room sign j).start < u := by
        simpa only [(A.test q).geometry.common_start sign j, hzu] using hz.1
      have hspeed : A.commonBound ≤ (A.test q).path.rate j u := by
        obtain ⟨e, he, heq⟩ := A.speed_comparisons j
        have h := hLevel q u e he (by rw [heq]; simp [RateExpression.ClockFree]) hready
        rw [heq] at h
        change level ≤ (A.test q).path.rate j u at h
        exact hcommonLevel.trans h
      have hconstant : (A.test q).geometry.constant ≤ (A.test q).path.rate j u :=
        (A.geometry_bound q).trans hspeed
      have hpos := (A.test q).geometry.rates_positive sign j u hstart
      have hwidth := (A.test q).geometry.angular_width sign j z hz
      rw [hzu] at hwidth
      exact hwidth.trans ((div_le_one hpos).mpr hconstant)
    · intro i l hil
      exact hgap i l hil
    · intro child
      let t := (A.test q).path.referenceLog child u
      have htlin : Tlin ≤ t := (le_max_left _ _).trans (hlog child)
      have ht1 : 1 ≤ t := (le_max_right _ _).trans (hlog child)
      have hLp : (A.test q).path.referenceLog last u ≤ t :=
        hanti (uniformTerminalIndexLeLast hlast child)
      have hcoeffbound :
          (A.test q).geometry.constant + Bpow ≤ B0 := by
        dsimp [B0, Bpow]
        exact add_le_add (A.geometry_bound q) le_rfl
      have hlinear : A0 + ((A.test q).geometry.constant + Bpow) * t ≤
          coeffMin * Real.exp t /
            (2 * (A.commonBound + 1) * (1 + t) ^ (Q.bufferPower + 5)) := by
        have ht0 : 0 ≤ t := by linarith
        calc
          _ ≤ A0 + B0 * t := by nlinarith [hcoeffbound, ht0]
          _ ≤ coeffMin * Real.exp t /
              (2 * (A.commonBound + 1) * (1 + t) ^ (Q.bufferPower + 5)) :=
            hTlin t htlin
      have hstored := uniform_terminal_stored_at (a := a)
        (C := (A.test q).geometry.constant) (B := Bpow) (Mbg := Mbg) (K := K)
        (sf := G.sourcePrecision) (c := coeffMin) (t := t)
        (Lp := (A.test q).path.referenceLog last u)
        (D := 2 * (A.commonBound + 1)) (A0 := A0)
        (B0 := (A.test q).geometry.constant + Bpow)
        (N := Q.bufferPower + 5) rfl rfl
        (A.test q).geometry.constant_positive.le hK hLp G.sourcePrecision_positive hlinear
      simpa [t, A0, Bpow, Mbg] using hstored

  let N : ℕ := max (max Nforward Nstart) (max Nfar Nerr)
  refine ⟨N, ?_⟩
  intro q hq
  have hqForward : Nforward ≤ q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hq
  have hqStart : Nstart ≤ q := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hq
  have hqFar : Nfar ≤ q := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hq
  have hqErr : Nerr ≤ q := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hq
  let start : ℝ := (A.test q).workingAnchor - P.request.backstep
  have hstartAbove : U ≤ start := by
    dsimp [start]
    have hanchor := hstartEventually q hqStart
    linarith
  have hErrorAt (u : ℝ) (hu : U ≤ u) :
      A.geometry_error.value u ≤ min δ (1 / 2) ∧
      A.geometry_error.value u ≤ G.sourcePrecision ^ 2 / (2 * (1 + |a|)) := by
    have hlt := hU u hu
    constructor
    · exact (le_trans hlt.le (min_le_left _ _))
    · exact (le_trans hlt.le (min_le_right _ _))

  have hmemberAfter (u : ℝ) (hafter :
      uniformTerminalAfterProp (A.test q) last u a δ T K coeffMin G.sourcePrecision
        A.commonBound Q.bufferPower) :
      uniformTerminalAfterProp (P.member q).test (packetLastBand C) u a δ T K coeffMin
        (P.member q).coupled.sourcePrecision (P.member q).family.commonBound
        (P.member q).control.bufferPower := by
    have htransport := uniformTerminalAfterProp_of_heq
      (P.coupling.selection.request q) (P.coupling.selection.tests q) hafter
    simpa only [last, TerminalWorkingPrefix.member, P.coupling.source_precision_eq q,
      P.coupling.control_buffer q, P.coupling.family_common_bound q] using htransport

  refine ⟨{
    start := start
    delta := δ
    delta_pos := hδ
    gapLevel := T
    gapLevel_one := hT1
    cosineK := K
    cosineK_one := hK
    coeffMin := coeffMin
    coeffMin_pos := hcoeffMinPos
    coeffMin_le := hcoeffMinLe
    coeff_tail := hcoeff
    tail := ?_
    cosine_log := ?_
    after := ?_ }, ?_, ?_⟩
  · change uniformTerminalTailProp (P.member q).test δ T
    exact uniformTerminalTailProp_of_heq (P.coupling.selection.request q)
      (P.coupling.selection.tests q) (by
        intro sign j child l z hz hjchild hchildl hheight hgood herr hgap
        exact uniform_terminal_later_real_le G Q (i := q) hδ hT1 heMin
          (fun j => heps q j) hscalar hz hjchild hchildl hheight hgood herr hgap)
  · change uniformTerminalCosineLogProp (P.member q).test last K
    exact uniformTerminalCosineLogProp_of_heq (P.coupling.selection.request q)
      (P.coupling.selection.tests q) (by
        intro r child l u hu hr hrl hbefore hanti
        exact hsec q r child l u hu hr hrl hbefore hanti)
  · intro u hu
    have huStart : U ≤ u := hstartAbove.trans hu
    have herror := hErrorAt u huStart
    have hready := hforward q hqForward u (by dsimp [start] at hu; linarith)
    have hafter := hmemberAfter u (hafterFamily q u hu hready herror.1)
    simpa [uniformTerminalAfterProp, TerminalWorkingPrefix.member,
      SelectedCoupledPrefix.test, SelectedCoupledPrefix.family] using hafter
  · change start ≤ (A.test q).workingAnchor
    dsimp [start]
    exact sub_le_self _ P.request.backstep_nonnegative
  · intro sign sourceIndex z hz hready hnonzero
    have hrequest := P.coupling.selection.request q
    have htest := P.coupling.selection.tests q
    let sourceBand := ((P.member q).coupled.packet () sign).sourceBand sourceIndex
    have hzFamily : z ∈ ((A.test q).geometry.room sign sourceBand).domain :=
      room_mem_of_test_heq hrequest htest hz
    have hcommon : (A.test q).geometry.commonStart < z.re := by
      simpa only [(A.test q).geometry.common_start sign sourceBand] using hzFamily.1
    have hpath : (A.test q).path.start < z.re :=
      path_start_lt_of_band_mem (A.test q).geometry hzFamily
    have hsamePath : SamePacketPath (P.member q).test (A.test q) :=
      samePacketPath_from_heq hrequest htest
    have hfarDom : ∀ e ∈ Q.far.threshold.comparisons,
        ∃ t ∈ (P.member q).control.far.threshold.comparisons,
          e.1 = t.1 ∧ e.2 ≤ t.2 := by
      intro e he
      rw [P.coupling.far q]
      exact ⟨e, he, rfl, le_rfl⟩
    have hreadyFar : Q.far.threshold.Ready (A.test q).path z.re :=
      uniformReady_of_samePacketPath hsamePath (P.member q).control.far.threshold
        Q.far.threshold hfarDom z.re hready
    have hreadyH := hfarH q hqFar z.re hcommon hreadyFar
    have hreadyErr := hfarErr q hqErr z.re hcommon hreadyFar
    have hlogLevel : Real.exp U ≤ (A.test q).path.referenceLog last z.re := by
      have h := hreadyErr (RateExpression.logarithm last, Real.exp U) (by simp [Herr])
      simpa only [RateExpression.eval] using h
    rw [← hsmallestLast q, (A.test q).path.smallest_log z.re hpath] at hlogLevel
    have htime : U ≤ z.re := Real.exp_le_exp.mp hlogLevel
    have herr := hErrorAt z.re htime
    have hstrict : (P.member q).test.geometry.error.value z.re ≤
        (P.member q).coupled.sourcePrecision ^ 2 / (2 * (1 + |a|)) := by
      have hfamily : (A.test q).geometry.error.value z.re ≤
          G.sourcePrecision ^ 2 / (2 * (1 + |a|)) :=
        (A.geometry_error_le_of_mem_room hzFamily).trans herr.2
      change uniformTerminalSourceErrorProp (P.member q).test z.re a
        (P.member q).coupled.sourcePrecision
      have htransport := uniformTerminalSourceErrorProp_of_heq hrequest htest hfamily
      simpa only [P.coupling.source_precision_eq q] using htransport
    have herrBase : A.geometry_error.value z.re ≤ min δ (1 / 2) := herr.1
    have hafter := hafterFamily q z.re ((A.test q).cut_le_re_of_mem_room hzFamily) hreadyH herrBase
    have hmember := hmemberAfter z.re hafter
    exact ⟨hstrict, hmember⟩

#print axioms exists_terminal_cutoff_atWorkingCut

end Hilbert16.CleanRoom
