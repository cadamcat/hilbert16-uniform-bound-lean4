import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockFreeFarThreshold
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.TerminalRatioBoundedCutoffEqClock
import Hilbert16.Separation.BackwardWindows
import Hilbert16.Separation.BoundedWindowFacts
import Hilbert16.Separation.CutoffEnvelope
import Hilbert16.Separation.CutoffSlopeRatios
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.OuterLeadingRatios
import Hilbert16.Separation.PointCutoffLog
import Hilbert16.Separation.SecondaryCosine
import Hilbert16.Separation.SourceWindows
/-! # The cutoff at the outer child

Farther rate thresholds pay any fixed positive coefficient, with the same clock.
Source: 03-separation.tex:574–616,690–700.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}


set_option maxHeartbeats 6000000 in
theorem exists_bounded_cutoff_eq_ratio_core_arbitrary_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (far : CoupledFarThreshold G) {v : ℝ} (clock : ClockValuesAtMost far.threshold v)
    (d : ℝ) (hd : 0 < d) :
    ∀ ρ high compc : ℝ, 0 < ρ → 0 < high → 0 < compc →
      ∃ H : CoupledFarThreshold G, ClockValuesAtMost H.threshold v ∧
        (∀ i u, H.threshold.Ready (A.test i).path u → far.threshold.Ready (A.test i).path u) ∧
        ∀ i (hp : 0 < p.val) a, (∃ sign, a ∈ coupledDomain (B.narrowing i).geometry sign p) →
          H.threshold.Ready (A.test i).path a.re →
          precedingSlope (A.test i).path p hp a.re ≤ high →
          (A.test i).path.scale p a.re * precedingSlope (A.test i).path p hp a.re /
              (1 + precedingSlope (A.test i).path p hp a.re) / compc ≤ B.x i a →
          ∀ sourceSign q z, z ∈ coupledDomain (B.narrowing i).geometry sourceSign p →
            ((G.packet i sourceSign).source q).value z ≠ 0 → ρ * B.x i a ≤ B.x i z →
            ∀ (rule : C.Cutoff) (r : Fin m) (hrj : r < (G.packet i sourceSign).sourceBand q)
            (hr : r ∉ Set.range F.freeNode)
            (hbefore : ∀ l, l < (G.packet i sourceSign).sourceBand q → F.coefficient r l = 0)
            (cosineNode : Option (Fin m))
            (hlater : ∀ l, cosineNode = some l → (G.packet i sourceSign).sourceBand q ≤ l),
            ((G.packet i sourceSign).source q).mechanism =
              .cutoff rule r hrj hr hbefore cosineNode hlater →
            0 < F.coefficient r p → (∀ l, l < p → F.coefficient r l = 0) →
            d * Real.exp (precedingGap (A.test i).path p hp a.re) /
              precedingGapSpeed (A.test i).path p hp a.re * B.x i z ≤
                ((G.packet i sourceSign).source q).cost z := by
  intro ρ high compc hρ hhigh hcompc
  have hσ := G.sourcePrecision_positive
  have hC0 := A.commonBound_positive
  set C0 := A.commonBound with hC0def
  set D : ℝ := max 0 (Real.log (compc * B.comparison / ρ)) with hD
  have hD0 : 0 ≤ D := le_max_left _ _
  obtain ⟨δ, T, hδ, hT1, hcoeff, htail⟩ := exists_point_cutoff_log_constants Q
  obtain ⟨acoef, hacoefpos, hacoeff⟩ := exists_positive_coefficient_lower F.coefficient
  obtain ⟨K, hK, hsec⟩ := exists_secondary_reference_log_bound A
  set Cp := (R.taylorOrder + 2 : ℝ) * C0 with hCp
  set Pp := Q.polylogPower with hPp
  set Kp : ℝ := C0 ^ 2 * high * (2 + 2 * D + 2 * Real.log (1 + C0) + 1 +
    2 * (Pp + 1 : ℝ) * Real.log (2 * (Pp + 1 : ℝ))) ^ (Pp + 1) with hKp
  set Bc : ℝ := Cp + 1 + (Q.bufferPower : ℝ) * Real.log K - Real.log G.sourcePrecision +
    |Real.log B.comparison| + |Real.log d| + 1 with hBc
  obtain ⟨Tf, hTf1, hTf⟩ := exists_exp_div_pow_ge_poly_affine acoef (2 * (C0 + 1)) Kp
    (2 + (Q.bufferPower : ℝ)) Bc (Q.bufferPower + 5) (Pp + 1) hacoefpos (by positivity)
  obtain ⟨Lw, hLw0, hwindow⟩ := exists_bounded_window_level Q (D := D) (high := high)
    (T0 := T) (F0 := Tf) hD0 hhigh hT1
  obtain ⟨Ue, hUe⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0:ℝ) < min δ (1 / 2) by positivity)))
  obtain ⟨floor, floorClock, hfloorBase, hfloor⟩ := exists_coupled_threshold_real_floor_clockWithin far clock
    (max Ue (Real.log C0) + 1)
  set level : ℝ := Lw + C0 + 1 with hlevel
  let H := enlargeCoupledFarThresholdClockFree floor level
  refine ⟨H, floorClock.enlargeClockFree _, fun i u h => hfloorBase i u (raiseComparisonThreshold_ready_base h), ?_⟩
  intro i hp a ha hready hslope hxa sourceSign q z hz hnz hx rule r hrj hr hbefore cosineNode hlater
    hmech hpositive hchildbefore
  have hrFloor := raiseComparisonThreshold_ready_base hready
  have hgconst := A.geometry_bound i
  have hgC := (A.test i).geometry.constant_positive
  -- the target
  obtain ⟨asign, hasign⟩ := ha
  have hacommon := commonStart_lt_of_coupledDomain_mem (A.test i).geometry
    ((B.narrowing i).coupled_subset asign hasign)
  have hastart : (A.test i).path.start < a.re := (A.test i).geometry.path_start.trans_lt hacommon
  have hau : max Ue (Real.log C0) + 1 < a.re := hfloor i a.re hastart.le hrFloor
  have hfpa : level ≤ (A.test i).path.referenceLog p a.re := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
    have h := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
    rw [hexpr] at h
    exact h
  have hgapa : ∀ (j l : Fin m), j < l →
      level ≤ (A.test i).path.referenceLog j a.re - (A.test i).path.referenceLog l a.re := by
    intro j l hjl
    obtain ⟨e, he, hexpr⟩ := A.gap_comparisons j l hjl
    have h := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
    rw [hexpr] at h
    dsimp only [RateExpression.eval] at h
    linarith
  set qq := previousLevel p hp with hqq
  have hqqp : qq < p := by change p.val - 1 < p.val; omega
  set g0 := precedingGap (A.test i).path p hp a.re with hg0
  set g0' := precedingGapSpeed (A.test i).path p hp a.re with hg0'
  have hg0level : level ≤ g0 := hgapa qq p hqqp
  have hstarta : ((A.test i).geometry.room true qq).start < a.re := by
    rw [(A.test i).geometry.common_start]; exact hacommon
  have hg0'pos : 0 < g0' := by
    have := (A.test i).geometry.real_rate_order true qq qq p a.re hstarta hqqp
    change 0 < (A.test i).path.rate qq a.re - (A.test i).path.rate p a.re
    linarith
  have hg0'1 : 1 ≤ g0' := by
    have hlow := ((A.test i).geometry.real_gap_bounds true qq qq p a.re hstarta hqqp).1
    have : g0 / (A.test i).geometry.constant ≤ g0' := hlow
    have h2 : 1 ≤ g0 / (A.test i).geometry.constant := by
      rw [le_div_iff₀ hgC]; linarith
    linarith
  have hΛpa : 0 < (A.test i).path.rate p a.re := rate_pos_of_commonStart_lt _ p hacommon
  set r0 := precedingSlope (A.test i).path p hp a.re with hr0
  have hr0eq : r0 = g0' / (A.test i).path.rate p a.re := rfl
  have hr0pos : 0 < r0 := by rw [hr0eq]; exact div_pos hg0'pos hΛpa
  -- the source and the drop
  have hzfull : z ∈ B.domain i := ⟨sourceSign, hz⟩
  have hzo := (B.narrowing i).coupled_subset sourceSign hz
  have hzcommon := commonStart_lt_of_coupledDomain_mem (A.test i).geometry hzo
  have hxz : B.x i z ≤ B.comparison * (A.test i).path.scale p z.re :=
    B.barrier_bound i z (subset_closure hzfull)
  have hcompB := B.comparison_positive
  have hdrop : (A.test i).path.referenceLog p a.re - (A.test i).path.referenceLog p z.re ≤
      D + Real.log ((1 + r0) / r0) := by
    have h0 : ρ * ((A.test i).path.scale p a.re * r0 / (1 + r0) / compc) ≤
        B.comparison * (A.test i).path.scale p z.re := by
      have := mul_le_mul_of_nonneg_left hxa hρ.le
      linarith
    simp only [FreePath.scale] at h0
    have h1 : Real.exp ((A.test i).path.referenceLog p a.re) * (ρ * r0) ≤
        compc * B.comparison * (1 + r0) * Real.exp ((A.test i).path.referenceLog p z.re) := by
      have := mul_le_mul_of_nonneg_left h0 (by positivity : (0:ℝ) ≤ compc * (1 + r0))
      have heq : compc * (1 + r0) * (ρ * (Real.exp ((A.test i).path.referenceLog p a.re) * r0 /
          (1 + r0) / compc)) = Real.exp ((A.test i).path.referenceLog p a.re) * (ρ * r0) := by
        field_simp
      linarith
    have h2 : Real.exp ((A.test i).path.referenceLog p a.re - (A.test i).path.referenceLog p z.re) ≤
        compc * B.comparison * (1 + r0) / (ρ * r0) := by
      rw [Real.exp_sub, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      linarith
    have h3 := (Real.le_log_iff_exp_le (by positivity)).mpr h2
    have heq : compc * B.comparison * (1 + r0) / (ρ * r0) =
        (compc * B.comparison / ρ) * ((1 + r0) / r0) := by field_simp
    rw [heq, Real.log_mul (by positivity) (by positivity)] at h3
    have := le_max_right 0 (Real.log (compc * B.comparison / ρ))
    linarith
  obtain ⟨_, hgapz, hfpz, _⟩ := hwindow i hp a.re z.re hacommon hzcommon (by linarith)
    (fun j l hjl => by linarith [hgapa j l hjl]) hslope hdrop
  -- point controls at the source
  have hzu : max Ue (Real.log C0) ≤ z.re := by linarith
  have herrz : (A.test i).geometry.error.value z.re ≤ min δ (1 / 2) :=
    ((A.geometry_error_bound i z.re ((A.test i).cut_lt_of_commonStart_lt hzcommon).le).trans (hUe z.re ((le_max_left _ _).trans hzu)).le)
  have hband := (G.packet i sourceSign).source_in_band q hnz
  have him : |z.im| ≤ 1 := abs_im_le_one_of_band hband ((le_max_right _ _).trans hzu)
  have horderz := antitone_referenceLog_of_adjacent (A.test i).path z.re
    (fun j hj => by
      have := hgapz j ⟨j.val + 1, hj⟩ (by change j.val < j.val + 1; omega)
      linarith)
  have hready_z := (B.far).packet_ready i z.re (B.ready i z hzfull)
  have hcost := point_cutoff_cost_ge Q hδ hcoeff htail hacoefpos hacoeff hK hsec hmech hpositive
    hchildbefore hzo hready_z hnz him herrz (fun l hcl => hgapz p l hcl) horderz
  -- the target gap is polynomial in the outer logarithm at the source
  set fp := (A.test i).path.referenceLog p z.re with hfpdef
  have hfp0 : 0 ≤ fp := by
    have := (A.test i).geometry.reference_positive true p p z.re
      (by rw [(A.test i).geometry.common_start]; exact hzcommon)
    linarith
  have hg0poly : g0 ≤ Kp * (1 + fp) ^ (Pp + 1) :=
    precedingGap_le_poly_of_drop (A.test i).geometry hp hgconst (Q.polylog_bound i) hhigh hD0
      hacommon hfp0 hg0'1 hslope hdrop
  have hscalar := hTf fp hfpz
  have hexpo : g0 + fp + Real.log B.comparison + Real.log d ≤ Real.log G.sourcePrecision +
      (acoef * (A.test i).path.scale p z.re /
          (2 * (A.commonBound + 1) * (1 + fp) ^ (Q.bufferPower + 5)) - Cp) - 1 -
      (Q.bufferPower : ℝ) * (fp + Real.log K) := by
    have hsc : (A.test i).path.scale p z.re = Real.exp fp := rfl
    rw [hsc]
    have habs := le_abs_self (Real.log B.comparison)
    have hdabs := le_abs_self (Real.log d)
    have heq : acoef * Real.exp fp / (2 * (A.commonBound + 1) * (1 + fp) ^ (Q.bufferPower + 5)) =
        acoef * Real.exp fp / (2 * (C0 + 1) * (1 + fp) ^ (Q.bufferPower + 5)) := rfl
    rw [heq]
    linarith
  have hg0'inv : 1 * Real.exp g0 / g0' ≤ Real.exp g0 := by
    rw [one_mul, div_le_iff₀ hg0'pos]
    exact le_mul_of_one_le_right (Real.exp_pos _).le hg0'1
  have hbarrier : 1 * Real.exp g0 / g0' * B.x i z ≤ Real.exp g0 * (B.comparison * Real.exp fp) :=
        mul_le_mul hg0'inv hxz (le_trans (mul_pos hρ (B.positive i a ⟨_, hasign⟩)).le hx)
          (Real.exp_pos _).le
  calc d * Real.exp g0 / g0' * B.x i z = d * (1 * Real.exp g0 / g0' * B.x i z) := by ring
    _ ≤ d * (Real.exp g0 * (B.comparison * Real.exp fp)) := mul_le_mul_of_nonneg_left hbarrier hd.le
    _ = Real.exp (g0 + fp + Real.log B.comparison + Real.log d) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hcompB, Real.exp_log hd]; ring
    _ ≤ _ := (Real.exp_le_exp.mpr hexpo).trans hcost

#print axioms exists_bounded_cutoff_eq_ratio_core_arbitrary_clockWithin

end Hilbert16.CleanRoom
