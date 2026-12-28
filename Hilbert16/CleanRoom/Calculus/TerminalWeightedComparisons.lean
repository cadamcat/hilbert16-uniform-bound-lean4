import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AbsoluteCentralComparisons
import Hilbert16.CleanRoom.Calculus.AbsoluteFringeComparisons
import Hilbert16.CleanRoom.Calculus.ClockFreeFarThreshold
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.TerminalCutoffClock
import Hilbert16.CleanRoom.Calculus.TerminalInnerComparisonClock
import Hilbert16.Separation.BandComparisons
import Hilbert16.Separation.BranchAvoidance
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CutoffEnvelope
import Hilbert16.Separation.FringeComparisons
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.OuterPacket
import Hilbert16.Separation.OuterPhase
import Hilbert16.Separation.SourceEscape
import Hilbert16.Separation.TargetComparisons
/-! # Clock bounds of the source-ratio geometry

The adjacent-band estimates and the outer proxy comparisons use the same
anchor-clock allowance as the source and the proxy. The remaining
conditions raise only logarithms, rates and adjacent gaps.
Source: `03-separation.tex:91–112,521–596,1335–1427`.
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

/-- A nonnegative level on the gap comparisons puts the reference
logarithms in decreasing order throughout the family. -/
theorem referenceLog_antitone_of_clockFree_ready (base : CoupledFarThreshold G)
    {level : ℝ} (hlevel : 0 ≤ level) {i : ι} {u : ℝ}
    (hready : (enlargeCoupledFarThresholdClockFree base level).threshold.Ready (A.test i).path u) :
    Antitone (fun l => (A.test i).path.referenceLog l u) := by
  intro r l hrl
  rcases lt_or_eq_of_le hrl with hrl | rfl
  · obtain ⟨e, he, same⟩ := A.gap_comparisons r l hrl
    have hgap := enlargeClockFree_level hready he (by rw [same]; trivial)
    rw [same] at hgap
    dsimp only [RateExpression.eval] at hgap
    linarith
  · exact le_rfl

/-- The adjacent determinations satisfy the fringe estimate on the inherited clock. -/
theorem exists_adjacent_band_fringe_estimate_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G)
    {v : ℝ} (clock : ClockValuesAtMost Q.far.threshold v) :
    ∃ (far : CoupledFarThreshold G) (D : ℝ), 0 < D ∧ ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j : Fin m) (hj : j < p) (r : Fin m) z,
        z ∈ ((A.test i).geometry.room sign j).fringe → p.val ≤ r.val + 1 →
        far.threshold.Ready (A.test i).path z.re →
        ‖((A.test i).geometry.determination sign j).logarithm r z -
          ((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).logarithm r z‖ ≤
            G.bounds.constant * Real.exp (D * (A.test i).path.referenceLog p z.re -
              G.bounds.fringePrecision *
                (((A.test i).geometry.determination sign j).scale j z).re) ∧
        (p ≤ r → ‖((A.test i).geometry.determination sign j).scale r z -
          ((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).scale r z‖ ≤
            G.bounds.constant * Real.exp (D * (A.test i).path.referenceLog p z.re -
              G.bounds.fringePrecision *
                (((A.test i).geometry.determination sign j).scale j z).re)) := by
  obtain ⟨D, hD, hmultiplier⟩ := exists_band_difference_multiplier F
  obtain ⟨base, baseClock, hbase, herror⟩ := exists_coupled_threshold_error_and_height_clockWithin Q.far clock zero_lt_one
  let far := enlargeCoupledFarThresholdClockFree base 1
  refine ⟨far, D, hD, baseClock.enlargeClockFree _, fun i u h => hbase i u (raiseComparisonThreshold_ready_base h), ?_⟩
  intro i sign j hj r z hz hpr hready
  have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
  let next : Fin m := ⟨j.val + 1, hjnext⟩
  have hz' : z ∈ ((A.test i).geometry.room sign next).domain :=
    (A.test i).geometry.fringe_overlap sign j hjnext hz
  have hnextp : next ≤ p := by
    change j.val + 1 ≤ p.val
    exact Nat.succ_le_of_lt hj
  set K := G.bounds.constant * Real.exp (-G.bounds.fringePrecision *
    (((A.test i).geometry.determination sign j).scale j z).re) with hK
  have hbackground (l : Fin m) (_hrl : r ≤ l) :
      ‖((A.test i).geometry.determination sign j).background z l -
        ((A.test i).geometry.determination sign next).background z l‖ ≤ K := by
    have h := G.bounds.background_fringe i sign j hjnext l z hz (far.packet_ready i z.re hready)
    rw [(E i).background_identity sign j l z hz.1,
      (E i).background_identity sign next l z hz'] at h
    exact h
  obtain ⟨hlog, hscale⟩ := hmultiplier (A.test i).path (A.test i).geometry sign sign j next p r r z
    K hz.1 hz' hj.le hnextp hpr le_rfl
    (referenceLog_antitone_of_clockFree_ready base zero_le_one hready)
    (herror i z.re (raiseComparisonThreshold_ready_base hready)
      ((A.test i).geometry.commonStart_lt_of_mem_room hz.1)).1
    (mul_nonneg G.bounds.constant_positive.le (Real.exp_pos _).le) hbackground
  have heq : Real.exp (D * (A.test i).path.referenceLog p z.re) * K =
      G.bounds.constant * Real.exp (D * (A.test i).path.referenceLog p z.re -
        G.bounds.fringePrecision * (((A.test i).geometry.determination sign j).scale j z).re) := by
    rw [hK, sub_eq_add_neg, Real.exp_add, neg_mul]
    ring
  exact ⟨hlog.trans_eq heq, fun h => (hscale h).trans_eq heq⟩

/-- The two adjacent determinations agree within one on a suitably late fringe. -/
theorem exists_adjacent_band_fringe_unit_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G)
    {v : ℝ} (clock : ClockValuesAtMost Q.far.threshold v) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j : Fin m) (hj : j < p) (r : Fin m) z,
        z ∈ ((A.test i).geometry.room sign j).fringe → p.val ≤ r.val + 1 →
        far.threshold.Ready (A.test i).path z.re →
        ‖((A.test i).geometry.determination sign j).logarithm r z -
          ((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).logarithm r z‖ ≤ 1 ∧
        (p ≤ r → ‖((A.test i).geometry.determination sign j).scale r z -
          ((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).scale r z‖ ≤ 1) := by
  obtain ⟨base, D, hD, baseClock, hbase, hestimate⟩ := exists_adjacent_band_fringe_estimate_clockWithin G Q clock
  have hprec := G.bounds.fringePrecision_positive
  have hK0 := G.bounds.constant_positive
  have hC0 := A.commonBound_positive
  obtain ⟨T, hT1, hT⟩ := exists_exp_div_pow_ge_affine G.bounds.fringePrecision A.commonBound D
    |Real.log G.bounds.constant| 5 hprec hC0
  let far := enlargeCoupledFarThresholdClockFree base T
  refine ⟨far, baseClock.enlargeClockFree _, fun i u h => hbase i u (raiseComparisonThreshold_ready_base h), ?_⟩
  intro i sign j hj r z hz hpr hready
  have hready0 := raiseComparisonThreshold_ready_base hready
  obtain ⟨hlog, hscale⟩ := hestimate i sign j hj r z hz hpr hready0
  have horder := referenceLog_antitone_of_clockFree_ready base (zero_le_one.trans hT1) hready
  have hfj : T ≤ (A.test i).path.referenceLog j z.re := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons j
    have h := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
    rw [hexpr] at h
    exact h
  set fj := (A.test i).path.referenceLog j z.re with hfjdef
  have hfj1 : 1 ≤ fj := hT1.trans hfj
  have hfpj : (A.test i).path.referenceLog p z.re ≤ fj := horder hj.le
  -- the owning real part is large below the own side
  have hbuffer := (A.test i).geometry.inward_buffer sign j z hz.1 hz.2.2
  have hsum : 0 ≤ (A.test i).geometry.sideWeight * ∑ l ∈ Finset.univ.filter (j < ·),
      (((A.test i).geometry.determination sign j).scale l z).re := by
    apply mul_nonneg (A.test i).geometry.sideWeight_positive.le
    exact Finset.sum_nonneg fun l hl =>
      (scale_re_pos_on_band (A.test i).geometry (Finset.mem_filter.mp hl).2.le hz.1).le
  have hpow : Real.rpow fj ((A.test i).geometry.sidePower + 1) ≤ (1 + fj) ^ 5 := by
    calc Real.rpow fj ((A.test i).geometry.sidePower + 1) ≤ Real.rpow fj (5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hfj1 (by linarith [(A.test i).geometry.sidePower_upper])
      _ = fj ^ 5 := by norm_num
      _ ≤ (1 + fj) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) _
  have hden : (A.test i).geometry.constant * Real.rpow fj ((A.test i).geometry.sidePower + 1) ≤
      A.commonBound * (1 + fj) ^ 5 :=
    mul_le_mul (A.geometry_bound i) hpow (Real.rpow_pos_of_pos (by linarith) _).le hC0.le
  have hlower : Real.exp fj / (A.commonBound * (1 + fj) ^ 5) ≤
      (((A.test i).geometry.determination sign j).scale j z).re := by
    have h1 : Real.exp fj / (A.commonBound * (1 + fj) ^ 5) ≤
        (A.test i).path.scale j z.re / ((A.test i).geometry.constant *
          Real.rpow fj ((A.test i).geometry.sidePower + 1)) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le
        (mul_pos (A.test i).geometry.constant_positive (Real.rpow_pos_of_pos (by linarith) _)) hden
    linarith
  have hT' := hT fj hfj
  have hexponent : D * (A.test i).path.referenceLog p z.re -
      G.bounds.fringePrecision * (((A.test i).geometry.determination sign j).scale j z).re ≤
        -Real.log G.bounds.constant := by
    have h1 := mul_le_mul_of_nonneg_left hlower hprec.le
    have h2 := mul_le_mul_of_nonneg_left hfpj hD.le
    have h3 : G.bounds.fringePrecision * (Real.exp fj / (A.commonBound * (1 + fj) ^ 5)) =
        G.bounds.fringePrecision * Real.exp fj / (A.commonBound * (1 + fj) ^ 5) := by ring
    have h4 := neg_abs_le (Real.log G.bounds.constant)
    have h5 := le_abs_self (Real.log G.bounds.constant)
    linarith
  have hunit : G.bounds.constant * Real.exp (D * (A.test i).path.referenceLog p z.re -
      G.bounds.fringePrecision * (((A.test i).geometry.determination sign j).scale j z).re) ≤ 1 := by
    calc _ ≤ G.bounds.constant * Real.exp (-Real.log G.bounds.constant) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent) hK0.le
      _ = 1 := by rw [Real.exp_neg, Real.exp_log hK0]; field_simp
  exact ⟨hlog.trans hunit, fun h => (hscale h).trans hunit⟩

/-- Central targets compare to the outer reference scale with the inherited clock. -/
theorem exists_proxy_central_comparisons_explicit_clockWithin (B : CoupledProxyFamily G)
    {v : ℝ} (clock : ClockValuesAtMost B.far.threshold v) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u →
        B.far.threshold.Ready (A.test i).path u) ∧
      ∀ i a, a ∈ centralCoupledTargets B i →
        far.threshold.Ready (A.test i).path a.re →
        (A.test i).path.scale p a.re / proxyCentralComparison B.comparison ≤ B.x i a ∧
          B.x i a ≤ proxyCentralComparison B.comparison * (A.test i).path.scale p a.re := by
  set W' : ℝ := |B.sideWeight| with hW'
  obtain ⟨err, errClock, herrBase, herr⟩ := exists_coupled_threshold_error_and_height_clockWithin B.far clock zero_lt_one
  obtain ⟨Ub, hUb⟩ := eventually_atTop.mp (B.error.tends_zero.eventually (gt_mem_nhds one_pos))
  obtain ⟨floor, floorClock, hfloorBase, hfloor⟩ := exists_coupled_threshold_real_floor_clockWithin err errClock Ub
  set level : ℝ := max 4 (Real.log (8 * W' * (m : ℝ) * Real.exp 4 + 1)) with hlevel
  let far := enlargeCoupledFarThresholdClockFree floor level
  refine ⟨far, floorClock.enlargeClockFree _, fun i u h => herrBase i u (hfloorBase i u (raiseComparisonThreshold_ready_base h)), ?_⟩
  unfold proxyCentralComparison
  intro i a ha hready
  have hdom : a ∈ B.domain i := ha.1
  have hrFloor := raiseComparisonThreshold_ready_base hready
  have hrErr := hfloorBase i _ hrFloor
  obtain ⟨sign, hsign⟩ := hdom
  have hstart : (A.test i).path.start < a.re :=
    path_start_lt_of_coupledDomain_mem _ ((B.narrowing i).coupled_subset sign hsign)
  have heG : (A.test i).geometry.error.value a.re ≤ 1 := (herr i a.re hrErr
    ((A.test i).geometry.commonStart_lt_of_mem_coupledDomain ((B.narrowing i).coupled_subset sign hsign))).1
  have heB : B.error.value a.re ≤ 1 :=
    (hUb a.re (hfloor i a.re hstart.le hrFloor).le).le
  have hdom : a ∈ B.domain i := ha.1
  set fp := (A.test i).path.referenceLog p a.re with hfp
  have hfplevel : level ≤ fp := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
    have h := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
    rw [hexpr] at h
    exact h
  have hfp4 : 4 ≤ fp := (le_max_left _ _).trans hfplevel
  -- the leading term
  have hwlow := proxy_logarithm_re_lower B le_rfl hdom
  have hwlow' : fp - 2 ≤ (B.logarithm i p a).re := by linarith
  have hSp : B.scale i p a = Complex.exp (B.logarithm i p a) :=
    (B.lifted_identity i p a le_rfl hdom).symm
  have hcos : 1 / 2 ≤ Real.cos (B.logarithm i p a).im := by
    have hπ := Real.pi_pos
    have habs := ha.2
    rw [← Real.cos_abs]
    calc (1 : ℝ) / 2 ≤ Real.cos (Real.pi / 4) := by
          rw [Real.cos_pi_div_four]
          have : (1 : ℝ) < Real.sqrt 2 := by
            rw [show (1 : ℝ) = Real.sqrt 1 by simp]
            exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          linarith
      _ ≤ Real.cos |(B.logarithm i p a).im| :=
          Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) habs
  have hSpre : Real.exp (B.logarithm i p a).re / 2 ≤ (B.scale i p a).re := by
    rw [hSp, Complex.exp_re]
    have := mul_le_mul_of_nonneg_left hcos (Real.exp_pos (B.logarithm i p a).re).le
    linarith
  have hSpnorm : ‖B.scale i p a‖ = Real.exp (B.logarithm i p a).re := by
    rw [hSp, Complex.norm_exp]
  -- the fractional term
  have hwnorm : fp / 2 ≤ ‖B.logarithm i p a‖ :=
    le_trans (by linarith) (hwlow'.trans (Complex.re_le_norm _))
  have hthird : ‖B.scale i p a / Complex.exp (((B.narrowing i).geometry.sidePower : ℂ) *
      Complex.log (B.logarithm i p a))‖ ≤ Real.exp (B.logarithm i p a).re / 4 := by
    have hw1 : 1 ≤ ‖B.logarithm i p a‖ := by linarith
    refine (norm_div_exp_mul_log_le (B.narrowing i).geometry.sidePower_lower hw1).trans ?_
    rw [hSpnorm]
    have hsq : 4 ≤ ‖B.logarithm i p a‖ ^ 2 := by nlinarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := Real.exp_pos (B.logarithm i p a).re
    nlinarith
  -- the later terms
  have hW0 : 0 ≤ W' := abs_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hgap : ∀ l : Fin m, p < l →
      8 * Real.exp 2 * (W' * (m : ℝ)) * ‖B.scale i l a‖ ≤ Real.exp fp := by
    intro l hpl
    have hup := proxy_logarithm_re_upper B hpl.le hdom
    have hSl : ‖B.scale i l a‖ = Real.exp (B.logarithm i l a).re := by
      rw [← B.lifted_identity i l a hpl.le hdom, Complex.norm_exp]
    obtain ⟨e, he, hexpr⟩ := A.gap_comparisons p l hpl
    have h := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
    rw [hexpr] at h
    dsimp only [RateExpression.eval] at h
    set fl := (A.test i).path.referenceLog l a.re with hfl
    have hlog : Real.log (8 * W' * (m : ℝ) * Real.exp 4 + 1) ≤ fp - fl := by
      have := (le_max_right _ _).trans h
      linarith
    have hpos : 0 < 8 * W' * (m : ℝ) * Real.exp 4 + 1 := by positivity
    have hexp : 8 * W' * (m : ℝ) * Real.exp 4 ≤ Real.exp (fp - fl) := by
      have := Real.exp_le_exp.mpr hlog
      rw [Real.exp_log hpos] at this
      linarith
    have hl : ‖B.scale i l a‖ ≤ Real.exp fl * Real.exp 2 := by
      rw [hSl, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have he4 : Real.exp 2 * Real.exp 2 = Real.exp 4 := by rw [← Real.exp_add]; norm_num
    have hsplit : Real.exp (fp - fl) * Real.exp fl = Real.exp fp := by
      rw [← Real.exp_add]; congr 1; ring
    calc 8 * Real.exp 2 * (W' * (m : ℝ)) * ‖B.scale i l a‖ ≤
        8 * Real.exp 2 * (W' * (m : ℝ)) * (Real.exp fl * Real.exp 2) :=
          mul_le_mul_of_nonneg_left hl (by positivity)
      _ = 8 * W' * (m : ℝ) * (Real.exp 2 * Real.exp 2) * Real.exp fl := by ring
      _ = 8 * W' * (m : ℝ) * Real.exp 4 * Real.exp fl := by rw [he4]
      _ ≤ Real.exp (fp - fl) * Real.exp fl :=
          mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
      _ = Real.exp fp := hsplit
  have hmpos : (0 : ℝ) < m := by have := p.isLt; exact_mod_cast (show 0 < m by omega)
  have hsum : 8 * Real.exp 2 * W' * ∑ l ∈ Finset.univ.filter (p < ·), ‖B.scale i l a‖ ≤
      Real.exp fp := by
    have hS : ∑ l ∈ Finset.univ.filter (p < ·), 8 * Real.exp 2 * (W' * (m : ℝ)) * ‖B.scale i l a‖ ≤
        ∑ _l ∈ Finset.univ.filter (p < ·), Real.exp fp :=
      Finset.sum_le_sum fun l hl => hgap l (Finset.mem_filter.mp hl).2
    rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hS
    have hcard : ((Finset.univ.filter (p < ·)).card : ℝ) ≤ m := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (p < ·)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have hS' : (m : ℝ) * (8 * Real.exp 2 * W' * ∑ l ∈ Finset.univ.filter (p < ·), ‖B.scale i l a‖) ≤
        (m : ℝ) * Real.exp fp := by
      have := mul_le_mul_of_nonneg_right hcard (Real.exp_pos fp).le
      linarith
    exact le_of_mul_le_mul_left hS' hmpos
  -- assemble
  have hW : (B.narrowing i).geometry.sideWeight ≤ W' :=
    (B.side_weight_bound i).trans (le_abs_self _)
  have hW0' : 0 ≤ (B.narrowing i).geometry.sideWeight :=
    (B.narrowing i).geometry.sideWeight_positive.le
  have hlow := re_sub_mul_sum_sub_ge (s := fun l => B.scale i l a) (B.scale i p a)
    (B.scale i p a / Complex.exp (((B.narrowing i).geometry.sidePower : ℂ) *
      Complex.log (B.logarithm i p a))) hW0' (Finset.univ.filter (p < ·))
  have hxdef : B.x i a = (B.scale i p a - ((B.narrowing i).geometry.sideWeight : ℂ) *
      ∑ l ∈ Finset.univ.filter (p < ·), B.scale i l a -
        B.scale i p a / Complex.exp (((B.narrowing i).geometry.sidePower : ℂ) *
          Complex.log (B.logarithm i p a))).re := rfl
  have hsumW : (B.narrowing i).geometry.sideWeight *
      ∑ l ∈ Finset.univ.filter (p < ·), ‖B.scale i l a‖ ≤ Real.exp fp / (8 * Real.exp 2) := by
    rw [le_div_iff₀ (by positivity)]
    have hs0 : 0 ≤ ∑ l ∈ Finset.univ.filter (p < ·), ‖B.scale i l a‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    have := mul_le_mul_of_nonneg_right hW hs0
    nlinarith [Real.exp_pos 2]
  have hlead : Real.exp fp / Real.exp 2 ≤ Real.exp (B.logarithm i p a).re := by
    rw [div_le_iff₀ (Real.exp_pos 2), ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hxlow : Real.exp fp / (8 * Real.exp 2) ≤ B.x i a := by
    rw [hxdef]
    refine le_trans ?_ hlow
    have h8 : Real.exp fp / (8 * Real.exp 2) = Real.exp fp / Real.exp 2 / 4 -
        Real.exp fp / (8 * Real.exp 2) := by field_simp; ring
    rw [h8]
    linarith
  have hcomp : 8 * Real.exp 2 ≤ max B.comparison (8 * Real.exp 2) := le_max_right _ _
  constructor
  · change Real.exp fp / max B.comparison (8 * Real.exp 2) ≤ B.x i a
    exact (div_le_div_of_nonneg_left (Real.exp_pos fp).le (by positivity) hcomp).trans hxlow
  · exact (B.barrier_bound i a (subset_closure hdom)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

set_option maxHeartbeats 1500000 in
/-- The positive barrier compares to the scale and slope on the preceding fringe. -/
theorem exists_proxy_fringe_comparisons_absolute_clockWithin (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) {v : ℝ} (clock : ClockValuesAtMost B.far.threshold v)
    (controlClock : ClockValuesAtMost Q.far.threshold v) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u →
        B.far.threshold.Ready (A.test i).path u) ∧
      ∀ comparison, proxyFringeComparison ≤ comparison →
        ∀ i sign (hp : 0 < p.val) a,
          a ∈ precedingFringeTargets B i sign hp → far.threshold.Ready (A.test i).path a.re →
          let r := precedingSlope (A.test i).path p hp a.re
          let expected := (A.test i).path.scale p a.re * r / (1 + r)
          expected / comparison ≤ B.x i a ∧ B.x i a ≤ comparison * expected ∧
            (B.scale i p a).re / comparison ≤ B.x i a ∧
              B.x i a ≤ comparison * (B.scale i p a).re := by
  have hC0 := A.commonBound_positive
  set W' : ℝ := |B.sideWeight| with hW'
  have hW'0 : 0 ≤ W' := abs_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  set P := Q.polylogPower
  set εs : ℝ := ∑ j, Q.epsilon j with hεs
  have hεs0 : 0 ≤ εs := Finset.sum_nonneg fun j _ => (Q.epsilon_positive j).le
  set δ : ℝ := min (1 / 2) (1 / (4 * W' * (m : ℝ) + 1)) with hδ
  have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
  set K₁ : ℝ := 2 * A.commonBound * (16 * Real.pi * Real.exp 1 * (2 + 2 * W' * (m : ℝ))) with hK₁
  set K₂ : ℝ := 2 * A.commonBound * (64 * Real.pi * Real.exp 3) with hK₂
  obtain ⟨T₁, hT₁1, hT₁⟩ := exists_rate_polylog_le_exp K₁ P (by positivity)
  obtain ⟨T₂, hT₂1, hT₂⟩ := exists_polylog_le_self K₂ P (by positivity)
  obtain ⟨err, errClock, herrBase, herr⟩ := exists_coupled_threshold_error_and_height_clockWithin B.far clock hδpos
  obtain ⟨Ub, hUb⟩ := eventually_atTop.mp (B.error.tends_zero.eventually (gt_mem_nhds one_pos))
  obtain ⟨floor, floorClock, hfloorBase, hfloor⟩ := exists_coupled_threshold_real_floor_clockWithin err errClock Ub
  set level : ℝ := max (max T₁ T₂) (max (128 * Real.pi * Real.exp 3 + 4 +
    32 * Real.pi * Real.exp 1 * (2 + 2 * W' * (m : ℝ)))
    (4 * A.commonBound * (εs + 1))) with hlevel
  have hlevel4 : 4 ≤ level := by
    have : (4 : ℝ) ≤ 128 * Real.pi * Real.exp 3 + 4 +
        32 * Real.pi * Real.exp 1 * (2 + 2 * W' * (m : ℝ)) := by
      have := Real.exp_pos 3; have := Real.exp_pos 1; have := Real.pi_pos
      have : 0 ≤ 32 * Real.pi * Real.exp 1 * (2 + 2 * W' * (m : ℝ)) := by positivity
      nlinarith
    exact this.trans ((le_max_left _ _).trans (le_max_right _ _))
  let main := enlargeCoupledFarThresholdClockFree floor level
  obtain ⟨unit, unitClock, _, hunit⟩ := exists_adjacent_band_fringe_unit_clockWithin G Q controlClock
  refine ⟨combineCoupledFarThreshold main unit, clockValuesAtMost_combine (floorClock.enlargeClockFree _) unitClock, fun i u h => herrBase i u
    (hfloorBase i u (raiseComparisonThreshold_ready_base (combineCoupledFarThreshold_ready h).1)), ?_⟩
  intro comparison hcomparison i sign hp a ha hready
  unfold proxyFringeComparison at hcomparison
  dsimp only
  have hreadyMain := (combineCoupledFarThreshold_ready hready).1
  have hreadyUnit := (combineCoupledFarThreshold_ready hready).2
  have hrFloor := raiseComparisonThreshold_ready_base hreadyMain
  have hrErr := hfloorBase i _ hrFloor
  -- membership
  set q := previousLevel p hp with hq
  have hqp : q < p := by change p.val - 1 < p.val; omega
  have hnextq : (⟨q.val + 1, by omega⟩ : Fin m) = p := by
    apply Fin.ext; change p.val - 1 + 1 = p.val; omega
  have hint := precedingFringeTargets_mem_outer_interior B hp ha
  have hzo := (B.narrowing i).coupled_subset sign ha.1
  have hfull : a ∈ B.domain i := ⟨sign, ha.1⟩
  have hfringe : a ∈ ((A.test i).geometry.room sign q).fringe := ha.2.1
  have hqdom : a ∈ ((A.test i).geometry.room sign q).domain := hfringe.1
  have hpdom : a ∈ ((A.test i).geometry.room sign p).domain := hint.1
  have hstart : (A.test i).path.start < a.re := path_start_lt_of_band_mem _ hqdom
  have hcommon : (A.test i).geometry.commonStart < a.re := by
    simpa only [(A.test i).geometry.common_start] using hqdom.1
  have hroom : ∀ s j, ((A.test i).geometry.room s j).start < a.re := by
    intro s j; rw [(A.test i).geometry.common_start]; exact hcommon
  -- numerical controls
  have heG : (A.test i).geometry.error.value a.re ≤ δ := (herr i a.re hrErr hcommon).1
  have heG0 := (A.test i).geometry.error.nonnegative a.re
  have heGhalf : (A.test i).geometry.error.value a.re ≤ 1 / 2 := heG.trans (min_le_left _ _)
  have heB : B.error.value a.re ≤ 1 := (hUb a.re (hfloor i a.re hstart.le hrFloor).le).le
  have heB0 := B.error.nonnegative a.re
  have horder := referenceLog_antitone_of_clockFree_ready floor
    (zero_le_one.trans ((by norm_num : (1:ℝ) ≤ 4).trans hlevel4)) hreadyMain
  set fp := (A.test i).path.referenceLog p a.re with hfp
  set fq := (A.test i).path.referenceLog q a.re with hfq
  have hfplevel : level ≤ fp := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
    have h := enlargeClockFree_level hreadyMain he (by rw [hexpr]; trivial)
    rw [hexpr] at h
    exact h
  have hgaplevel : level ≤ fq - fp := by
    obtain ⟨e, he, hexpr⟩ := A.gap_comparisons q p hqp
    have h := enlargeClockFree_level hreadyMain he (by rw [hexpr]; trivial)
    rw [hexpr] at h
    dsimp only [RateExpression.eval] at h
    linarith
  have hfp4 : 4 ≤ fp := hlevel4.trans hfplevel
  have hfpT₁ : T₁ ≤ fp := ((le_max_left _ _).trans (le_max_left _ _)).trans hfplevel
  have hfpT₂ : T₂ ≤ fp := ((le_max_right _ _).trans (le_max_left _ _)).trans hfplevel
  have hfpbig : 128 * Real.pi * Real.exp 3 + 4 +
      32 * Real.pi * Real.exp 1 * (2 + 2 * W' * (m : ℝ)) ≤ fp :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hfplevel
  have hεlevel : 4 * A.commonBound * (εs + 1) ≤ level :=
    (le_max_right _ _).trans (le_max_right _ _)
  -- rates
  set Λq := (A.test i).path.rate q a.re with hΛq
  set Λp := (A.test i).path.rate p a.re with hΛp
  have hΛp0 : 0 < Λp := (A.test i).geometry.rates_positive sign p a.re (hroom sign p)
  have hΛorder : Λp < Λq := (A.test i).geometry.real_rate_order sign q q p a.re (hroom sign q) hqp
  have hconst := A.geometry_bound i
  have hgconst := (A.test i).geometry.constant_positive
  have hεq : (A.test i).geometry.epsilon q ≤ εs := by
    rw [Q.epsilon_fixed i q]
    exact Finset.single_le_sum (fun j _ => (Q.epsilon_positive j).le) (Finset.mem_univ q)
  have hgapspeed : (fq - fp) / A.commonBound ≤ Λq - Λp := by
    have h := ((A.test i).geometry.real_gap_bounds sign q q p a.re (hroom sign q) hqp).1
    calc (fq - fp) / A.commonBound ≤ (fq - fp) / (A.test i).geometry.constant :=
          div_le_div_of_nonneg_left (by linarith) hgconst hconst
      _ ≤ _ := h
  have hD4 : 4 * (εs + 1) ≤ Λq - Λp := by
    have h1 : 4 * (εs + 1) ≤ (fq - fp) / A.commonBound := by
      rw [le_div_iff₀ hC0]; nlinarith
    linarith
  have hD1 : (A.test i).geometry.epsilon q + 1 ≤ Λq - Λp := by linarith
  have hΛq4 : 4 * (A.test i).geometry.epsilon q ≤ Λq := by linarith
  -- the preceding angular comparison
  have ha_eq : atHeight sign a.re (signedHeight sign a) = a := atHeight_signedHeight sign a
  have hgoodle : ((A.test i).geometry.room sign q).good a.re ≤ signedHeight sign a := by
    have := ((A.test i).geometry.room sign q).collar_positive a.re (hroom sign q)
    linarith [ha.2.2]
  have hcosb := later_cos_bounds_above_good_absolute (A.test i).geometry (sign := sign) hqp
    (by rw [ha_eq]; exact hqdom) hgoodle heGhalf hΛq4 (by linarith)
  rw [ha_eq] at hcosb
  set ρ := (Λq - Λp) / Λq with hρ
  have hρpos : 0 < ρ := div_pos (by linarith) (hΛp0.trans hΛorder)
  have hcosgeom : (A.test i).geometry.constant ≤ A.commonBound := hconst
  set Zq := (((A.test i).geometry.determination sign q).scale p a) with hZq
  have hZqre : Zq.re = Real.exp (((A.test i).geometry.determination sign q).logarithm p a).re *
      Real.cos (((A.test i).geometry.determination sign q).logarithm p a).im := by
    rw [hZq, BandDetermination.scale, Complex.exp_re]
  have hrealq := abs_le.mp ((A.test i).geometry.angular_real sign q p a hqp.le hqdom)
  set E := Real.exp fp * ρ with hE
  have hEpos : 0 < E := mul_pos (Real.exp_pos _) hρpos
  have hZlow : E / (2 * Real.pi * Real.exp 1) ≤ Zq.re := by
    rw [hZqre]
    have h1 : Real.exp fp / Real.exp 1 ≤
        Real.exp (((A.test i).geometry.determination sign q).logarithm p a).re := by
      rw [div_le_iff₀ (Real.exp_pos 1), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have h2 := mul_le_mul h1 hcosb.1 (by positivity) (Real.exp_pos _).le
    have h3 : Real.exp fp / Real.exp 1 * (ρ / (2 * Real.pi)) = E / (2 * Real.pi * Real.exp 1) := by
      rw [hE]; field_simp
    linarith
  have hZhigh : Zq.re ≤ Real.exp 1 * 8 * E := by
    rw [hZqre]
    have h1 : Real.exp (((A.test i).geometry.determination sign q).logarithm p a).re ≤
        Real.exp fp * Real.exp 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have hcos2 : Real.cos (((A.test i).geometry.determination sign q).logarithm p a).im ≤
        8 * ρ :=
      hcosb.2.trans (mul_le_mul_of_nonneg_right (by linarith) hρpos.le)
    have hcos0 : 0 ≤ Real.cos (((A.test i).geometry.determination sign q).logarithm p a).im :=
      (by positivity : (0:ℝ) ≤ ρ / (2 * Real.pi)).trans hcosb.1
    have h2 := mul_le_mul h1 hcos2 hcos0 (by positivity)
    have h3 : Real.exp fp * Real.exp 1 * (8 * ρ) =
        Real.exp 1 * 8 * E := by rw [hE]; ring
    linarith
  -- the proxy scales are close to the preceding determination
  have hclose : ∀ l : Fin m, p ≤ l → ‖B.scale i l a -
      ((A.test i).geometry.determination sign q).scale l a‖ ≤ 2 := by
    intro l hpl
    have h1 := B.scale_approximation i l a hpl hfull
    rw [B.rate_on i sign l hpl ha.1,
      (G.packet i sign).rate_piece p le_rfl l a hpl hint hzo] at h1
    have h2 := (hunit i sign q hqp l a hfringe (by have : p.val ≤ l.val := hpl; omega)
      hreadyUnit).2 hpl
    rw [hnextq] at h2
    calc ‖B.scale i l a - ((A.test i).geometry.determination sign q).scale l a‖ ≤
        ‖B.scale i l a - ((A.test i).geometry.determination sign p).scale l a‖ +
          ‖((A.test i).geometry.determination sign q).scale l a -
            ((A.test i).geometry.determination sign p).scale l a‖ := by
          rw [norm_sub_rev (((A.test i).geometry.determination sign q).scale l a)]
          exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 1 + 1 := add_le_add (h1.trans heB) h2
      _ = 2 := by norm_num
  have hreclose : ∀ l : Fin m, p ≤ l → |(B.scale i l a).re -
      (((A.test i).geometry.determination sign q).scale l a).re| ≤ 2 := by
    intro l hpl
    rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans (hclose l hpl)
  have hSp := abs_le.mp (hreclose p le_rfl)
  set Z := Zq.re with hZ
  have hlater : ∀ l : Fin m, p < l → -2 ≤ (B.scale i l a).re ∧
      (B.scale i l a).re ≤ (A.test i).geometry.error.value a.re * Z + 2 := by
    intro l hpl
    have h := abs_le.mp (hreclose l hpl.le)
    have hpos := scale_re_pos_on_band (A.test i).geometry (hqp.trans hpl).le hqdom
    have hratio := (A.test i).geometry.later_ratio sign q p l a hqp hpl hfringe
    constructor <;> linarith
  -- the fractional term
  have hwlow := proxy_logarithm_re_lower B le_rfl hfull
  have hwup := proxy_logarithm_re_upper B le_rfl hfull
  have hwnorm : fp / 2 ≤ ‖B.logarithm i p a‖ :=
    le_trans (by linarith) ((by linarith : fp - 2 ≤ (B.logarithm i p a).re).trans
      (Complex.re_le_norm _))
  set third := B.scale i p a / Complex.exp (((B.narrowing i).geometry.sidePower : ℂ) *
    Complex.log (B.logarithm i p a)) with hthirddef
  have hthird : ‖third‖ ≤ 4 * Real.exp 2 * Real.exp fp / fp ^ 2 := by
    have hw1 : 1 ≤ ‖B.logarithm i p a‖ := by linarith
    refine (norm_div_exp_mul_log_le (B.narrowing i).geometry.sidePower_lower hw1).trans ?_
    have hSpn : ‖B.scale i p a‖ ≤ Real.exp 2 * Real.exp fp := by
      rw [← B.lifted_identity i p a le_rfl hfull, Complex.norm_exp, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hsq : (fp / 2) ^ 2 ≤ ‖B.logarithm i p a‖ ^ 2 := pow_le_pow_left₀ (by linarith) hwnorm 2
    calc ‖B.scale i p a‖ / ‖B.logarithm i p a‖ ^ 2 ≤ ‖B.scale i p a‖ / (fp / 2) ^ 2 :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hsq
      _ ≤ Real.exp 2 * Real.exp fp / (fp / 2) ^ 2 :=
          div_le_div_of_nonneg_right hSpn (by positivity)
      _ = 4 * Real.exp 2 * Real.exp fp / fp ^ 2 := by field_simp; ring
  -- the barrier in terms of its three parts
  set W := (B.narrowing i).geometry.sideWeight with hWdef
  have hW0 : 0 ≤ W := (B.narrowing i).geometry.sideWeight_positive.le
  have hWW' : W ≤ W' := (B.side_weight_bound i).trans (le_abs_self _)
  set S := Finset.univ.filter (p < ·) with hSdef
  have hcard : (S.card : ℝ) ≤ m := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (p < ·)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have hxeq : B.x i a = (B.scale i p a).re - W * ∑ l ∈ S, (B.scale i l a).re - third.re := by
    change (B.scale i p a - (W : ℂ) * ∑ l ∈ S, B.scale i l a - third).re = _
    rw [Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum]
  have hsumlow : -(2 * (S.card : ℝ)) ≤ ∑ l ∈ S, (B.scale i l a).re := by
    have := Finset.card_nsmul_le_sum S (fun l => (B.scale i l a).re) (-2)
      (fun l hl => (hlater l (Finset.mem_filter.mp hl).2).1)
    rw [nsmul_eq_mul] at this; linarith
  have hsumhigh : ∑ l ∈ S, (B.scale i l a).re ≤
      (S.card : ℝ) * ((A.test i).geometry.error.value a.re * Z + 2) := by
    have := Finset.sum_le_card_nsmul S (fun l => (B.scale i l a).re) _
      (fun l hl => (hlater l (Finset.mem_filter.mp hl).2).2)
    rwa [nsmul_eq_mul] at this
  have hthirdre := abs_le.mp ((Complex.abs_re_le_norm third).trans hthird)
  -- smallness of the error terms against the target size
  have hZpos : 0 < Z := (by positivity : (0:ℝ) < E / (2 * Real.pi * Real.exp 1)).trans_le hZlow
  have hrate := ((A.test i).geometry.real_rate_bounds sign p p a.re (hroom sign p)).2
  have hlog0 : 0 ≤ Real.log fp := Real.log_nonneg (by linarith)
  have hpoly : Λp ≤ A.commonBound * (fp * (1 + Real.log fp) ^ P) := by
    calc Λp ≤ (A.test i).geometry.constant * fp *
          (1 + Real.log fp) ^ (A.test i).geometry.polylogPower := hrate
      _ ≤ A.commonBound * fp * (1 + Real.log fp) ^ P := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hconst (by linarith))
            (pow_le_pow_right₀ (by linarith) (Q.polylog_bound i)) (pow_nonneg (by linarith) _)
            (mul_nonneg hC0.le (by linarith))
      _ = _ := by ring
  have hpolypos : 0 < A.commonBound * (fp * (1 + Real.log fp) ^ P) :=
    mul_pos hC0 (mul_pos (by linarith) (pow_pos (by linarith) _))
  have hρ0 := relative_gap_lower hΛp0 hΛorder (by linarith) hpoly hpolypos
  set ρ0 := min (1 / 2) (1 / (2 * (A.commonBound * (fp * (1 + Real.log fp) ^ P)))) with hρ0def
  have hexpfp : fp ≤ Real.exp fp := by linarith [Real.add_one_le_exp fp]
  have hA : 16 * Real.pi * Real.exp 1 * (2 + 2 * W' * (m : ℝ)) ≤ E := by
    have hE0 : Real.exp fp * ρ0 ≤ E := mul_le_mul_of_nonneg_left hρ0 (Real.exp_pos _).le
    refine le_trans ?_ hE0
    rcases min_choice (1 / 2 : ℝ) (1 / (2 * (A.commonBound * (fp * (1 + Real.log fp) ^ P))))
      with hmin | hmin
    · rw [hρ0def, hmin]
      have : 0 ≤ 128 * Real.pi * Real.exp 3 := by positivity
      linarith
    · rw [hρ0def, hmin, mul_one_div, le_div_iff₀ (mul_pos two_pos hpolypos)]
      have h := hT₁ fp hfpT₁
      have heq : K₁ * fp * (1 + Real.log fp) ^ P = 16 * Real.pi * Real.exp 1 *
          (2 + 2 * W' * (m : ℝ)) * (2 * (A.commonBound * (fp * (1 + Real.log fp) ^ P))) := by
        rw [hK₁]; ring
      linarith
  have hB : 64 * Real.pi * Real.exp 3 ≤ ρ * fp ^ 2 := by
    have h0 : ρ0 * fp ^ 2 ≤ ρ * fp ^ 2 := mul_le_mul_of_nonneg_right hρ0 (by positivity)
    refine le_trans ?_ h0
    rcases min_choice (1 / 2 : ℝ) (1 / (2 * (A.commonBound * (fp * (1 + Real.log fp) ^ P))))
      with hmin | hmin
    · rw [hρ0def, hmin]
      have h1 : fp ≤ fp ^ 2 := by
        rw [sq]; exact le_mul_of_one_le_left (by linarith) (by linarith)
      have : 0 ≤ 32 * Real.pi * Real.exp 1 * (2 + 2 * W' * (m : ℝ)) := by positivity
      linarith
    · rw [hρ0def, hmin]
      have h := mul_le_mul_of_nonneg_right (hT₂ fp hfpT₂) (by linarith : (0:ℝ) ≤ fp)
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (mul_pos two_pos hpolypos)]
      have heq : K₂ * (1 + Real.log fp) ^ P * fp = 64 * Real.pi * Real.exp 3 *
          (2 * (A.commonBound * (fp * (1 + Real.log fp) ^ P))) := by
        rw [hK₂]; ring
      linarith
  -- the error terms are a small fraction of the target size
  have hπ := Real.pi_pos
  have he1 := Real.exp_pos 1
  have hfp0 : 0 < fp := by linarith
  have hT3 : 4 * Real.exp 2 * Real.exp fp / fp ^ 2 ≤ E / (16 * Real.pi * Real.exp 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have he3 : Real.exp 3 = Real.exp 2 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have hBm := mul_le_mul_of_nonneg_right hB (Real.exp_pos fp).le
    have h1 : 4 * Real.exp 2 * Real.exp fp * (16 * Real.pi * Real.exp 1) =
        64 * Real.pi * Real.exp 3 * Real.exp fp := by rw [he3]; ring
    have h2 : E * fp ^ 2 = ρ * fp ^ 2 * Real.exp fp := by rw [hE]; ring
    linarith
  have hconstsmall : 2 + 2 * W' * (m : ℝ) ≤ E / (16 * Real.pi * Real.exp 1) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hsplitE : E / (16 * Real.pi * Real.exp 1) + E / (16 * Real.pi * Real.exp 1) =
      E / (8 * Real.pi * Real.exp 1) := by field_simp; ring
  have hZquarter : E / (8 * Real.pi * Real.exp 1) ≤ Z / 4 := by
    have : E / (8 * Real.pi * Real.exp 1) = E / (2 * Real.pi * Real.exp 1) / 4 := by
      field_simp; ring
    rw [this]; linarith
  have hsmall : 2 + 2 * W' * (m : ℝ) + 4 * Real.exp 2 * Real.exp fp / fp ^ 2 ≤ Z / 4 := by
    linarith
  have hN0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hWN : W * (S.card : ℝ) ≤ W' * (m : ℝ) := mul_le_mul hWW' hcard hN0 hW'0
  have hW'mδ : W' * (m : ℝ) * δ ≤ 1 / 4 := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_right (1 / 2 : ℝ) (1 / (4 * W' * (m : ℝ) + 1)))
      (mul_nonneg hW'0 hm0)
    have h2 : W' * (m : ℝ) * (1 / (4 * W' * (m : ℝ) + 1)) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    linarith
  have hWNerr : W * (S.card : ℝ) * (A.test i).geometry.error.value a.re ≤ 1 / 4 :=
    (mul_le_mul hWN heG heG0 (mul_nonneg hW'0 hm0)).trans hW'mδ
  -- upper and lower bounds for the barrier
  have hxupper : B.x i a ≤ Z + Z / 4 := by
    rw [hxeq]
    have h1 : -(W * ∑ l ∈ S, (B.scale i l a).re) ≤ W * (2 * (S.card : ℝ)) := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (by linarith) hW0
    have h2 : W * (2 * (S.card : ℝ)) ≤ 2 * W' * (m : ℝ) := by linarith
    linarith [hSp.2, hthirdre.1]
  have hxlower : Z / 2 ≤ B.x i a := by
    rw [hxeq]
    have h1 : W * ∑ l ∈ S, (B.scale i l a).re ≤
        W * ((S.card : ℝ) * ((A.test i).geometry.error.value a.re * Z + 2)) :=
      mul_le_mul_of_nonneg_left hsumhigh hW0
    have h2 : W * ((S.card : ℝ) * ((A.test i).geometry.error.value a.re * Z + 2)) =
        W * (S.card : ℝ) * (A.test i).geometry.error.value a.re * Z + 2 * (W * (S.card : ℝ)) := by
      ring
    have h3 : W * (S.card : ℝ) * (A.test i).geometry.error.value a.re * Z ≤ Z / 4 := by
      have := mul_le_mul_of_nonneg_right hWNerr hZpos.le
      linarith
    linarith [hSp.1, hthirdre.2]
  -- the expected size
  have hslope : precedingSlope (A.test i).path p hp a.re = (Λq - Λp) / Λp := rfl
  have hscale : (A.test i).path.scale p a.re = Real.exp fp := rfl
  have hexpected : (A.test i).path.scale p a.re * precedingSlope (A.test i).path p hp a.re /
      (1 + precedingSlope (A.test i).path p hp a.re) = E := by
    rw [hslope, hscale, hE, hρ, mul_div_assoc]
    congr 1
    have h1 : 1 + (Λq - Λp) / Λp = Λq / Λp := by field_simp; ring
    rw [h1, div_div_div_cancel_right₀ hΛp0.ne']
  rw [hexpected]
  have hc1 : 4 * Real.pi * Real.exp 1 ≤ comparison := (le_max_left _ _).trans hcomparison
  have hc2 : 5 / 4 * Real.exp 1 * 8 ≤ comparison :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hcomparison
  have hc3 : 4 ≤ comparison := ((le_max_right _ _).trans (le_max_right _ _)).trans hcomparison
  have hZ8 : 8 ≤ Z := by
    have : (0 : ℝ) ≤ 2 * W' * (m : ℝ) + 4 * Real.exp 2 * Real.exp fp / fp ^ 2 := by positivity
    linarith
  have hSpos : Z / 2 ≤ (B.scale i p a).re := by linarith [hSp.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc E / comparison ≤ E / (4 * Real.pi * Real.exp 1) :=
          div_le_div_of_nonneg_left hEpos.le (by positivity) hc1
      _ = E / (2 * Real.pi * Real.exp 1) / 2 := by field_simp; ring
      _ ≤ Z / 2 := by linarith
      _ ≤ _ := hxlower
  · calc B.x i a ≤ 5 / 4 * Z := by linarith
      _ ≤ 5 / 4 * (Real.exp 1 * 8 * E) := by linarith
      _ = 5 / 4 * Real.exp 1 * 8 * E := by ring
      _ ≤ comparison * E := mul_le_mul_of_nonneg_right hc2 hEpos.le
  · calc (B.scale i p a).re / comparison ≤ (B.scale i p a).re / 4 :=
          div_le_div_of_nonneg_left (by linarith) (by norm_num) hc3
      _ ≤ Z / 2 := by linarith [hSp.2]
      _ ≤ _ := hxlower
  · calc B.x i a ≤ 4 * (B.scale i p a).re := by linarith
      _ ≤ comparison * (B.scale i p a).re :=
          mul_le_mul_of_nonneg_right hc3 (by linarith)

#print axioms exists_adjacent_band_fringe_unit_clockWithin
#print axioms exists_proxy_central_comparisons_explicit_clockWithin
#print axioms exists_proxy_fringe_comparisons_absolute_clockWithin

end Hilbert16.CleanRoom
