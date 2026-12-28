import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BackwardWindows
import Hilbert16.Separation.BoundedJoinRatios
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CutoffEnvelope
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.GapPersistence
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.PointCutoffLog
import Hilbert16.Separation.RawScaleTaylor
import Hilbert16.Separation.SecondaryCosine
import Hilbert16.Separation.SourceWindows
import Hilbert16.Separation.TargetComparisons
/-!
Cutoff sources whose leading child lies before the outer index, in the slope
regimes. A target confines the source to a short window where all later gaps
of the leading child stay large, so the pointwise cutoff log bound applies;
its log-cost then exceeds the outer logarithm and the target gap.
Source: §3, lines 379–395, 632–712.
-/

open Set Filter Hilbert16.Blueprint
open scoped BigOperators

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- A source point after the common start has unit height once its real part
exceeds the logarithm of the common constant. -/
theorem abs_im_le_one_of_band {i : ι} {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (hu : Real.log A.commonBound ≤ z.re) : |z.im| ≤ 1 := by
  have hw := (A.test i).geometry.angular_width sign j z hz
  have hstart : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hz.1
  have hrate := path_rate_ge_exp_of_common_start (A.test i).geometry j hstart
  have hC := A.geometry_bound i
  have hpos := Real.exp_pos z.re
  have h1 : Real.exp (Real.log A.commonBound) ≤ Real.exp z.re := Real.exp_le_exp.mpr hu
  rw [Real.exp_log A.commonBound_positive] at h1
  have hΛ : 0 < (A.test i).path.rate j z.re := hpos.trans_le hrate
  calc |z.im| ≤ (A.test i).geometry.constant / (A.test i).path.rate j z.re := hw
    _ ≤ A.commonBound / (A.test i).path.rate j z.re := div_le_div_of_nonneg_right hC hΛ.le
    _ ≤ 1 := by rw [div_le_one hΛ]; linarith

set_option maxHeartbeats 4000000 in
/-- Large-slope ratio for cutoff sources whose leading child lies before the
outer index. Source: 03-separation.tex:544–548, 632–712. -/
theorem exists_large_slope_ratio_cutoff_lt_of_window (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (far : CoupledFarThreshold G) :
    ∀ ρ : ℝ, 0 < ρ → ∃ M c : ℝ, 0 < M ∧ 0 < c ∧
      ∃ H : CoupledFarThreshold G,
        (∀ i u, H.threshold.Ready (A.test i).path u → far.threshold.Ready (A.test i).path u) ∧
        ∀ i (hp : 0 < p.val) a, a ∈ centralCoupledTargets B i →
          H.threshold.Ready (A.test i).path a.re →
          M ≤ precedingSlope (A.test i).path p hp a.re →
          ∀ sourceSign q z, z ∈ coupledDomain (B.narrowing i).geometry sourceSign p →
            ((G.packet i sourceSign).source q).value z ≠ 0 → ρ * B.x i a ≤ B.x i z →
            ∀ (rule : C.Cutoff) (r : Fin m) (hrj : r < (G.packet i sourceSign).sourceBand q)
            (hr : r ∉ Set.range F.freeNode)
            (hbefore : ∀ l, l < (G.packet i sourceSign).sourceBand q → F.coefficient r l = 0)
            (cosineNode : Option (Fin m))
            (hlater : ∀ l, cosineNode = some l → (G.packet i sourceSign).sourceBand q ≤ l),
            ((G.packet i sourceSign).source q).mechanism =
              .cutoff rule r hrj hr hbefore cosineNode hlater →
            ∀ child : Fin m, 0 < F.coefficient r child →
              (∀ l, l < child → F.coefficient r l = 0) → child < p →
            Real.exp (c * precedingGap (A.test i).path p hp a.re) * B.x i z ≤
              ((G.packet i sourceSign).source q).cost z := by
  intro ρ hρ
  have hσ := G.sourcePrecision_positive
  have hC0 := A.commonBound_positive
  set C0 := A.commonBound with hC0def
  set Pp := Q.polylogPower with hPpdef
  obtain ⟨farc, _, compc, hcompc, hcentral⟩ := exists_proxy_central_comparisons B
  set D : ℝ := max 0 (Real.log (compc * B.comparison / ρ)) with hD
  have hD0 : 0 ≤ D := le_max_left _ _
  have hC0D : 0 ≤ C0 * D := mul_nonneg hC0.le hD0
  set κ : ℝ := Real.exp (-(C0 * D)) with hκ
  have hκpos : 0 < κ := Real.exp_pos _
  have hκ1 : κ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  set c : ℝ := κ / 4 with hc
  obtain ⟨δ, T, hδ, hT1, hcoeff, htail⟩ := exists_point_cutoff_log_constants Q
  obtain ⟨acoef, hacoefpos, hacoeff⟩ := exists_positive_coefficient_lower F.coefficient
  obtain ⟨K, hK, hsec⟩ := exists_secondary_reference_log_bound A
  set N : ℕ := Pp + 2 with hN
  set Cp := (R.taylorOrder + 2 : ℝ) * C0 with hCp
  have hCp0 : 0 ≤ Cp := by positivity
  set Bc : ℝ := Cp + 1 + (Q.bufferPower : ℝ) * Real.log K - Real.log G.sourcePrecision +
    |Real.log B.comparison| + 1 with hBc
  obtain ⟨Tf, hTf1, hTf⟩ := exists_exp_div_pow_ge_affine acoef (2 * (C0 + 1))
    (2 + (Q.bufferPower : ℝ)) Bc (Q.bufferPower + 5) hacoefpos (by positivity)
  set LT : ℝ := 1 + Real.log T with hLT
  have hLT1 : 1 ≤ LT := by have := Real.log_nonneg hT1; linarith
  obtain ⟨Ue, hUe⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0:ℝ) < min δ (1 / 2) by positivity)))
  obtain ⟨floor, hfloorBase, hfloor⟩ := exists_coupled_threshold_real_floor
    (combineCoupledFarThreshold far farc) (max Ue (Real.log C0) + 1)
  set fLevel : ℝ := D + C0 * D + 1 + 2 * ((N : ℝ) - 1) * C0 ^ 2 * D * LT ^ (N - 1) with hfLevel
  set gLevel : ℝ := Real.exp (2 * LT) + Tf / κ + T + 1 with hgLevel
  set level : ℝ := fLevel + gLevel with hlevel
  have hN1 : 1 ≤ N := by omega
  have hNreal : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hfLevel0 : D + C0 * D + 1 ≤ fLevel := by
    have : 0 ≤ 2 * ((N : ℝ) - 1) * C0 ^ 2 * D * LT ^ (N - 1) := by
      have : 0 ≤ (N : ℝ) - 1 := by linarith
      positivity
    linarith
  have hTfκ : 0 ≤ Tf / κ := div_nonneg (by linarith) hκpos.le
  have hexpLT : 0 ≤ Real.exp (2 * LT) := (Real.exp_pos _).le
  have hgLevel0 : 0 ≤ gLevel := by
    have : 0 ≤ Tf / κ := div_nonneg (by linarith) hκpos.le
    positivity
  let H := enlargeCoupledFarThreshold floor level
  refine ⟨1, c, one_pos, by positivity, H, fun i u h => (combineCoupledFarThreshold_ready
    (hfloorBase i u (raiseComparisonThreshold_ready_base h))).1, ?_⟩
  intro i hp a hacentral hready _ sourceSign q z hz hnz hx rule r hrj hr hbefore cosineNode hlater
    hmech child hpositive hchildbefore hchildp
  have hrFloor := raiseComparisonThreshold_ready_base hready
  have hrBase := combineCoupledFarThreshold_ready (hfloorBase i _ hrFloor)
  have hgconst := A.geometry_bound i
  have hgC := (A.test i).geometry.constant_positive
  -- the target
  obtain ⟨asign, hasign⟩ := hacentral.1
  have hacommon := commonStart_lt_of_coupledDomain_mem (A.test i).geometry
    ((B.narrowing i).coupled_subset asign hasign)
  have hastart : (A.test i).path.start < a.re := (A.test i).geometry.path_start.trans_lt hacommon
  have hau : max Ue (Real.log C0) + 1 < a.re := hfloor i a.re hastart.le hrFloor
  have hxa := (hcentral i a hacentral hrBase.2).1
  have hfpa : level ≤ (A.test i).path.referenceLog p a.re := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    exact h
  have hgapa : ∀ (j l : Fin m), j < l →
      level ≤ (A.test i).path.referenceLog j a.re - (A.test i).path.referenceLog l a.re := by
    intro j l hjl
    obtain ⟨e, he, hexpr⟩ := A.gap_comparisons j l hjl
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    dsimp only [RateExpression.eval] at h
    linarith
  have hlevel_pos : 0 < level := by linarith
  have hposa : ∀ (j : Fin m) (hj : j.val + 1 < m),
      0 < (A.test i).path.referenceLog j a.re - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ a.re :=
    fun j hj => hlevel_pos.trans_le (hgapa j ⟨j.val + 1, hj⟩ (by change j.val < j.val + 1; omega))
  -- the source and the drop of the outer logarithm
  have hzfull : z ∈ B.domain i := ⟨sourceSign, hz⟩
  have hzo := (B.narrowing i).coupled_subset sourceSign hz
  have hzcommon := commonStart_lt_of_coupledDomain_mem (A.test i).geometry hzo
  have hxz : B.x i z ≤ B.comparison * (A.test i).path.scale p z.re :=
    B.barrier_bound i z (subset_closure hzfull)
  have hcompB := B.comparison_positive
  have hdrop : (A.test i).path.referenceLog p a.re - (A.test i).path.referenceLog p z.re ≤ D := by
    have h0 : ρ * ((A.test i).path.scale p a.re / compc) ≤
        B.comparison * (A.test i).path.scale p z.re := by
      have := mul_le_mul_of_nonneg_left hxa hρ.le
      linarith
    have h1 : ρ * (A.test i).path.scale p a.re ≤
        compc * (B.comparison * (A.test i).path.scale p z.re) := by
      have := mul_le_mul_of_nonneg_left h0 hcompc.le
      calc ρ * (A.test i).path.scale p a.re =
          compc * (ρ * ((A.test i).path.scale p a.re / compc)) := by field_simp
        _ ≤ _ := this
    have h2 : Real.exp ((A.test i).path.referenceLog p a.re - (A.test i).path.referenceLog p z.re) ≤
        compc * B.comparison / ρ := by
      rw [Real.exp_sub, div_le_div_iff₀ (Real.exp_pos _) hρ]
      simp only [FreePath.scale] at h1
      linarith
    exact ((Real.le_log_iff_exp_le (by positivity)).mpr h2).trans (le_max_right _ _)
  set fpa := (A.test i).path.referenceLog p a.re with hfpadef
  set fp := (A.test i).path.referenceLog p z.re with hfpdef
  have hfpz : fLevel - D ≤ fp := by linarith
  have hwindowfp : (A.test i).geometry.constant * D + 1 ≤ fp := by
    have h3 : (A.test i).geometry.constant * D ≤ C0 * D := mul_le_mul_of_nonneg_right hgconst hD0
    linarith
  obtain ⟨hzwin, hposz, hgz⟩ := source_window (A.test i).geometry hp hD0 hacommon hzcommon
    hposa hdrop hwindowfp
  -- point controls at the source
  have hzu : max Ue (Real.log C0) ≤ z.re := by linarith
  have herrz : (A.test i).geometry.error.value z.re ≤ min δ (1 / 2) :=
    ((A.geometry_error_bound i z.re ((A.test i).cut_lt_of_commonStart_lt hzcommon).le).trans (hUe z.re ((le_max_left _ _).trans hzu)).le)
  have hband := (G.packet i sourceSign).source_in_band q hnz
  have him : |z.im| ≤ 1 := abs_im_le_one_of_band hband ((le_max_right _ _).trans hzu)
  have horderz := antitone_referenceLog_of_adjacent (A.test i).path z.re
    (fun j hj => by linarith [hposz j hj])
  have hready_z := (B.far).packet_ready i z.re (B.ready i z hzfull)
  -- the later gaps of the leading child stay large
  have hgaps : ∀ l, child < l →
      T ≤ (A.test i).path.referenceLog child z.re - (A.test i).path.referenceLog l z.re := by
    intro l hcl
    have hga := hgapa child l hcl
    have hTle : T ≤ level := by linarith
    rcases le_or_gt a.re z.re with hfwd | hbwd
    · rcases eq_or_lt_of_le hfwd with h | h
      · rw [← h]; linarith
      · have := (gap_strictMonoOn (A.test i).geometry hcl) hacommon (hacommon.trans h) h
        simp only at this
        linarith
    · apply gap_ge_of_window (A.test i).geometry hcl N
        ((Q.polylog_bound i).trans (by omega)) hN1 hzcommon hbwd.le hT1 _ (by linarith)
      -- smallness of the window term
      have hfz : 0 < fp := by linarith
      have hwin : a.re - z.re ≤ (A.test i).geometry.constant * D / fp := by
        have h := referenceLog_sub_ge (A.test i).geometry p hzcommon hbwd.le
        rw [le_div_iff₀ hfz]
        have h2 : fp / (A.test i).geometry.constant * (a.re - z.re) ≤ D := by linarith
        rw [div_mul_eq_mul_div, div_le_iff₀ hgC] at h2
        linarith
      have hgaplog : 2 * LT ≤ 1 + Real.log ((A.test i).path.referenceLog child a.re -
          (A.test i).path.referenceLog l a.re) := by
        have hge : Real.exp (2 * LT) ≤ (A.test i).path.referenceLog child a.re -
            (A.test i).path.referenceLog l a.re := by
          have : 0 ≤ Tf / κ := div_nonneg (by linarith) hκpos.le
          linarith
        have := Real.log_le_log (Real.exp_pos _) hge
        rw [Real.log_exp] at this
        linarith
      set Lg := 1 + Real.log ((A.test i).path.referenceLog child a.re -
          (A.test i).path.referenceLog l a.re) with hLg
      have hLgpos : 0 < Lg := by linarith
      have hpowLg : 2 * LT ^ (N - 1) ≤ Lg ^ (N - 1) := by
        have h1 : (2 * LT) ^ (N - 1) ≤ Lg ^ (N - 1) := pow_le_pow_left₀ (by linarith) hgaplog _
        have h2 : 2 * LT ^ (N - 1) ≤ (2 * LT) ^ (N - 1) := by
          rw [mul_pow]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : 1 ≤ N - 1 := by omega
          calc (2:ℝ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (N - 1) := pow_le_pow_right₀ (by norm_num) this
        linarith
      have hLTpow : 0 < LT ^ (N - 1) := by positivity
      have hterm1 : 1 / Lg ^ (N - 1) ≤ 1 / (2 * LT ^ (N - 1)) :=
        one_div_le_one_div_of_le (by positivity) hpowLg
      have hterm2 : ((N : ℝ) - 1) * (A.test i).geometry.constant * (a.re - z.re) <
          1 / (2 * LT ^ (N - 1)) := by
        have hN0 : 0 ≤ (N : ℝ) - 1 := by linarith
        have h1 : ((N : ℝ) - 1) * (A.test i).geometry.constant * (a.re - z.re) ≤
            ((N : ℝ) - 1) * C0 * (C0 * D / fp) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hgconst hN0) _ (by linarith)
            (mul_nonneg hN0 hC0.le)
          exact hwin.trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hgconst hD0) hfz.le)
        have h2 : ((N : ℝ) - 1) * C0 * (C0 * D / fp) < 1 / (2 * LT ^ (N - 1)) := by
          rw [lt_div_iff₀ (by positivity)]
          have heq : ((N : ℝ) - 1) * C0 * (C0 * D / fp) * (2 * LT ^ (N - 1)) =
              (2 * ((N : ℝ) - 1) * C0 ^ 2 * D * LT ^ (N - 1)) / fp := by field_simp
          rw [heq, div_lt_one hfz]
          linarith
        linarith
      have hsplit : 1 / LT ^ (N - 1) = 1 / (2 * LT ^ (N - 1)) + 1 / (2 * LT ^ (N - 1)) := by
        field_simp; ring
      change 1 / Lg ^ (N - 1) + ((N : ℝ) - 1) * (A.test i).geometry.constant * (a.re - z.re) <
        1 / (1 + Real.log T) ^ (N - 1)
      rw [← hLT, hsplit]
      linarith
  -- the cost lower bound
  have hcost := point_cutoff_cost_ge Q hδ hcoeff htail hacoefpos hacoeff hK hsec hmech hpositive
    hchildbefore hzo hready_z hnz him herrz hgaps horderz
  -- the leading child dominates the outer logarithm and the target gap
  set qq := previousLevel p hp with hqq
  have hchildq : child ≤ qq := by change child.val ≤ p.val - 1; have : child.val < p.val := hchildp; omega
  set fc := (A.test i).path.referenceLog child z.re with hfcdef
  have hfcq : (A.test i).path.referenceLog qq z.re ≤ fc := horderz hchildq
  set g0 := precedingGap (A.test i).path p hp a.re with hg0
  have hg0level : level ≤ g0 := hgapa qq p (by change p.val - 1 < p.val; omega)
  have hgzκ : κ * g0 ≤ (A.test i).path.referenceLog qq z.re - fp := by
    have hexp : κ ≤ Real.exp (-((A.test i).geometry.constant * D)) := by
      apply Real.exp_le_exp.mpr; nlinarith
    have hg00 : 0 ≤ g0 := by linarith
    have := mul_le_mul_of_nonneg_left hexp hg00
    have h2 : g0 * Real.exp (-((A.test i).geometry.constant * D)) ≤
        (A.test i).path.referenceLog qq z.re - fp := hgz
    linarith
  have hfp0 : 0 ≤ fp := by linarith
  have hfcTf : Tf ≤ fc := by
    have h1 : Tf ≤ κ * g0 := by
      have : Tf / κ ≤ g0 := by
        have : 0 ≤ Real.exp (2 * LT) := (Real.exp_pos _).le
        linarith
      rw [div_le_iff₀ hκpos] at this; linarith
    linarith
  have hscalar := hTf fc hfcTf
  -- assemble
  have hexpo : c * g0 + fp + Real.log B.comparison ≤ Real.log G.sourcePrecision +
      (acoef * (A.test i).path.scale child z.re /
          (2 * (A.commonBound + 1) * (1 + fc) ^ (Q.bufferPower + 5)) - Cp) - 1 -
      (Q.bufferPower : ℝ) * (fc + Real.log K) := by
    have hsc : (A.test i).path.scale child z.re = Real.exp fc := rfl
    rw [hsc]
    have hcg : c * g0 ≤ κ * g0 := by
      have : 0 ≤ g0 := by linarith
      rw [hc]; nlinarith
    have habs := le_abs_self (Real.log B.comparison)
    have heq : acoef * Real.exp fc / (2 * (A.commonBound + 1) * (1 + fc) ^ (Q.bufferPower + 5)) =
        acoef * Real.exp fc / (2 * (C0 + 1) * (1 + fc) ^ (Q.bufferPower + 5)) := rfl
    rw [heq]
    linarith
  calc Real.exp (c * g0) * B.x i z ≤ Real.exp (c * g0) * (B.comparison * Real.exp fp) :=
        mul_le_mul_of_nonneg_left hxz (Real.exp_pos _).le
    _ = Real.exp (c * g0 + fp + Real.log B.comparison) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log hcompB]; ring
    _ ≤ _ := (Real.exp_le_exp.mpr hexpo).trans hcost

end Hilbert16.Separation
#print axioms Hilbert16.Separation.exists_large_slope_ratio_cutoff_lt_of_window
