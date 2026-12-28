import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ComparisonThresholds
import Hilbert16.PackageProofs.HolomorphicProxies.Top.PolylogThresholds
import Hilbert16.PackageProofs.SourceEnvelope.Top.CutoffEnvelope
import Hilbert16.PackageProofs.SourceEnvelope.Top.JoinEnvelope
import Hilbert16.PackageProofs.SourceRatios.CentralComparisons
import Hilbert16.PackageProofs.SourceRatios.DomainStart
import Hilbert16.PackageProofs.SourceRatios.JoinRatios
import Hilbert16.PackageProofs.SourceRatios.PrecedingTargets
import Hilbert16.PackageProofs.SourceRatios.ScalarThresholds
import Hilbert16.PackageProofs.SourceRatios.SourceWindows
import Hilbert16.PackageProofs.SourceRatios.Targets
/-!
# Large slope ratios for selected join sources

Source: 03-separation.tex:556–630,700–712.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

/-- A polynomial with constant term is eventually below `e^{x/2}`. -/
theorem exists_poly_le_exp_half (K K' : ℝ) (N : ℕ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ x : ℝ, T ≤ x → K * x ^ N + K' ≤ Real.exp (x / 2) := by
  have hlittle := (isLittleO_pow_exp_pos_mul_atTop N (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show (0 : ℝ) < 1 / (2 * (|K| + 1)) by positivity)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hlittle
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp
    ((Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const (show (0:ℝ) < 1 / 2 by norm_num))).eventually
      (eventually_ge_atTop (2 * |K'|)))
  refine ⟨max 1 (max T₁ T₂), le_max_left _ _, ?_⟩
  intro x hx
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have h1 := hT₁ x ((le_max_left _ _).trans ((le_max_right _ _).trans hx))
  have h2 := hT₂ x ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  simp only [Function.comp, id] at h2
  rw [Real.norm_of_nonneg (pow_nonneg (by linarith) _), Real.norm_of_nonneg (Real.exp_pos _).le] at h1
  have hexp : Real.exp (1 / 2 * x) = Real.exp (x / 2) := by ring_nf
  rw [hexp] at h1
  have h2' : 2 * |K'| ≤ Real.exp (x / 2) := by
    have : x * (1 / 2) = x / 2 := by ring
    rw [this] at h2; exact h2
  have hKx : K * x ^ N ≤ (|K| + 1) * x ^ N :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) (pow_nonneg (by linarith) _)
  have h3 : (|K| + 1) * x ^ N ≤ Real.exp (x / 2) / 2 := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ |K| + 1)
    have heq : (|K| + 1) * (1 / (2 * (|K| + 1)) * Real.exp (x / 2)) = Real.exp (x / 2) / 2 := by
      field_simp
    linarith
  linarith [le_abs_self K']

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

set_option maxHeartbeats 2000000 in
/-- Large-slope ratio for selected-join sources at central targets.
Source: 03-separation.tex:544–548, 617–630, 700–712. -/
theorem exists_large_slope_ratio_join_of_window (G : CoupledFamily A E p ell)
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
            ∀ (t : Fin m) (ht : t < (G.packet i sourceSign).sourceBand q),
            ((G.packet i sourceSign).source q).mechanism = .join t ht →
            Real.exp (c * precedingGap (A.test i).path p hp a.re) * B.x i z ≤
              ((G.packet i sourceSign).source q).cost z := by
  intro ρ hρ
  have hσ := G.sourcePrecision_positive
  have hC0 := A.commonBound_positive
  have hjp := G.bounds.joinPrecision_positive
  set C0 := A.commonBound with hC0def
  set P := Q.polylogPower with hPdef
  set W' : ℝ := |B.sideWeight| with hW'
  have hW'0 : 0 ≤ W' := abs_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  set εs : ℝ := ∑ j, Q.epsilon j with hεs
  have hεs0 : 0 ≤ εs := Finset.sum_nonneg fun j _ => (Q.epsilon_positive j).le
  obtain ⟨farc, _, compc, hcompc, hcentral⟩ := exists_proxy_central_comparisons B
  set D : ℝ := max 0 (Real.log (compc * B.comparison / ρ)) with hD
  have hD0 : 0 ≤ D := le_max_left _ _
  set κ : ℝ := Real.exp (-(C0 * D)) with hκ
  have hκpos : 0 < κ := Real.exp_pos _
  have hκ1 : κ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  set c : ℝ := κ / 4 with hc
  obtain ⟨Dm, hDm, hunit⟩ := exists_join_adjacent_scale_unit G
  -- scalar thresholds
  obtain ⟨T₁, hT₁1, hT₁⟩ := exists_poly_le_exp_half
    (2 / G.sourcePrecision * (Real.exp 1 * (2 + 2 * C0) * C0)) (2 / G.sourcePrecision *
      (Real.exp 1 * (2 + 2 * C0) * εs)) (P + 1)
  obtain ⟨T₂, hT₂1, hT₂⟩ := Hilbert16.PackageProofs.HolomorphicProxies.exists_exp_half_le_scaled_exp_div_of_polylog C0 1 P hC0 one_pos
  obtain ⟨T₄, hT₄1, hT₄⟩ := exists_exp_div_pow_ge_affine G.bounds.joinPrecision 1 (2 * Dm)
    |Real.log G.bounds.constant| 0 hjp one_pos
  set T₃ : ℝ := 4 * (2 / G.sourcePrecision * (2 + W' * (m : ℝ))) with hT₃
  -- real-time floor for the absolute errors
  obtain ⟨Ue, hUe⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num)))
  obtain ⟨Ub, hUb⟩ := eventually_atTop.mp (B.error.tends_zero.eventually (gt_mem_nhds one_pos))
  obtain ⟨floor, hfloorBase, hfloor⟩ :=
    Hilbert16.PackageProofs.HolomorphicProxies.exists_coupled_threshold_real_floor (combineCoupledFarThreshold far farc) (max Ue Ub + 1)
  set gapLevel : ℝ := max (max T₁ T₃) 1 / κ with hgapLevel
  set level : ℝ := D + max (max 6 (C0 * D + 1)) (max (2 * T₄) T₂) + gapLevel with hlevel
  let H := enlargeCoupledFarThreshold floor level
  refine ⟨1, c, one_pos, by positivity, H, fun i u h => (combineCoupledFarThreshold_ready
    (hfloorBase i u (raiseComparisonThreshold_ready_base h))).1, ?_⟩
  intro i hp a ha hready _ sourceSign q z hz hnz hx t ht hmech
  have hrFloor := raiseComparisonThreshold_ready_base hready
  have hrBase := combineCoupledFarThreshold_ready (hfloorBase i _ hrFloor)
  have hgapLevel0 : 0 ≤ gapLevel := div_nonneg (le_trans zero_le_one (le_max_right _ _)) hκpos.le
  have hlevelD : D + 6 ≤ level := by
    have := le_max_left (max (6:ℝ) (C0 * D + 1)) (max (2 * T₄) T₂)
    have := le_max_left (6:ℝ) (C0 * D + 1)
    linarith
  -- the target
  have hadom : a ∈ B.domain i := ha.1
  obtain ⟨asign, hasign⟩ := hadom
  have hacommon := commonStart_lt_of_coupledDomain_mem (A.test i).geometry
    ((B.narrowing i).coupled_subset asign hasign)
  have hastart : (A.test i).path.start < a.re :=
    (A.test i).geometry.path_start.trans_lt hacommon
  have hau : max Ue Ub + 1 < a.re := hfloor i a.re hastart.le hrFloor
  have hxa := (hcentral i a ha hrBase.2).1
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
  -- the source point
  have hzfull : z ∈ B.domain i := ⟨sourceSign, hz⟩
  have hzo := (B.narrowing i).coupled_subset sourceSign hz
  have hzcommon := commonStart_lt_of_coupledDomain_mem (A.test i).geometry hzo
  have hxz := B.barrier_bound i z (subset_closure hzfull)
  have hcompB := B.comparison_positive
  have hdrop : (A.test i).path.referenceLog p a.re - (A.test i).path.referenceLog p z.re ≤ D := by
    have hxz' : B.x i z ≤ B.comparison * (A.test i).path.scale p z.re := hxz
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
    have h3 := (Real.le_log_iff_exp_le (by positivity)).mpr h2
    exact h3.trans (le_max_right _ _)
  have hfpz : level - D ≤ (A.test i).path.referenceLog p z.re := by linarith
  have hgconst := A.geometry_bound i
  have hwindowfp : (A.test i).geometry.constant * D + 1 ≤ (A.test i).path.referenceLog p z.re := by
    have h1 := le_max_right (6:ℝ) (C0 * D + 1)
    have h2 := le_max_left (max (6:ℝ) (C0 * D + 1)) (max (2 * T₄) T₂)
    have h3 : (A.test i).geometry.constant * D ≤ C0 * D := mul_le_mul_of_nonneg_right hgconst hD0
    linarith
  obtain ⟨hzwin, hposz, hgz⟩ := source_window (A.test i).geometry hp hD0 hacommon hzcommon
    hposa hdrop hwindowfp
  -- errors at the source
  have hzu : max Ue Ub ≤ z.re := by linarith
  have herrz : (A.test i).geometry.error.value z.re ≤ 1 / 2 :=
    ((A.geometry_error_bound i z.re ((A.test i).cut_lt_of_commonStart_lt hzcommon).le).trans (hUe z.re ((le_max_left _ _).trans hzu)).le)
  have herrBz : B.error.value z.re ≤ 1 := (hUb z.re ((le_max_right _ _).trans hzu)).le
  have horderz := antitone_referenceLog_of_adjacent (A.test i).path z.re
    (fun j hj => by linarith [hposz j hj])
  -- the join index
  have htp : t < p := lt_of_lt_of_le ht ((G.packet i sourceSign).sourceBand_le q)
  have hcollar : z ∈ ((A.test i).geometry.room sourceSign t).collar := by
    have hsupp := ((G.packet i sourceSign).source q).support hnz
    rw [hmech] at hsupp
    exact hsupp
  set fp := (A.test i).path.referenceLog p z.re with hfpdef
  set ft := (A.test i).path.referenceLog t z.re with hftdef
  set fq := (A.test i).path.referenceLog (previousLevel p hp) z.re with hfqdef
  have htq : t ≤ previousLevel p hp := by
    change t.val ≤ p.val - 1; have : t.val < p.val := htp; omega
  have hftq : fq ≤ ft := horderz htq
  set g0 := precedingGap (A.test i).path p hp a.re with hg0
  have hg0level : gapLevel ≤ g0 := by
    have := hgapa (previousLevel p hp) p (by change p.val - 1 < p.val; omega)
    have h1 : gapLevel ≤ level := by
      have := le_max_left (max (6:ℝ) (C0 * D + 1)) (max (2 * T₄) T₂)
      have := le_max_left (6:ℝ) (C0 * D + 1)
      linarith
    exact h1.trans this
  have hgzκ : κ * g0 ≤ fq - fp := by
    have hexp : κ ≤ Real.exp (-((A.test i).geometry.constant * D)) := by
      apply Real.exp_le_exp.mpr; nlinarith
    have hg00 : 0 ≤ g0 := hgapLevel0.trans hg0level
    have := mul_le_mul_of_nonneg_left hexp hg00
    have h2 : g0 * Real.exp (-((A.test i).geometry.constant * D)) ≤ fq - fp := hgz
    linarith
  set J := ft - fp with hJ
  have hJκ : κ * g0 ≤ J := by linarith
  have hJbig : max (max T₁ T₃) 1 ≤ J := by
    have : max (max T₁ T₃) 1 = κ * gapLevel := by rw [hgapLevel]; field_simp
    rw [this]
    exact (mul_le_mul_of_nonneg_left hg0level hκpos.le).trans hJκ
  have hJ1 : 1 ≤ J := (le_max_right _ _).trans hJbig
  have hJT₁ : T₁ ≤ J := ((le_max_left _ _).trans (le_max_left _ _)).trans hJbig
  have hJT₃ : T₃ ≤ J := ((le_max_right _ _).trans (le_max_left _ _)).trans hJbig
  have hcg0 : c * g0 ≤ J / 4 := by rw [hc]; linarith
  have hfp6 : 6 ≤ fp := by
    have := le_max_left (6:ℝ) (C0 * D + 1)
    have := le_max_left (max (6:ℝ) (C0 * D + 1)) (max (2 * T₄) T₂)
    linarith
  have hft_ge : fp ≤ ft := horderz htp.le
  -- rate bounds at the source
  have hroom : ∀ s j, ((A.test i).geometry.room s j).start < z.re := by
    intro s j; rw [(A.test i).geometry.common_start]; exact hzcommon
  have hpolyfix : ∀ x : ℝ, 1 ≤ x → (A.test i).geometry.constant * x *
      (1 + Real.log x) ^ (A.test i).geometry.polylogPower ≤ C0 * x * (1 + Real.log x) ^ P := by
    intro x hx
    have hlog := Real.log_nonneg hx
    exact mul_le_mul (mul_le_mul_of_nonneg_right hgconst (by linarith))
      (pow_le_pow_right₀ (by linarith) (Q.polylog_bound i)) (pow_nonneg (by linarith) _)
      (mul_nonneg hC0.le (by linarith))
  have hΛt := ((A.test i).geometry.real_rate_bounds sourceSign t t z.re (hroom sourceSign t)).2.trans
    (hpolyfix ft (by linarith))
  have hΛtpos := (A.test i).geometry.rates_positive sourceSign t z.re (hroom sourceSign t)
  have hJt : Real.exp (ft / 2) ≤ (A.test i).path.joinCost t z.re := by
    have := hT₂ ft ((A.test i).path.rate t z.re) (by
      have := le_max_right (2 * T₄) T₂
      have := le_max_right (max (6:ℝ) (C0 * D + 1)) (max (2 * T₄) T₂)
      linarith) hΛtpos hΛt
    simpa [FreePath.joinCost, FreePath.scale] using this
  have hgapt := ((A.test i).geometry.real_gap_bounds sourceSign t t p z.re (hroom sourceSign t) htp).2.trans
    (hpolyfix J hJ1)
  -- the adjacent difference
  have hΔ : ‖((A.test i).geometry.determination sourceSign
      ⟨t.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt htp) p.isLt⟩).scale p z -
      ((A.test i).geometry.determination sourceSign t).scale p z‖ ≤ 1 := by
    apply hunit i sourceSign t htp z hcollar
      ((B.far).packet_ready i z.re (B.ready i z hzfull)) horderz (by linarith)
    have hT4 := hT₄ (fp / 2) (by
      have := le_max_left (2 * T₄) T₂
      have := le_max_right (max (6:ℝ) (C0 * D + 1)) (max (2 * T₄) T₂)
      linarith)
    simp only [pow_zero, mul_one, div_one, one_mul] at hT4
    have hexp : Real.exp (fp / 2) ≤ (A.test i).path.joinCost t z.re :=
      (Real.exp_le_exp.mpr (by linarith)).trans hJt
    have := mul_le_mul_of_nonneg_left hexp hjp.le
    linarith
  -- the two scalar conditions
  have hΦ0 : 0 ≤ Real.exp (c * g0) := (Real.exp_pos _).le
  have hΦ : Real.exp (c * g0) ≤ Real.exp (J / 4) := Real.exp_le_exp.mpr hcg0
  have hεt : (A.test i).geometry.epsilon t ≤ εs := by
    rw [Q.epsilon_fixed i t]
    exact Finset.single_le_sum (fun j _ => (Q.epsilon_positive j).le) (Finset.mem_univ t)
  have hlogJ : 1 + Real.log J ≤ J := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < J)]
  have hpowJ : J * (1 + Real.log J) ^ P ≤ J ^ (P + 1) := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [Real.log_nonneg hJ1]) hlogJ P)
      (by linarith)
  have hcond₁ : Real.exp (c * g0) * (Real.exp 1 * (2 + 2 * (A.test i).geometry.constant) *
      ((A.test i).geometry.epsilon t + ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re))) ≤
      G.sourcePrecision / 2 * Real.exp (ft - fp) := by
    have hK : Real.exp 1 * (2 + 2 * (A.test i).geometry.constant) ≤ Real.exp 1 * (2 + 2 * C0) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos 1).le
    have hT : (A.test i).geometry.epsilon t + ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re) ≤
        εs + C0 * J ^ (P + 1) := by
      have := mul_le_mul_of_nonneg_left hpowJ hC0.le
      nlinarith
    have hTpos : 0 ≤ (A.test i).geometry.epsilon t +
        ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re) := by
      have := (A.test i).geometry.real_rate_order sourceSign t t p z.re (hroom sourceSign t) htp
      linarith [(A.test i).geometry.epsilon_positive t]
    have hprod : Real.exp 1 * (2 + 2 * (A.test i).geometry.constant) *
        ((A.test i).geometry.epsilon t + ((A.test i).path.rate t z.re - (A.test i).path.rate p z.re)) ≤
        Real.exp 1 * (2 + 2 * C0) * (εs + C0 * J ^ (P + 1)) :=
      mul_le_mul hK hT hTpos (by positivity)
    have hpoly := hT₁ J hJT₁
    have hpoly' : Real.exp 1 * (2 + 2 * C0) * (εs + C0 * J ^ (P + 1)) ≤
        G.sourcePrecision / 2 * Real.exp (J / 2) := by
      have heq : Real.exp 1 * (2 + 2 * C0) * (εs + C0 * J ^ (P + 1)) =
          G.sourcePrecision / 2 * (2 / G.sourcePrecision * (Real.exp 1 * (2 + 2 * C0) * C0) *
            J ^ (P + 1) + 2 / G.sourcePrecision * (Real.exp 1 * (2 + 2 * C0) * εs)) := by
        field_simp; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hpoly (by positivity)
    have hsplit : Real.exp (J / 4) * Real.exp (J / 2) ≤ Real.exp J := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    calc _ ≤ Real.exp (J / 4) * (G.sourcePrecision / 2 * Real.exp (J / 2)) :=
          mul_le_mul hΦ (hprod.trans hpoly') (mul_nonneg (mul_nonneg (Real.exp_pos 1).le
            (by linarith [(A.test i).geometry.constant_positive])) hTpos) (Real.exp_pos _).le
      _ = G.sourcePrecision / 2 * (Real.exp (J / 4) * Real.exp (J / 2)) := by ring
      _ ≤ G.sourcePrecision / 2 * Real.exp J := mul_le_mul_of_nonneg_left hsplit (by positivity)
  have hcond₂ : Real.exp (c * g0) * (2 + |B.sideWeight| * (m : ℝ)) ≤
      G.sourcePrecision / 2 * (A.test i).path.joinCost t z.re := by
    have hsmall : 2 + W' * (m : ℝ) ≤ G.sourcePrecision / 2 * Real.exp (J / 4) := by
      have h1 : 1 + J / 4 ≤ Real.exp (J / 4) := by linarith [Real.add_one_le_exp (J / 4)]
      have h2 : 2 / G.sourcePrecision * (2 + W' * (m : ℝ)) ≤ J / 4 := by rw [hT₃] at hJT₃; linarith
      have h3 : 2 + W' * (m : ℝ) = G.sourcePrecision / 2 *
          (2 / G.sourcePrecision * (2 + W' * (m : ℝ))) := by field_simp
      rw [h3]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hJt' : Real.exp (J / 4) * Real.exp (J / 4) ≤ (A.test i).path.joinCost t z.re := by
      rw [← Real.exp_add]
      exact (Real.exp_le_exp.mpr (by linarith)).trans hJt
    calc _ ≤ Real.exp (J / 4) * (G.sourcePrecision / 2 * Real.exp (J / 4)) :=
          mul_le_mul hΦ hsmall (by positivity) (Real.exp_pos _).le
      _ = G.sourcePrecision / 2 * (Real.exp (J / 4) * Real.exp (J / 4)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hJt' (by positivity)
  exact join_source_ratio_core B ht hmech hz hnz herrz herrBz hfp6 htp hΔ hΦ0 hcond₁ hcond₂

end Hilbert16.PackageProofs.SourceRatios
