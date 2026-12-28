import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.LaterScaleSpeeds
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart4
import Hilbert16.Separation.BandComparisons
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CutoffEnvelope
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.CutoffLog
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.SecondaryCosine
import Hilbert16.Separation.SourceGeometry
/-!
Escape of the supported source costs against the positive proxy barrier:
`U/x → ∞` uniformly on the supported sources of a fixed coupled calculation.
Source: §3, lines 549–550 and 760–795.
-/

open Set Filter Hilbert16.Blueprint
open scoped BigOperators

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- Every active cutoff source dominates any fixed multiple of the scale of
the leading child of its dependent node, after the secondary cosine and the
background losses are absorbed. Source: 03-separation.tex:379–411, 776–786. -/
theorem exists_cutoffSource_scaled_leading_threshold (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) {M : ℝ} (hM : 0 < M) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      (∀ i u, far.threshold.Ready (A.test i).path u →
        Antitone (fun l => (A.test i).path.referenceLog l u)) ∧
      ∀ i sign (q : Fin (G.packet i sign).sourceCount) (rule : C.Cutoff) (r : Fin m)
        (hrj : r < (G.packet i sign).sourceBand q) (hr : r ∉ Set.range F.freeNode)
        (hbefore : ∀ l, l < (G.packet i sign).sourceBand q → F.coefficient r l = 0)
        (cosineNode : Option (Fin m))
        (hlater : ∀ l, cosineNode = some l → (G.packet i sign).sourceBand q ≤ l),
        ((G.packet i sign).source q).mechanism = .cutoff rule r hrj hr hbefore cosineNode hlater →
        ∀ child : Fin m, 0 < F.coefficient r child → (∀ l, l < child → F.coefficient r l = 0) →
        ∀ z, z ∈ coupledDomain (A.test i).geometry sign p →
          far.threshold.Ready (A.test i).path z.re → ((G.packet i sign).source q).value z ≠ 0 →
          M * (A.test i).path.scale child z.re ≤ ((G.packet i sign).source q).cost z := by
  obtain ⟨a, ha, hcoeff⟩ := exists_positive_coefficient_lower F.coefficient
  obtain ⟨base, hbase, _, hlog⟩ := exists_supported_cutoff_log_threshold G Q
  obtain ⟨base', K, hK, hbase', hcosine⟩ := exists_secondary_cosine_threshold base Q
  have hcM : 0 < G.sourcePrecision / M := div_pos G.sourcePrecision_positive hM
  obtain ⟨T, hT1, hT⟩ := exists_cutoff_loss_absorption a (2 * (A.commonBound + 1))
    ((R.taylorOrder + 2 : ℝ) * A.commonBound) K (G.sourcePrecision / M)
    (Q.bufferPower + 5) Q.bufferPower ha (by linarith [A.commonBound_positive])
  let far := enlargeCoupledFarThreshold base' T
  refine ⟨far, fun i u h => hbase i u (hbase' i u (raiseComparisonThreshold_ready_base h)),
    fun i u h => referenceLog_antitone_of_enlarged_ready base' (zero_le_one.trans hT1) h, ?_⟩
  intro i sign q rule r hrj hr hbefore cosineNode hlater hmechanism child hpositive hchildbefore
    z hz hready hnonzero
  have hjchild := cutoff_leading_at_or_after_band hpositive hbefore
  have hready' := raiseComparisonThreshold_ready_base hready
  have hready0 := hbase' i z.re hready'
  have hband := (G.packet i sign).source_in_band q hnonzero
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons child
  have hfT := raiseComparisonThreshold_level hready he
  rw [hexpr] at hfT
  change T ≤ (A.test i).path.referenceLog child z.re at hfT
  let f := (A.test i).path.referenceLog child z.re
  let g := (((A.test i).geometry.determination sign ((G.packet i sign).sourceBand q)).logarithm r z).re
  let H := -1 - (Q.bufferPower : ℝ) * (f + Real.log K)
  have hf1 : 1 ≤ f := hT1.trans hfT
  have hleading := hlog i sign q r child z hz hready0 hnonzero hr hrj hjchild hpositive hchildbefore
  have hden : 0 < 2 * (A.commonBound + 1) * (1 + f) ^ (Q.bufferPower + 5) := by
    exact mul_pos (by linarith [A.commonBound_positive]) (pow_pos (by linarith) _)
  have hnum := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hcoeff r child hpositive) (Real.exp_pos f).le) hden.le
  have hloglower : a * Real.exp f /
      (2 * (A.commonBound + 1) * (1 + f) ^ (Q.bufferPower + 5)) -
        (R.taylorOrder + 2 : ℝ) * A.commonBound ≤ g :=
    (sub_le_sub_right hnum _).trans hleading
  have hscalar := hT f hfT
  have hlogcost : f ≤ Real.log (G.sourcePrecision / M) + g + H := by
    dsimp only [H]
    linarith
  have hcost := ((G.packet i sign).source q).cost_comparison z hband
    (far.packet_ready i z.re hready) hnonzero
  rw [hmechanism] at hcost
  have hbaseline : Real.exp f ≤ G.sourcePrecision / M *
      (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z := by
    cases cosineNode with
    | none =>
      change Real.exp f ≤ G.sourcePrecision / M * Real.exp g
      calc
        _ ≤ Real.exp (Real.log (G.sourcePrecision / M) + g) :=
          Real.exp_le_exp.mpr (by
            have hH : H ≤ 0 := by
              have hlogK := Real.log_nonneg hK.le
              have hproduct : 0 ≤ (Q.bufferPower : ℝ) * (f + Real.log K) :=
                mul_nonneg (Nat.cast_nonneg _) (by linarith)
              dsimp only [H]
              linarith
            linarith)
        _ = _ := by rw [Real.exp_add, Real.exp_log hcM]
    | some l =>
      have hcos := hcosine i sign ((G.packet i sign).sourceBand q) r child l z hband hready'
        hr hrj (hlater l rfl) hchildbefore
      change Real.exp H ≤ Real.cos _ at hcos
      change Real.exp f ≤ G.sourcePrecision / M * (Real.exp g * Real.cos _)
      calc
        _ ≤ Real.exp (Real.log (G.sourcePrecision / M) + g + H) := Real.exp_le_exp.mpr hlogcost
        _ = G.sourcePrecision / M * (Real.exp g * Real.exp H) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log hcM]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le) hcM.le
  have hbasenonneg : 0 ≤
      (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z := by
    have hproduct := (Real.exp_pos f).trans_le hbaseline
    exact ((mul_pos_iff_of_pos_left hcM).mp hproduct).le
  have hscaled : M * Real.exp f ≤ G.sourcePrecision *
      (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z := by
    have := mul_le_mul_of_nonneg_left hbaseline hM.le
    calc M * Real.exp f ≤ M * (G.sourcePrecision / M * _) := this
      _ = _ := by field_simp
  change M * Real.exp f ≤ _
  exact hscaled.trans
    ((mul_le_mul_of_nonneg_right (G.source_cost i sign q) hbasenonneg).trans hcost)

/-- `x² ≤ eˣ` once `x ≥ 6`. -/
theorem sq_le_exp_of_six_le {x : ℝ} (hx : 6 ≤ x) : x ^ 2 ≤ Real.exp x := by
  have h := Real.pow_div_factorial_le_exp x (by linarith) 3
  have h6 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h6] at h
  have hcube : x ^ 2 * 6 ≤ x ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ x - 6)]
  have : x ^ 2 ≤ x ^ 3 / 6 := by rw [le_div_iff₀ (by norm_num)]; exact hcube
  linarith

/-- A fixed multiple of a fixed power of `1 + log x` is eventually below `x`. -/
theorem exists_polylog_le_self (c : ℝ) (P : ℕ) (hc : 0 < c) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ x : ℝ, T ≤ x → c * (1 + Real.log x) ^ P ≤ x := by
  obtain ⟨T, hT1, hT⟩ := exists_exp_div_pow_ge_affine 1 c 0 1 P one_pos hc
  refine ⟨Real.exp T, Real.one_le_exp (by linarith), ?_⟩
  intro x hx
  have hxpos : 0 < x := (Real.exp_pos T).trans_le hx
  have hy : T ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hx
  have hlog0 : 0 ≤ Real.log x := by linarith
  have h := hT (Real.log x) hy
  rw [Real.exp_log hxpos] at h
  have hden : 0 < c * (1 + Real.log x) ^ P := mul_pos hc (pow_pos (by linarith) _)
  have h' := (le_div_iff₀ hden).mp h
  simp only [zero_mul, zero_add, one_mul] at h'
  exact h'

/-- A rate of polynomial-logarithmic size is eventually below the exponential. -/
theorem exists_rate_polylog_le_exp (c : ℝ) (P : ℕ) (hc : 0 < c) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ x : ℝ, T ≤ x → c * x * (1 + Real.log x) ^ P ≤ Real.exp x := by
  obtain ⟨T, hT1, hT⟩ := exists_polylog_le_self c P hc
  refine ⟨max T 6, le_max_of_le_left hT1, ?_⟩
  intro x hx
  have hx6 : 6 ≤ x := (le_max_right _ _).trans hx
  have h := hT x ((le_max_left _ _).trans hx)
  calc c * x * (1 + Real.log x) ^ P = x * (c * (1 + Real.log x) ^ P) := by ring
    _ ≤ x * x := mul_le_mul_of_nonneg_left h (by linarith)
    _ = x ^ 2 := by ring
    _ ≤ Real.exp x := sq_le_exp_of_six_le hx6

/-- The real part of a barrier expression is bounded by absolute values of its
real parts and the norm of its fractional-power term. -/
theorem re_sub_mul_sum_sub_le {s : Fin m → ℂ} (a c : ℂ) {W : ℝ} (hW : 0 ≤ W)
    (S : Finset (Fin m)) :
    (a - (W : ℂ) * ∑ l ∈ S, s l - c).re ≤ |a.re| + W * ∑ l ∈ S, |(s l).re| + ‖c‖ := by
  have hsum : ((W : ℂ) * ∑ l ∈ S, s l).re = W * ∑ l ∈ S, (s l).re := by
    rw [Complex.re_ofReal_mul, Complex.re_sum]
  rw [Complex.sub_re, Complex.sub_re, hsum]
  have h1 : -(∑ l ∈ S, (s l).re) ≤ ∑ l ∈ S, |(s l).re| := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun l _ => neg_le_abs _
  have h2 : -(W * ∑ l ∈ S, (s l).re) ≤ W * ∑ l ∈ S, |(s l).re| := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left h1 hW
  have h3 : -c.re ≤ ‖c‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm c)
  have h4 := le_abs_self a.re
  linarith

/-- The fractional-power denominator of the side expression has at least
quadratic size. -/
theorem norm_div_exp_mul_log_le {s w : ℂ} {K : ℝ} (hK : 2 ≤ K) (hw : 1 ≤ ‖w‖) :
    ‖s / Complex.exp ((K : ℂ) * Complex.log w)‖ ≤ ‖s‖ / ‖w‖ ^ 2 := by
  rw [norm_div, Complex.norm_exp]
  have hre : ((K : ℂ) * Complex.log w).re = K * Real.log ‖w‖ := by
    rw [Complex.re_ofReal_mul, Complex.log_re]
  rw [hre]
  have hlog : 0 ≤ Real.log ‖w‖ := Real.log_nonneg hw
  have hpos : 0 < ‖w‖ := lt_of_lt_of_le one_pos hw
  have hsq : ‖w‖ ^ 2 ≤ Real.exp (K * Real.log ‖w‖) := by
    have heq : ‖w‖ ^ 2 = Real.exp (2 * Real.log ‖w‖) := by
      rw [show (2 : ℝ) * Real.log ‖w‖ = Real.log (‖w‖ ^ 2) by rw [Real.log_pow]; norm_num,
        Real.exp_log (by positivity)]
    rw [heq]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hK hlog)
  exact div_le_div_of_nonneg_left (norm_nonneg s) (pow_pos hpos 2) hsq

/-- A real interpolation changes a real part by at most the difference norm. -/
theorem interpolation_re_abs_le (a b : ℂ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    |((1 - (θ : ℂ)) * a + (θ : ℂ) * b).re| ≤ |a.re| + ‖b - a‖ := by
  have heq : (1 - (θ : ℂ)) * a + (θ : ℂ) * b = a + (θ : ℂ) * (b - a) := by ring
  rw [heq, Complex.add_re]
  have h1 : |((θ : ℂ) * (b - a)).re| ≤ ‖b - a‖ := by
    calc _ ≤ ‖(θ : ℂ) * (b - a)‖ := Complex.abs_re_le_norm _
      _ = |θ| * ‖b - a‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 * ‖b - a‖ := mul_le_mul_of_nonneg_right
          (by rw [abs_of_nonneg hθ.1]; exact hθ.2) (norm_nonneg _)
      _ = _ := one_mul _
  exact (abs_add_le _ _).trans (by linarith)

/-- A real interpolation has norm at most the sum of the norms. -/
theorem interpolation_norm_le (a b : ℂ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ‖(1 - (θ : ℂ)) * a + (θ : ℂ) * b‖ ≤ ‖a‖ + ‖b‖ := by
  have h1 : ‖1 - (θ : ℂ)‖ ≤ 1 := by
    rw [show (1 : ℂ) - (θ : ℂ) = ((1 - θ : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by linarith [hθ.2])]
    linarith [hθ.1]
  have h2 : ‖(θ : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hθ.1]; exact hθ.2
  calc _ ≤ ‖(1 - (θ : ℂ)) * a‖ + ‖(θ : ℂ) * b‖ := norm_add_le _ _
    _ = ‖1 - (θ : ℂ)‖ * ‖a‖ + ‖(θ : ℂ)‖ * ‖b‖ := by rw [norm_mul, norm_mul]
    _ ≤ 1 * ‖a‖ + 1 * ‖b‖ := add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
        (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    _ = _ := by ring

/-- A real interpolation keeps a common lower bound for the real parts. -/
theorem interpolation_re_ge (a b : ℂ) {θ c : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (ha : c ≤ a.re) (hb : c ≤ b.re) :
    c ≤ ((1 - (θ : ℂ)) * a + (θ : ℂ) * b).re := by
  have heq : ((1 - (θ : ℂ)) * a + (θ : ℂ) * b).re = (1 - θ) * a.re + θ * b.re := by
    simp [Complex.add_re, Complex.mul_re]
  rw [heq]
  nlinarith [hθ.1, hθ.2]

/-- Selected-join sources escape the proxy barrier: on the join collar the
later real parts are a vanishing fraction of the join cost, and the
fractional-power term is below the join cost by the diverging gap.
Source: 03-separation.tex:617–630, 776–790. -/
theorem exists_joinSource_escape_barrier (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) {L : ℝ} (hL : 0 < L) :
    ∃ H : CoupledFarThreshold G,
      (∀ i u, H.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (q : Fin (G.packet i sign).sourceCount) (t : Fin m)
        (ht : t < (G.packet i sign).sourceBand q),
        ((G.packet i sign).source q).mechanism = .join t ht →
        ∀ z, z ∈ coupledDomain (B.narrowing i).geometry sign p →
          H.threshold.Ready (A.test i).path z.re → ((G.packet i sign).source q).value z ≠ 0 →
          L * B.x i z ≤ ((G.packet i sign).source q).cost z := by
  have hσ : 0 < G.sourcePrecision := G.sourcePrecision_positive
  have hK0 : 0 < G.bounds.constant := G.bounds.constant_positive
  have hC0 : 0 < A.commonBound := A.commonBound_positive
  set Cm : ℝ := 1 + |B.sideWeight| * (m : ℝ) with hCm
  have hCm1 : 1 ≤ Cm := by
    have : 0 ≤ |B.sideWeight| * (m : ℝ) := mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
    linarith
  set δ₁ : ℝ := min (1 / 2) (G.sourcePrecision / (4 * L * Cm)) with hδ₁
  have hδ₁pos : 0 < δ₁ := lt_min (by norm_num) (div_pos hσ (by positivity))
  set K₂ : ℝ := max (24 * Real.exp 1 * L / G.sourcePrecision)
    (4 * L * Cm * (2 * G.bounds.constant + 1) / G.sourcePrecision) with hK₂
  have hK₂pos : 0 < K₂ := lt_max_of_lt_left (by positivity)
  obtain ⟨Ta, hTa1, hTa⟩ := exists_polylog_le_self (2 * K₂ * A.commonBound) Q.polylogPower
    (by positivity)
  obtain ⟨Tb, hTb1, hTb⟩ := exists_rate_polylog_le_exp (2 * K₂ * A.commonBound) Q.polylogPower
    (by positivity)
  obtain ⟨adj, D, hD, hadjQ, hadj⟩ := exists_adjacent_band_join_estimate G Q
  obtain ⟨err, herrBase, herr⟩ := exists_coupled_threshold_error_and_height adj hδ₁pos
  obtain ⟨damp, hdampBase, hdamp⟩ := exists_join_damping_threshold G Q err hD.le
  obtain ⟨Ub, hUb⟩ := eventually_atTop.mp (B.error.tends_zero.eventually (gt_mem_nhds one_pos))
  obtain ⟨floor, hfloorBase, hfloor⟩ := exists_coupled_threshold_real_floor damp (max Ub 0)
  set level : ℝ := max (max Ta Tb) 6 with hlevel
  let H := enlargeCoupledFarThreshold floor level
  have hchain : ∀ i u, H.threshold.Ready (A.test i).path u → adj.threshold.Ready (A.test i).path u :=
    fun i u h => herrBase i u (hdampBase i u (hfloorBase i u (raiseComparisonThreshold_ready_base h)))
  refine ⟨H, fun i u h => hadjQ i u (hchain i u h), ?_⟩
  intro i sign q t ht hmech z hz hready hnonzero
  -- readiness
  have hrFloor := raiseComparisonThreshold_ready_base hready
  have hrDamp := hfloorBase i _ hrFloor
  have hrErr := hdampBase i _ hrDamp
  have hrAdj := herrBase i _ hrErr
  -- location of the source point
  have htp : t < p := lt_of_lt_of_le ht ((G.packet i sign).sourceBand_le q)
  have hzo := (B.narrowing i).coupled_subset sign hz
  have hfull : z ∈ fullCoupledDomain (B.narrowing i).geometry p := ⟨sign, hz⟩
  have hregion : z ∈ ((A.test i).geometry.room sign t).collar := by
    have hsupp := ((G.packet i sign).source q).support hnonzero
    rw [hmech] at hsupp
    exact hsupp
  have hband := (G.packet i sign).source_in_band q hnonzero
  have hstart : (A.test i).path.start < z.re := path_start_lt_of_band_mem _ hregion.1
  have hcommon : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hregion.1.1
  have hroom : ∀ s j, ((A.test i).geometry.room s j).start < z.re := by
    intro s j; rw [(A.test i).geometry.common_start]; exact hcommon
  -- numerical controls
  have heG : (A.test i).geometry.error.value z.re ≤ δ₁ := (herr i z.re hrErr hcommon).1
  have heG0 := (A.test i).geometry.error.nonnegative z.re
  have hu0 : max Ub 0 < z.re := hfloor i z.re hstart.le hrFloor
  have heB : B.error.value z.re ≤ 1 := (hUb z.re (le_of_lt ((le_max_left _ _).trans_lt hu0))).le
  have heB0 := B.error.nonnegative z.re
  have hfp : level ≤ (A.test i).path.referenceLog p z.re := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    exact h
  have hgap : level ≤ (A.test i).path.referenceLog t z.re - (A.test i).path.referenceLog p z.re := by
    obtain ⟨e, he, hexpr⟩ := A.gap_comparisons t p htp
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    dsimp only [RateExpression.eval] at h
    linarith
  set fp := (A.test i).path.referenceLog p z.re with hfpdef
  set ft := (A.test i).path.referenceLog t z.re with hftdef
  set eG := (A.test i).geometry.error.value z.re with heGdef
  set eB := B.error.value z.re with heBdef
  have hfp6 : 6 ≤ fp := (le_max_right _ _).trans hfp
  have hfpTa : Ta ≤ fp := ((le_max_left _ _).trans (le_max_left _ _)).trans hfp
  have hgTb : Tb ≤ ft - fp := ((le_max_right _ _).trans (le_max_left _ _)).trans hgap
  have hg1 : 1 ≤ ft - fp := hTb1.trans hgTb
  -- the join cost
  set J := (A.test i).path.joinCost t z.re with hJdef
  have hΛt : 0 < (A.test i).path.rate t z.re := (A.test i).geometry.rates_positive sign t z.re (hroom sign t)
  have hJpos : 0 < J := div_pos (Real.exp_pos _) hΛt
  -- the interpolation coefficient
  obtain ⟨θ, hθ, hθeq⟩ := ((G.packet i sign).joinRule t htp).real_range z hregion
  have hnx : t.val + 1 < m := by have := p.isLt; have : t.val < p.val := htp; omega
  let nx : Fin m := ⟨t.val + 1, hnx⟩
  have hnxpos : 0 < nx.val := Nat.succ_pos _
  have hprev : (⟨nx.val - 1, by omega⟩ : Fin m) = t := by apply Fin.ext; dsimp only [nx]; omega
  have hnxdom : z ∈ ((A.test i).geometry.room sign nx).domain := by
    apply (A.test i).geometry.entering_overlap sign nx hnxpos
    simpa only [hprev] using hregion
  have hnxp : nx ≤ p := Nat.succ_le_of_lt htp
  -- the adjacent determinations differ by a bounded amount
  have hΔ : G.bounds.constant * Real.exp (D * fp - G.bounds.joinPrecision * J) ≤
      2 * G.bounds.constant := by
    have hd := hdamp i t z.re htp.le hrDamp hcommon
    have hloss : 0 ≤ Q.cutoffLoss.value z.re * J := mul_nonneg (Q.cutoffLoss.nonnegative _) hJpos.le
    have h1 : Real.exp (D * fp - G.bounds.joinPrecision * J) ≤ 2 * Real.exp (-z.re) :=
      (Real.exp_le_exp.mpr (by linarith)).trans hd
    have h2 : Real.exp (-z.re) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [le_max_right Ub 0])
    calc G.bounds.constant * Real.exp (D * fp - G.bounds.joinPrecision * J) ≤
        G.bounds.constant * (2 * 1) := mul_le_mul_of_nonneg_left (by linarith) hK0.le
      _ = 2 * G.bounds.constant := by ring
  -- later real parts on the collar
  have hlater : ∀ l : Fin m, p ≤ l → |(B.scale i l z).re| ≤
      eG * J + 2 * G.bounds.constant + 1 := by
    intro l hpl
    have hrate := (G.packet i sign).rate_interpolation t htp l z hpl hregion hzo
    rw [← hθeq] at hrate
    have happrox : ‖B.scale i l z - (G.packet i sign).rate l z‖ ≤ eB := by
      rw [← B.rate_on i sign l hpl hz]
      exact B.scale_approximation i l z hpl hfull
    have hsmall := (A.test i).geometry.later_join_cost sign t l z (htp.trans_le hpl) hregion
    have hdiff := (hadj i sign t htp l z hregion (by have : p.val ≤ l.val := hpl; omega) hrAdj).2 hpl
    have hinterp := interpolation_re_abs_le
      (((A.test i).geometry.determination sign t).scale l z)
      (((A.test i).geometry.determination sign nx).scale l z) hθ
    have hre : |(B.scale i l z).re| ≤ |((G.packet i sign).rate l z).re| + eB := by
      have h1 : |(B.scale i l z - (G.packet i sign).rate l z).re| ≤ eB :=
        (Complex.abs_re_le_norm _).trans happrox
      rw [Complex.sub_re] at h1
      have := abs_sub_abs_le_abs_sub (B.scale i l z).re ((G.packet i sign).rate l z).re
      linarith
    rw [hrate] at hre
    have hdiff' : ‖((A.test i).geometry.determination sign nx).scale l z -
        ((A.test i).geometry.determination sign t).scale l z‖ ≤ 2 * G.bounds.constant := by
      rw [norm_sub_rev]; exact hdiff.trans hΔ
    linarith
  -- the outer scale and its logarithm
  have hscale_norm : ∀ j : Fin m, j ≤ p → z ∈ ((A.test i).geometry.room sign j).domain →
      ‖((A.test i).geometry.determination sign j).scale p z‖ ≤ Real.exp (fp + 1) := by
    intro j hjp hj
    have h := (A.test i).geometry.angular_real sign j p z hjp hj
    rw [BandDetermination.scale, Complex.norm_exp]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp h).2, heG.trans (min_le_left _ _)])
  have hSp : ‖B.scale i p z‖ ≤ 2 * Real.exp (fp + 1) + 1 := by
    have hrate := (G.packet i sign).rate_interpolation t htp p z le_rfl hregion hzo
    rw [← hθeq] at hrate
    have happrox : ‖B.scale i p z - (G.packet i sign).rate p z‖ ≤ eB := by
      rw [← B.rate_on i sign p le_rfl hz]
      exact B.scale_approximation i p z le_rfl hfull
    have hnorm := interpolation_norm_le
      (((A.test i).geometry.determination sign t).scale p z)
      (((A.test i).geometry.determination sign nx).scale p z) hθ
    rw [← hrate] at hnorm
    have h1 := hscale_norm t htp.le hregion.1
    have h2 := hscale_norm nx hnxp hnxdom
    have := norm_le_norm_add_norm_sub' (B.scale i p z) ((G.packet i sign).rate p z)
    linarith
  have hΛ : fp / 2 ≤ ‖B.logarithm i p z‖ := by
    have hraw := B.raw_log_join i sign t htp p z hregion hz
    rw [← hθeq] at hraw
    have happrox := B.logarithm_approximation i p z (Or.inl le_rfl) hfull
    have hlow : fp - eG ≤ (B.rawLog i p z).re := by
      rw [hraw]
      apply interpolation_re_ge _ _ hθ
      · have h := (A.test i).geometry.angular_real sign t p z htp.le hregion.1
        linarith [(abs_le.mp h).1]
      · have h := (A.test i).geometry.angular_real sign nx p z hnxp hnxdom
        linarith [(abs_le.mp h).1]
    have h1 : |(B.logarithm i p z - B.rawLog i p z).re| ≤ eB :=
      (Complex.abs_re_le_norm _).trans happrox
    rw [Complex.sub_re] at h1
    have h2 := Complex.re_le_norm (B.logarithm i p z)
    have h3 := (abs_le.mp h1).1
    have heG' : eG ≤ 1 / 2 := heG.trans (min_le_left _ _)
    linarith
  -- the barrier bound
  set W := (B.narrowing i).geometry.sideWeight with hWdef
  have hW0 : 0 ≤ W := (B.narrowing i).geometry.sideWeight_positive.le
  have hWb : W ≤ |B.sideWeight| := (B.side_weight_bound i).trans (le_abs_self _)
  have hx := re_sub_mul_sum_sub_le (s := fun l => B.scale i l z) (B.scale i p z)
    (B.scale i p z / Complex.exp (((B.narrowing i).geometry.sidePower : ℂ) *
      Complex.log (B.logarithm i p z))) hW0 (Finset.univ.filter (p < ·))
  have hxdef : B.x i z = (B.scale i p z - (W : ℂ) * ∑ l ∈ Finset.univ.filter (p < ·),
      B.scale i l z - B.scale i p z / Complex.exp (((B.narrowing i).geometry.sidePower : ℂ) *
        Complex.log (B.logarithm i p z))).re := rfl
  have hbound0 : 0 ≤ eG * J + 2 * G.bounds.constant + 1 := by positivity
  have hsum : ∑ l ∈ Finset.univ.filter (p < ·), |(B.scale i l z).re| ≤
      (m : ℝ) * (eG * J + 2 * G.bounds.constant + 1) := by
    calc _ ≤ (Finset.univ.filter (p < ·)).card • (eG * J + 2 * G.bounds.constant + 1) :=
          Finset.sum_le_card_nsmul _ _ _ fun l hl => hlater l (Finset.mem_filter.mp hl).2.le
      _ = ((Finset.univ.filter (p < ·)).card : ℝ) * (eG * J + 2 * G.bounds.constant + 1) := by
          rw [nsmul_eq_mul]
      _ ≤ (m : ℝ) * (eG * J + 2 * G.bounds.constant + 1) := by
          apply mul_le_mul_of_nonneg_right _ hbound0
          have := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (p < ·)
          rw [Finset.card_univ, Fintype.card_fin] at this
          exact_mod_cast this
  have hthird : ‖B.scale i p z / Complex.exp (((B.narrowing i).geometry.sidePower : ℂ) *
      Complex.log (B.logarithm i p z))‖ ≤ 12 * Real.exp 1 * Real.exp fp / fp ^ 2 := by
    have hw1 : 1 ≤ ‖B.logarithm i p z‖ := by linarith
    refine (norm_div_exp_mul_log_le (B.narrowing i).geometry.sidePower_lower hw1).trans ?_
    have hfp0 : 0 < fp := by linarith
    have hsq : (fp / 2) ^ 2 ≤ ‖B.logarithm i p z‖ ^ 2 :=
      pow_le_pow_left₀ (by linarith) hΛ 2
    have hnum : ‖B.scale i p z‖ ≤ 3 * Real.exp 1 * Real.exp fp := by
      have h1 : 1 ≤ Real.exp 1 * Real.exp fp := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      rw [Real.exp_add, mul_comm (Real.exp fp)] at hSp
      linarith
    calc ‖B.scale i p z‖ / ‖B.logarithm i p z‖ ^ 2 ≤ ‖B.scale i p z‖ / (fp / 2) ^ 2 :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hsq
      _ ≤ 3 * Real.exp 1 * Real.exp fp / (fp / 2) ^ 2 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = 12 * Real.exp 1 * Real.exp fp / fp ^ 2 := by field_simp; ring
  -- the join cost dominates the outer scale over the fractional power
  have hJlarge : K₂ * Real.exp fp ≤ J * fp ^ 2 := by
    have hrates := ((A.test i).geometry.real_rate_bounds sign t p z.re (hroom sign t)).2
    have hgaps := ((A.test i).geometry.real_gap_bounds sign t t p z.re (hroom sign t) htp).2
    have hpoly : ∀ x : ℝ, 1 ≤ x → (A.test i).geometry.constant * x *
        (1 + Real.log x) ^ (A.test i).geometry.polylogPower ≤
          A.commonBound * x * (1 + Real.log x) ^ Q.polylogPower := by
      intro x hx
      have hlog := Real.log_nonneg hx
      apply mul_le_mul (mul_le_mul_of_nonneg_right (A.geometry_bound i) (by linarith))
        (pow_le_pow_right₀ (by linarith) (Q.polylog_bound i)) (pow_nonneg (by linarith) _)
        (mul_nonneg hC0.le (by linarith))
    have hΛp := hrates.trans (hpoly fp (by linarith))
    have hΛg := hgaps.trans (hpoly (ft - fp) hg1)
    have ha := hTa fp hfpTa
    have hb := hTb (ft - fp) hgTb
    have hΛtle : (A.test i).path.rate t z.re ≤
        A.commonBound * fp * (1 + Real.log fp) ^ Q.polylogPower +
          A.commonBound * (ft - fp) * (1 + Real.log (ft - fp)) ^ Q.polylogPower := by linarith
    have hfp0 : 0 ≤ fp := by linarith
    have hpart1 : K₂ * (A.commonBound * fp * (1 + Real.log fp) ^ Q.polylogPower) ≤ fp ^ 2 / 2 := by
      have := mul_le_mul_of_nonneg_left ha hfp0
      linarith
    have hpart2 : K₂ * (A.commonBound * (ft - fp) * (1 + Real.log (ft - fp)) ^ Q.polylogPower) ≤
        Real.exp (ft - fp) / 2 := by linarith
    have hexpg : 1 ≤ Real.exp (ft - fp) := Real.one_le_exp (by linarith)
    have hfp2 : 1 ≤ fp ^ 2 := one_le_pow₀ (by linarith)
    have hkey : K₂ * (A.test i).path.rate t z.re ≤ Real.exp (ft - fp) * fp ^ 2 := by
      have := mul_le_mul_of_nonneg_left hΛtle hK₂pos.le
      have q1 := mul_nonneg (by linarith : (0:ℝ) ≤ fp ^ 2) (by linarith : (0:ℝ) ≤ Real.exp (ft - fp) - 1)
      have q2 := mul_nonneg (Real.exp_pos (ft - fp)).le (by linarith : (0:ℝ) ≤ fp ^ 2 - 1)
      linarith
    have hJ : J * (A.test i).path.rate t z.re = Real.exp ft := by
      rw [hJdef, FreePath.joinCost, FreePath.scale]; field_simp; rfl
    have hsplit : Real.exp ft = Real.exp fp * Real.exp (ft - fp) := by
      rw [← Real.exp_add]; congr 1; ring
    have hmul := mul_le_mul_of_nonneg_left hkey (Real.exp_pos fp).le
    have hJ2 : J * fp ^ 2 * (A.test i).path.rate t z.re =
        fp ^ 2 * (Real.exp fp * Real.exp (ft - fp)) := by rw [← hsplit, ← hJ]; ring
    have : K₂ * Real.exp fp * (A.test i).path.rate t z.re ≤ J * fp ^ 2 * (A.test i).path.rate t z.re := by
      linarith
    exact le_of_mul_le_mul_right this hΛt
  have hJK : K₂ ≤ J := by
    have hsq := sq_le_exp_of_six_le hfp6
    have hfp2 : 0 < fp ^ 2 := by positivity
    have : K₂ * fp ^ 2 ≤ J * fp ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left hsq hK₂pos.le]
    exact le_of_mul_le_mul_right this hfp2
  -- cost
  have hcost := ((G.packet i sign).source q).cost_comparison z hband
    (H.packet_ready i z.re hready) hnonzero
  rw [hmech] at hcost
  change ((G.packet i sign).source q).costLower * J ≤ ((G.packet i sign).source q).cost z at hcost
  have hcostσ : G.sourcePrecision * J ≤ ((G.packet i sign).source q).cost z :=
    (mul_le_mul_of_nonneg_right (G.source_cost i sign q) hJpos.le).trans hcost
  -- final comparison
  have hxle : B.x i z ≤ Cm * (eG * J + 2 * G.bounds.constant + 1) +
      12 * Real.exp 1 * Real.exp fp / fp ^ 2 := by
    rw [hxdef]
    refine hx.trans ?_
    have h1 := hlater p le_rfl
    have h2 : W * ∑ l ∈ Finset.univ.filter (p < ·), |(B.scale i l z).re| ≤
        |B.sideWeight| * ((m : ℝ) * (eG * J + 2 * G.bounds.constant + 1)) :=
      mul_le_mul hWb hsum (Finset.sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)
    rw [hCm]
    linarith
  have heGσ : L * Cm * eG ≤ G.sourcePrecision / 4 := by
    have h := heG.trans (min_le_right _ _)
    have hpos : 0 < 4 * L * Cm := by positivity
    rw [le_div_iff₀ hpos] at h
    linarith
  have hK₂a : 24 * Real.exp 1 * L / G.sourcePrecision ≤ K₂ := le_max_left _ _
  have hK₂b : 4 * L * Cm * (2 * G.bounds.constant + 1) / G.sourcePrecision ≤ K₂ := le_max_right _ _
  rw [div_le_iff₀ hσ] at hK₂a hK₂b
  have hfp2 : 0 < fp ^ 2 := pow_pos (by linarith) 2
  have hthirdL : L * (12 * Real.exp 1 * Real.exp fp / fp ^ 2) ≤ G.sourcePrecision * J / 2 := by
    rw [mul_div_assoc', div_le_iff₀ hfp2]
    have p1 := mul_le_mul_of_nonneg_right hK₂a (Real.exp_pos fp).le
    have p2 := mul_le_mul_of_nonneg_left hJlarge hσ.le
    linarith
  have hconstL : L * Cm * (2 * G.bounds.constant + 1) ≤ G.sourcePrecision * J / 4 := by
    linarith [mul_le_mul_of_nonneg_right hJK hσ.le]
  calc L * B.x i z ≤ L * (Cm * (eG * J + 2 * G.bounds.constant + 1) +
        12 * Real.exp 1 * Real.exp fp / fp ^ 2) := mul_le_mul_of_nonneg_left hxle hL.le
    _ = L * Cm * eG * J + L * Cm * (2 * G.bounds.constant + 1) +
        L * (12 * Real.exp 1 * Real.exp fp / fp ^ 2) := by ring
    _ ≤ G.sourcePrecision / 4 * J + G.sourcePrecision * J / 4 + G.sourcePrecision * J / 2 := by
        linarith [mul_le_mul_of_nonneg_right heGσ hJpos.le]
    _ = G.sourcePrecision * J := by ring
    _ ≤ _ := hcostσ

/-- Cutoff sources whose leading child is at most the outer index escape the
proxy barrier: their log-cost dominates the outer reference logarithm.
Source: 03-separation.tex:379–395, 776–786. -/
theorem exists_cutoffSource_escape_barrier_leading_le (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) {L : ℝ} (hL : 0 < L) :
    ∃ H : CoupledFarThreshold G,
      (∀ i u, H.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (q : Fin (G.packet i sign).sourceCount) (rule : C.Cutoff) (r : Fin m)
        (hrj : r < (G.packet i sign).sourceBand q) (hr : r ∉ Set.range F.freeNode)
        (hbefore : ∀ l, l < (G.packet i sign).sourceBand q → F.coefficient r l = 0)
        (cosineNode : Option (Fin m))
        (hlater : ∀ l, cosineNode = some l → (G.packet i sign).sourceBand q ≤ l),
        ((G.packet i sign).source q).mechanism = .cutoff rule r hrj hr hbefore cosineNode hlater →
        ∀ child : Fin m, 0 < F.coefficient r child → (∀ l, l < child → F.coefficient r l = 0) →
        child ≤ p →
        ∀ z, z ∈ coupledDomain (B.narrowing i).geometry sign p →
          H.threshold.Ready (A.test i).path z.re → ((G.packet i sign).source q).value z ≠ 0 →
          L * B.x i z ≤ ((G.packet i sign).source q).cost z := by
  obtain ⟨H, hHQ, horder, hcost⟩ :=
    exists_cutoffSource_scaled_leading_threshold G Q (mul_pos hL B.comparison_positive)
  refine ⟨H, hHQ, ?_⟩
  intro i sign q rule r hrj hr hbefore cosineNode hlater hmech child hpositive hchildbefore hchild
    z hz hready hnonzero
  have hfull : z ∈ fullCoupledDomain (B.narrowing i).geometry p := ⟨sign, hz⟩
  have hbarrier := B.barrier_bound i z (subset_closure hfull)
  have hscale : (A.test i).path.scale p z.re ≤ (A.test i).path.scale child z.re :=
    Real.exp_le_exp.mpr (horder i z.re hready hchild)
  have hx : B.x i z ≤ B.comparison * (A.test i).path.scale child z.re :=
    hbarrier.trans (mul_le_mul_of_nonneg_left hscale B.comparison_positive.le)
  have h := hcost i sign q rule r hrj hr hbefore cosineNode hlater hmech child hpositive
    hchildbefore z ((B.narrowing i).coupled_subset sign hz) hready hnonzero
  calc L * B.x i z ≤ L * (B.comparison * (A.test i).path.scale child z.re) :=
        mul_le_mul_of_nonneg_left hx hL.le
    _ = L * B.comparison * (A.test i).path.scale child z.re := by ring
    _ ≤ _ := h

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_cutoffSource_scaled_leading_threshold
#print axioms Hilbert16.Separation.exists_joinSource_escape_barrier
#print axioms Hilbert16.Separation.exists_cutoffSource_escape_barrier_leading_le
