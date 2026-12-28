import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.CoupledGrowth.Top.Thresholds
/-!
# First-band growth on the proxy closure

The first band has no entering exceptional term. Its retained real-part
buffer absorbs the absolute proxy error uniformly, and continuity extends
the resulting growth bound to the proxy side and every vertical column.
Source: 03-separation.tex:149–172,435–500,1376–1394.
-/

noncomputable section

namespace Hilbert16.PackageProofs.CoupledGrowth

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The proxy closure lies on the closed original path ray. -/
theorem commonStart_le_of_mem_closure_proxy (B : CoupledProxyFamily G) {i : ι} {z : ℂ}
    (hz : z ∈ closure (B.domain i)) : (A.test i).geometry.commonStart ≤ z.re := by
  have hsub : B.domain i ⊆ {w : ℂ | (A.test i).geometry.commonStart ≤ w.re} := by
    rintro w ⟨sign, hw⟩
    obtain ⟨j, _, hband, _⟩ := (B.narrowing i).coupled_subset sign hw
    have := hband.1
    rw [(A.test i).geometry.common_start] at this
    exact this.le
  exact closure_minimal hsub (isClosed_le continuous_const Complex.continuous_re) hz

/-- The nonnegative logarithm of the norm is continuous. -/
theorem continuous_logPlusNorm : Continuous logPlusNorm := by
  unfold logPlusNorm
  exact (continuous_const.max continuous_norm).log fun z =>
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'

/-- One permitted finite threshold gives growth at every window point of the
proxy domain, and at every closure point strictly inside the window, at the
first band, with a common constant. -/
theorem exists_proxy_closure_growth (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) (hp : p.val = 0) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u →
        B.far.threshold.Ready (A.test i).path u) ∧
      (∀ i w, w ∈ B.domain i → far.threshold.Ready (A.test i).path w.re →
        (A.test i).workingAnchor - R.backstep ≤ w.re →
        logPlusNorm (B.value i w) ≤ 2 * G.bounds.constant * (B.scale i p w).re) ∧
      ∀ i z, z ∈ closure (B.domain i) → far.threshold.Ready (A.test i).path z.re →
        (A.test i).workingAnchor - R.backstep < z.re →
        logPlusNorm (B.value i z) ≤ 2 * G.bounds.constant * (B.scale i p z).re := by
  obtain ⟨Ub, hUb⟩ := eventually_atTop.mp
    (B.error.tends_zero.eventually (gt_mem_nhds one_pos))
  obtain ⟨T0, _, hT0⟩ := exists_exp_div_pow_ge_affine 1 1 0 2 Q.bufferPower one_pos one_pos
  let T := max 0 T0
  obtain ⟨floor, hfloorBase, hfloor⟩ := exists_coupled_threshold_real_floor B.far (Ub + 1)
  let far := enlargeCoupledFarThreshold floor (T + 1)
  have hpoint : ∀ i w, w ∈ B.domain i → Ub < w.re →
      T < (A.test i).path.referenceLog p w.re →
      (A.test i).workingAnchor - R.backstep ≤ w.re →
      logPlusNorm (B.value i w) ≤ 2 * G.bounds.constant * (B.scale i p w).re := by
    intro i w hw hwU hwT hwin
    obtain ⟨sign, hws⟩ := id hw
    have hwo := (B.narrowing i).coupled_subset sign hws
    have hwready := B.far.packet_ready i w.re (B.ready i w hw)
    obtain ⟨hband, _, hrate⟩ := root_coupled_value_rate Q hp hwo ⟨hwin, hwready⟩
    have hgrowth := (rootCoupledGrowth Q hp).growth i sign w
      (by change _ - _ + 0 ≤ _; linarith) hwo hwready
    rw [← B.value_on i sign hws] at hgrowth
    have hD : (A.test i).path.enteringExceptional p = 0 := by
      unfold FreePath.enteringExceptional
      rw [dite_eq_right (by omega)]
    rw [hD, mul_zero, add_zero] at hgrowth
    change logPlusNorm (B.value i w) ≤
      G.bounds.constant * ((G.packet i sign).rate p w).re at hgrowth
    have happrox := B.scale_approximation i p w le_rfl hw
    rw [B.rate_on i sign p le_rfl hws] at happrox
    have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans happrox)).1
    simp only [Complex.sub_re] at hre
    have herr := hUb w.re hwU.le
    let f := (A.test i).path.referenceLog p w.re
    have hf0 : 0 ≤ f := (le_max_left 0 T0).trans hwT.le
    have hpowle : (1 + f) ^ (A.test i).geometry.bufferPower ≤ (1 + f) ^ Q.bufferPower :=
      pow_le_pow_right₀ (by linarith) (Q.buffer_bound i)
    have h2 := hT0 f ((le_max_right 0 T0).trans hwT.le)
    simp only [zero_mul, zero_add, one_mul] at h2
    have h3 : Real.exp f / (1 + f) ^ Q.bufferPower ≤
        Real.exp f / (1 + f) ^ (A.test i).geometry.bufferPower :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hpowle
    have hbuf := (A.test i).geometry.retained_buffer sign p p w le_rfl hband
    rw [← hrate] at hbuf
    change Real.exp f / (1 + f) ^ (A.test i).geometry.bufferPower ≤
      ((G.packet i sign).rate p w).re at hbuf
    have hK := G.bounds.constant_positive
    nlinarith
  have hlevels : ∀ i u, far.threshold.Ready (A.test i).path u → (A.test i).path.start ≤ u →
      Ub < u ∧ T < (A.test i).path.referenceLog p u := by
    intro i u hready hstart
    have hfl := raiseComparisonThreshold_ready_base hready
    have hU := hfloor i u hstart hfl
    have hfp : T + 1 ≤ (A.test i).path.referenceLog p u := by
      obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
      have hl := raiseComparisonThreshold_level hready he
      rw [hexpr] at hl
      exact hl
    exact ⟨by linarith, by linarith⟩
  refine ⟨far, fun i u h => hfloorBase i u (raiseComparisonThreshold_ready_base h), ?_, ?_⟩
  · intro i w hw hready hwin
    have hstart := commonStart_le_of_mem_closure_proxy B (subset_closure hw)
    obtain ⟨hU, hT⟩ := hlevels i w.re hready ((A.test i).geometry.path_start.trans hstart)
    exact hpoint i w hw hU hT hwin
  · intro i z hz hready hzs
    have hstart := commonStart_le_of_mem_closure_proxy B hz
    obtain ⟨hU, hT⟩ := hlevels i z.re hready ((A.test i).geometry.path_start.trans hstart)
    let V : Set ℂ := {w : ℂ | (Ub < w.re ∧ T < (A.test i).path.referenceLog p w.re) ∧
      (A.test i).workingAnchor - R.backstep < w.re}
    have hVopen : IsOpen V := by
      have hc : Continuous fun w : ℂ => (A.test i).path.referenceLog p w.re :=
        ((A.test i).path.referenceLog_smooth p).continuous.comp Complex.continuous_re
      exact ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt continuous_const hc)).inter (isOpen_lt continuous_const Complex.continuous_re)
    have hzV : z ∈ V := ⟨⟨hU, hT⟩, hzs⟩
    have hcl : z ∈ closure (B.domain i ∩ V) := by
      have := hVopen.inter_closure ⟨hzV, hz⟩
      rwa [inter_comm] at this
    have hsub : B.domain i ∩ V ⊆ closure (fullCoupledDomain (B.narrowing i).geometry p) ∩
        {w | (A.test i).workingAnchor - R.backstep ≤ w.re ∧
          B.far.threshold.Ready (A.test i).path w.re} :=
      fun w hw => ⟨subset_closure hw.1, le_of_lt hw.2.2, B.ready i w hw.1⟩
    have hvalc := continuous_logPlusNorm.comp_continuousOn (B.value_continuous i)
    have hscont : ContinuousOn (fun w => (B.scale i p w).re) (closure (B.domain i)) :=
      Complex.continuous_re.comp_continuousOn (B.scale_holomorphic i p le_rfl).continuousOn
    refine ContinuousWithinAt.closure_le (f := fun w => logPlusNorm (B.value i w))
      (g := fun w => 2 * G.bounds.constant * (B.scale i p w).re) hcl
      ((hvalc z ⟨hz, le_of_lt hzs,
        hfloorBase i z.re (raiseComparisonThreshold_ready_base hready)⟩).mono hsub)
      (continuousWithinAt_const.mul ((hscont z hz).mono fun w hw => (hsub hw).1)) ?_
    rintro w ⟨hw, ⟨hwU, hwT⟩, hws⟩
    exact hpoint i w hw hwU hwT hws.le

/-- The same first-band closure estimate supplies growth, the proxy-side
improvement and an individual safe column in each requested interval. -/
theorem root_proxy_growth (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) (hp : p.val = 0) : Nonempty (CoupledProxyGrowth G B) := by
  obtain ⟨far, hfar, hdomain, hbound⟩ := exists_proxy_closure_growth Q B hp
  refine ⟨{
    far := far
    proxy_ready := hfar
    backstep := 0
    backstep_nonnegative := le_rfl
    backstep_root := fun _ => rfl
    backstep_pos := fun h => by omega
    constant := 2 * G.bounds.constant
    constant_positive := mul_pos (by norm_num) G.bounds.constant_positive
    growth := ?_
    side_growth := ?_
    safe_columns := ?_ }⟩
  · intro i z hz hready hb
    have hD : (A.test i).path.enteringExceptional p = 0 := by
      unfold FreePath.enteringExceptional
      rw [dite_eq_right (by omega)]
    simpa only [hD, mul_zero, add_zero] using hdomain i z hz hready (by simpa using hb)
  · intro i z hz _ hready hb
    exact hbound i z (frontier_subset_closure hz) hready (by simpa using hb)
  · intro i a hb hready
    have ha : a + R.safeIntervalLength ∈ Icc a (a + R.safeIntervalLength) :=
      ⟨le_add_of_nonneg_right R.safeIntervalLength_positive.le, le_rfl⟩
    refine ⟨a + R.safeIntervalLength, ha, ?_⟩
    intro z hz hre
    have hb' : (A.test i).workingAnchor - R.backstep ≤ a := by simpa using hb
    exact hbound i z hz (by rw [hre]; exact hready _ ha)
      (by rw [hre]; linarith [R.safeIntervalLength_positive])

end Hilbert16.PackageProofs.CoupledGrowth
