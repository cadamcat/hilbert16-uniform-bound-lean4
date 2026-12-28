import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.CoupledGrowth.Top.ProxyClosure
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.CutoffEnvelope
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.InnerGrowth
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.Pending.OuterCoupledGrowth
import Hilbert16.Separation.Pending.ReferenceBackstep
import Hilbert16.Separation.Pending.RootCoupledGrowth
import Hilbert16.Separation.ProxyGrowth
/-!
Propagation of the coupled growth bound `log⁺|G| ≤ C Re Z_p + C D_{p-1}`
through the isolated inner joins, with the side and safe-column
improvements, on the original coupled domain and on a proxy domain, at
every coupling depth. The first-band case used by the main theorem is
assembled separately in `CoupledGrowthPackage`.
Source: §3, lines 435–500 and 1376–1394.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The propagated bound on the replaced inner bands, at a coupling depth past
the first band, after a fixed backstep, with the safe-column improvement on a
column that is also safe for the raw packets.
The proof is an induction over the inner levels `q < p`. From level `q` to
`q + 1`, on the level-`q` domain cut at the good contour of band `q`, the
coupled function agrees with the raw outer child on the collar up to the
exponentially small join error; divide by `exp (C' Ẑ_{q+1})`, subtract the
Cauchy transform of the sources and apply the logarithmic maximum principle
with the barriers `δ Re (Ẑ_q e^{a₀ s})` and
`C₀ e^{f_q(u_b)} e^{-κ (X - f_q(u_b))} cos (κ Y)`, `X + i Y = log Ẑ_q`, from a
safe left column `u_b` one fixed backstep earlier. Here `Ẑ_q`, `Ẑ_{q+1}` are
holomorphic corrections of the interpolated level-`q` rates on that domain,
across both lateral determinations; the infinity barrier is positive only if
`Im log Ẑ_q` is known to within a small fraction of the angular margin
`ε_q / Λ_q` near the good contour. The safe-column improvement uses the box
`|X - f_q(u_*)| ≤ R`, `R = C₁ log (2 + D_q)`.
Source: 03-separation.tex:276–277, 321–433, 450–500, 1376–1394. -/
theorem exists_coupled_inner_growth (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) :
    Nonempty (CoupledInnerGrowth G) :=
  coupledInnerGrowth_of_proxies G Q hp

/-- The raw coupled growth bound after a fixed backstep at a coupling depth
past the first band: the raw estimates on the pure outer piece and the
propagated bound on the replaced inner bands.
Source: 03-separation.tex:435–500, 1376–1394. -/
theorem exists_coupled_raw_growth_inner (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) : Nonempty (CoupledGrowth G) :=
  coupledGrowth_of_inner G Q (exists_coupled_inner_growth G Q hp).some

/-- The raw coupled growth bound after a fixed backstep, with the
exceptional term absent near the outer side and on safe columns. At the first
band it is the raw bound; past it, it is propagated through the inner joins.
Source: 03-separation.tex:435–500, 1376–1394. -/
theorem exists_coupled_raw_growth (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) : Nonempty (CoupledGrowth G) := by
  by_cases hp : p.val = 0
  · exact exists_coupled_raw_growth_root G Q hp
  · exact exists_coupled_raw_growth_inner G Q (Nat.pos_of_ne_zero hp)

/-- At a nonroot index, the raw growth bound without the exceptional term on
the actual proxy side. The raw side improvement is available on the original
outer near side; the proxy side is the zero set of the corrected barrier.
Source: 03-separation.tex:325–331, 413–433, 497. -/
theorem exists_coupled_proxy_side_growth (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (raw : CoupledGrowth G) (hp : 0 < p.val) :
    ∃ (farS : CoupledFarThreshold G) (Cs : ℝ), 0 ≤ Cs ∧
      ∀ i z, z ∈ frontier (B.domain i) → B.x i z = 0 →
        farS.threshold.Ready (A.test i).path z.re →
        (A.test i).workingAnchor - R.backstep + raw.backstep ≤ z.re →
        (A.test i).workingAnchor - R.backstep < z.re →
        logPlusNorm (B.value i z) ≤ Cs * (B.scale i p z).re := by
  obtain ⟨Ub, hUb⟩ := eventually_atTop.mp
    ((B.error.tends_zero.eventually (gt_mem_nhds one_pos)).and
      (A.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))))
  obtain ⟨T0, hT01, hT0⟩ := exists_exp_div_pow_ge_affine 1 1 0 2 Q.bufferPower one_pos one_pos
  set T := T0 + 3 with hTdef
  have hT : 3 ≤ T := by linarith
  have hTbuf : ∀ f : ℝ, T ≤ f → 0 * f + 2 ≤ 1 * Real.exp f / (1 * (1 + f) ^ Q.bufferPower) :=
    fun f hf => hT0 f (by linarith)
  have hUb' : ∀ v, Ub ≤ v → B.error.value v < 1 ∧ A.geometry_error.value v < 1 / 2 :=
    fun v hv => hUb v hv
  let base := appendRateThreshold B.far raw.threshold raw.threshold_expressions
  obtain ⟨floor, hfloorBase, hfloor⟩ := exists_coupled_threshold_real_floor base (Ub + 1)
  have hK0 : 0 < raw.constant := raw.constant_positive
  refine ⟨enlargeCoupledFarThreshold floor (T + 1), 2 * raw.constant, by positivity, ?_⟩
  intro i z hzf hx hready hmargin hzw
  have hz := frontier_subset_closure hzf
  have hfl := raiseComparisonThreshold_ready_base hready
  have hrawReady := (appendRateThreshold_ready (hfloorBase i z.re hfl)).2
  have hBready := (appendRateThreshold_ready (hfloorBase i z.re hfl)).1
  have hstart := commonStart_le_of_mem_closure_proxy B hz
  have hU := hfloor i z.re ((A.test i).geometry.path_start.trans hstart) hfl
  have hfp : T + 1 ≤ (A.test i).path.referenceLog p z.re := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
    have hl := raiseComparisonThreshold_level hready he
    rw [hexpr] at hl
    exact hl
  obtain ⟨sign, hzo, hzfr⟩ := B.side_fringe i z hzf hx
  have hside := raw.side_growth i sign z hmargin hzo hzfr hrawReady
  set W : Set ℂ := coupledDomain (A.test i).geometry sign p ∩
    {w : ℂ | Ub < w.re ∧ (A.test i).workingAnchor - R.backstep < w.re} with hW
  have hWopen : IsOpen W := (Q.domains_open i sign).inter
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_re))
  have hzW : z ∈ W := ⟨hzo, show Ub < z.re by linarith, hzw⟩
  have hcl : z ∈ closure (B.domain i ∩ W) := by
    have := hWopen.inter_closure ⟨hzW, hz⟩
    rwa [inter_comm] at this
  have hsub : B.domain i ∩ W ⊆ closure (B.domain i) := inter_subset_left.trans subset_closure
  have hfull : z ∈ fullCoupledDomain (A.test i).geometry p := ⟨sign, hzo⟩
  have hfullOpen := fullCoupledDomain_isOpen Q i
  have hvalAt : ContinuousAt (fullCoupledValue G i) z :=
    (contDiffOn_fullCoupledValue Q i z hfull
      ⟨hzw.le, raw.source_ready i z.re hrawReady⟩).continuousAt
  have hrateAt : ContinuousAt (fullCoupledRate G i p) z :=
    ((contDiffOn_fullCoupledRate Q i p le_rfl).continuousOn z hfull).continuousAt
      (hfullOpen.mem_nhds hfull)
  have hvalue : ∀ w ∈ B.domain i, B.value i w = fullCoupledValue G i w := by
    rintro w ⟨s', hw'⟩
    rw [B.value_on i s' hw', fullCoupledValue_eqOn Q i s' ((B.narrowing i).coupled_subset s' hw')]
  have hrate : ∀ w ∈ B.domain i, B.rawRate i p w = fullCoupledRate G i p w := by
    rintro w ⟨s', hw'⟩
    rw [B.rate_on i s' p le_rfl hw',
      fullCoupledRate_eqOn Q i s' p le_rfl ((B.narrowing i).coupled_subset s' hw')]
  haveI : (𝓝[B.domain i ∩ W] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hvz : B.value i z = (G.packet i sign).value z := by
    have hsubW : B.domain i ∩ W ⊆ closure (fullCoupledDomain (B.narrowing i).geometry p) ∩
        {w | (A.test i).workingAnchor - R.backstep ≤ w.re ∧
          B.far.threshold.Ready (A.test i).path w.re} :=
      fun w hw => ⟨subset_closure hw.1, le_of_lt hw.2.2.2, B.ready i w hw.1⟩
    have h1 := ((B.value_continuous i) z ⟨hz, hzw.le, hBready⟩).mono hsubW
    have h3 : Tendsto (B.value i) (𝓝[B.domain i ∩ W] z) (𝓝 (fullCoupledValue G i z)) :=
      hvalAt.continuousWithinAt.tendsto.congr'
        (eventually_nhdsWithin_of_forall fun w hw => (hvalue w hw.1).symm)
    rw [tendsto_nhds_unique h1.tendsto h3]
    exact fullCoupledValue_eqOn Q i sign hzo
  have hscaleCont : ContinuousWithinAt
      (fun w => ‖B.scale i p w - fullCoupledRate G i p w‖) (B.domain i ∩ W) z :=
    ((((B.scale_holomorphic i p le_rfl).continuousOn z hz).mono hsub).sub
      hrateAt.continuousWithinAt).norm
  have hnear : ‖B.scale i p z - fullCoupledRate G i p z‖ ≤ 1 := by
    refine ContinuousWithinAt.closure_le (f := fun w => ‖B.scale i p w - fullCoupledRate G i p w‖)
      (g := fun _ => (1 : ℝ)) hcl hscaleCont continuousWithinAt_const ?_
    rintro w ⟨hw, -, hwU, -⟩
    have happrox := B.scale_approximation i p w le_rfl hw
    rw [hrate w hw] at happrox
    exact happrox.trans (hUb' w.re (le_of_lt hwU)).1.le
  rw [fullCoupledRate_eqOn Q i sign p le_rfl hzo] at hnear
  have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans hnear)).1
  simp only [Complex.sub_re] at hre
  have h1 := (proxy_scale_and_log_re_ge_one_of_mem_closure Q B hUb' hT hTbuf hz
    (by linarith) (by linarith)).1
  rw [hvz]
  nlinarith

/-- The same growth bound on a holomorphic proxy domain, measured by the
proxy scale, with the improvement on the proxy side and on safe columns.
At the root index no backstep is needed.
Source: 03-separation.tex:435–500, 799–820. -/
theorem exists_coupled_proxy_growth (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (raw : CoupledGrowth G) : Nonempty (CoupledProxyGrowth G B) := by
  by_cases hp0 : p.val = 0
  · exact Hilbert16.PackageProofs.CoupledGrowth.root_proxy_growth Q B hp0
  · obtain ⟨farS, Cs, hCs, hside⟩ :=
      exists_coupled_proxy_side_growth G Q B raw (Nat.pos_of_ne_zero hp0)
    exact coupledProxyGrowth_of_raw Q B raw (Nat.pos_of_ne_zero hp0) farS hCs hside

/-- The width of the fixed backstep of the coupled growth at coupling depth `levels`, for the offset bound `o` of the
inner proxies and the step `step` of the fixed backstep: zero at the first band; past it the widths of the propagated and
safe growth at the last inner level, plus one. -/
def coupledGrowthWidth (o step : ℝ) (levels : ℕ) : ℝ :=
  if levels = 0 then 0 else innerGrowthWidth o step (levels - 1) + innerSafeWidth o step (levels - 1) + 1

/-- The raw coupled growth bound after a fixed backstep whose width is fixed before the family: at a lower rate
constant `c` of the reference logarithms (on a certified family the rate constant of the datum,
`SelectedHistoryFamily.rate`) and with the offsets of the inner proxies at most `o` (zero at their producer), the
backstep is at most `coupledGrowthWidth o (c log 3 + |safe length|) p`, a function of `c`, the coupling depth, `o` and
the safe length of the request. Every other constant of the family enters thresholds only.
Source: 03-separation.tex:435–500,1376–1394; 02-flags.tex:501–508. -/
theorem exists_coupled_raw_growth_within (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) {c : ℝ} (hc : 0 < c) (rate : ReferenceRateBelow A c) {o : ℝ}
    (offset : ∀ hp : 0 < p.val, (Q.inner_proxies hp).offset ≤ o) :
    ∃ g : CoupledGrowth G,
      g.backstep ≤ coupledGrowthWidth o (c * Real.log 3 + |R.safeIntervalLength|) p.val := by
  by_cases hp : p.val = 0
  · obtain ⟨g, hg⟩ := exists_coupled_raw_growth_root_within G Q hp
    refine ⟨g, ?_⟩
    rw [hg]
    simp only [coupledGrowthWidth, if_pos hp, le_refl]
  · have hp' : 0 < p.val := Nat.pos_of_ne_zero hp
    obtain ⟨H, hH⟩ := coupledInnerGrowth_within_of_proxies G Q hp' hc rate
    obtain ⟨g, hg⟩ := coupledGrowth_within_of_inner G Q H
    refine ⟨g, ?_⟩
    rw [hg]
    simp only [coupledGrowthWidth, if_neg hp]
    have h₁ := innerGrowthWidth_mono (step := c * Real.log 3 + |R.safeIntervalLength|) (offset hp') (p.val - 1)
    have h₂ := innerSafeWidth_mono (step := c * Real.log 3 + |R.safeIntervalLength|) (offset hp') (p.val - 1)
    linarith

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_coupled_raw_growth
#print axioms Hilbert16.Separation.exists_coupled_proxy_growth
#print axioms Hilbert16.Separation.exists_coupled_raw_growth_within
