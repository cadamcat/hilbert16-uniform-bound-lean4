import Mathlib.Analysis.Complex.ExponentialBounds
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BackwardWindows
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.Correction
import Hilbert16.Separation.DefectCorrection
import Hilbert16.Separation.GrowthMaximum
import Hilbert16.Separation.InnerBarrierAngle
import Hilbert16.Separation.InnerLevels
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.Pending.InnerBarrierMaximum
import Hilbert16.Separation.Pending.InnerGoodBandPiece
import Hilbert16.Separation.Pending.InnerGoodImBound
import Hilbert16.Separation.Pending.InnerGoodProxyDomain
import Hilbert16.Separation.Pending.InnerGoodSlab
import Hilbert16.Separation.Pending.InnerLateralGrowth
import Hilbert16.Separation.Pending.InnerProxyRealParts
import Hilbert16.Separation.Pending.OuterCoupledGrowth
import Hilbert16.Separation.Pending.ReferenceBackstep
import Hilbert16.Separation.ProxyGrowth
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.SourceEnvelopePackage
import Hilbert16.Separation.ValueCorrection
/-!
# The maximum-principle step at an inner level

On the level-`q` good-contour domain the barrier coordinate `log Ẑ_q` keeps
its angle inside `(-π/2, π/2)` with room for the tilt `e^{a₀ s}`; the
coupled function divided by `exp (C' Ẑ_{q+1})` differs from a holomorphic
function by a small Cauchy transform; and the logarithmic maximum principle
with the infinity barrier `δ Re (Ẑ_q e^{a₀ s})` and the left barrier
`C₀ e^{(1+κ) f_q(u_b)} Re (Ẑ_q^{-κ})` propagates the lateral bound.
Source: 03-separation.tex:450–481.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The barrier angle at an inner level. On the closed good-contour domain far
out, `Y = Im log Ẑ_q` lies in `(-π/2, π/2)`, `X = Re log Ẑ_q` is within one of
`f_q`, and the tilted scale keeps half of the real part:
`Re (Ẑ_q e^{a₀ s}) ≥ e^{a₀ u} Re Ẑ_q / 2`. Below the good contour of band `q`
the angle of `Z_{q,q}` stays below `π/2 - ε_q/Λ_q` while `a₀ |v| ≤ ε_q/(4Λ_q)`;
on an inner band `j < q` the gap `Im (L_j - L_q) ≈ v (Λ_j - Λ_q)` and the collar
bound keep `π/2 - |Im L_{q,j}| ≥ ε_j/(2Λ_j) + |v| (Λ_j - Λ_q)/2`; the proxy angle
error is `O(e^{-f_q})`. Source: 03-separation.tex:462–472; 02-flags.tex:581–597. -/
theorem inner_barrier_angle (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (q : Fin m) (hq : q < p) :
    ∃ (a₀ s : ℝ) (H : RateThreshold m), 0 < a₀ ∧ 0 ≤ s ∧
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i z, (A.test i).workingAnchor - R.backstep + s ≤ z.re → H.Ready (A.test i).path z.re →
      (∀ sign, signedHeight sign z ≤ ((A.test i).geometry.room sign q).good z.re) →
      |((Q.inner_proxies hp).logarithm i q z).im| < Real.pi / 2 ∧
      |((Q.inner_proxies hp).logarithm i q z).re - (A.test i).path.referenceLog q z.re| ≤ 1 ∧
      Real.exp (a₀ * z.re) / 2 * ((Q.inner_proxies hp).scale i q z).re ≤
        ((Q.inner_proxies hp).scale i q z * Complex.exp ((a₀ : ℂ) * z)).re :=
  inner_barrier_angle_of_proxies G Q hp q hq

/-- The level-`q` proxy domain is open. -/
theorem innerProxyDomain_isOpen {P : FreePath F} (geom : AngularGeometry P) (q : Fin m) :
    IsOpen (innerProxyDomain geom q) := by
  have heq : innerProxyDomain geom q = {z : ℂ | geom.commonStart < z.re} ∩
      ({z : ℂ | signedHeight true z < (geom.room true q).side z.re} ∩
        {z : ℂ | signedHeight false z < (geom.room false q).side z.re}) := by
    ext z
    simp only [innerProxyDomain, mem_ofPred_eq, mem_inter_iff, Bool.forall_bool]
    tauto
  rw [heq]
  have hh : ∀ sign, Continuous (fun z : ℂ => signedHeight sign z) := fun sign => by
    unfold signedHeight; fun_prop
  refine (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt (hh true) ?_).inter (isOpen_lt (hh false) ?_))
  · exact (geom.room true q).continuous_side.comp Complex.continuous_re
  · exact (geom.room false q).continuous_side.comp Complex.continuous_re

/-- The level-`q` good-contour domain is open. -/
theorem innerGoodDomain_isOpen {P : FreePath F} (geom : AngularGeometry P) (q : Fin m) :
    IsOpen (innerGoodDomain geom q) := by
  have heq : innerGoodDomain geom q = {z : ℂ | geom.commonStart < z.re} ∩
      ({z : ℂ | signedHeight true z < (geom.room true q).good z.re} ∩
        {z : ℂ | signedHeight false z < (geom.room false q).good z.re}) := by
    ext z
    simp only [innerGoodDomain, mem_ofPred_eq, mem_inter_iff, Bool.forall_bool]
    tauto
  rw [heq]
  have hh : ∀ sign, Continuous (fun z : ℂ => signedHeight sign z) := fun sign => by
    unfold signedHeight; fun_prop
  refine (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt (hh true) ?_).inter (isOpen_lt (hh false) ?_))
  · exact (geom.room true q).continuous_good.comp Complex.continuous_re
  · exact (geom.room false q).continuous_good.comp Complex.continuous_re

/-- The common start is nonnegative: the smallest reference logarithm is
`e^u`, and every reference logarithm exceeds one past the common start. -/
theorem commonStart_nonneg {P : FreePath F} (geom : AngularGeometry P) :
    0 ≤ geom.commonStart := by
  by_contra hneg
  push Not at hneg
  set u := geom.commonStart / 2 with hu
  have hu1 : geom.commonStart < u := by simp only [hu]; linarith
  have hu0 : u < 0 := by simp only [hu]; linarith
  have h1 := geom.reference_positive true P.smallestNode P.smallestNode u
    (by rw [geom.common_start]; exact hu1)
  rw [P.smallest_log u (lt_of_le_of_lt geom.path_start hu1)] at h1
  have : Real.exp u < 1 := (Real.exp_lt_exp.mpr hu0).trans_eq Real.exp_zero
  linarith

/-- The Cauchy correction at an inner level. For a fixed divisor constant
`c`, far enough out, the coupled function divided by `exp (c Ẑ_{q+1})` differs
from a holomorphic function on the good-contour domain past a left column by a
continuous function of norm at most one: the Cauchy transform of its
`∂̄`-sources, which have the common envelope `M e^{-u}`. Columns are taken in the member
window, where the coupled value and the inner proxies are read.
Source: 03-separation.tex:91–112,321–325,332–362,452–456. -/
theorem inner_cauchy_correction_within (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (q : Fin m) (hq : q < p)
    (c : ℝ) (hc : 0 ≤ c) :
    ∃ (s : ℝ) (H : RateThreshold m), 0 ≤ s ∧ s ≤ (Q.inner_proxies hp).offset + 1 ∧
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i (a : ℝ), (A.test i).workingAnchor - R.backstep + s ≤ a → H.Ready (A.test i).path a →
      ∃ T : ℂ → ℂ, Continuous T ∧ (∀ z, ‖T z‖ ≤ 1) ∧
        DifferentiableOn ℂ (fun z => fullCoupledValue G i z *
            Complex.exp (-(c : ℂ) * (Q.inner_proxies hp).scale i (innerNext p q hq) z) - T z)
          (innerGoodDomain (A.test i).geometry q ∩ {z | a < z.re}) := by
  set M := Q.inner_proxies hp with hMdef
  set r := innerNext p q hq with hrdef
  obtain ⟨S⟩ := Packages.separation_source_envelope_proof G Q
  obtain ⟨Hr, hHr, hreal⟩ := inner_proxy_real_parts G Q hp q hq
  -- every threshold read on the half-plane past the column, from the column on
  obtain ⟨Hr', hHr', hrayR⟩ := exists_ray_threshold Q hp Hr hHr 0
  obtain ⟨HS', hHS', hrayS⟩ := exists_ray_threshold Q hp S.far.threshold S.far.expressions 0
  obtain ⟨HG', hHG', hrayG⟩ := exists_ray_threshold Q hp G.bounds.threshold
    G.bounds.threshold_expressions 0
  obtain ⟨C₀, hC₀, hcorrection⟩ := exists_zeroExtendedPathDefect_correction_bound
  set Mv := (G.sourceCount : ℝ) * G.commonBound * S.amplitude with hMvdef
  have hMv : 0 ≤ Mv := by
    simp only [hMvdef]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) G.commonBound_positive.le)
      S.amplitude_positive.le
  set W := A.commonBound ^ 2 with hWdef
  have hW : 0 ≤ W := by positivity
  have hKprod : 0 ≤ C₀ * (1 + (W - -W)) * Mv :=
    mul_nonneg (mul_nonneg hC₀.le (by linarith)) hMv
  set Kc := C₀ * (1 + (W - -W)) * Mv + 1 with hKcdef
  have hKc : 0 < Kc := by simp only [hKcdef]; linarith
  have hoff := M.offset_nonnegative
  have hlogKc : 0 ≤ Real.log Kc := Real.log_nonneg (by simp only [hKcdef]; linarith)
  set s := M.offset + 1 with hsdef
  -- the column is past the far position `log Kc` of the Cauchy constant
  let Hpos : RateThreshold m := farAt p (⟨[]⟩ : RateThreshold m) (Real.log Kc) 0
  have hHpos : ∀ e ∈ Hpos.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 :=
    farAt_gate p (by simp) _ _
  -- the cut of the proxies: their far position and the clock positions of their far threshold
  let Hm : RateThreshold m := farAt p M.far.threshold M.position 0
  have hHm : ∀ e ∈ Hm.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 :=
    farAt_gate p M.far.expressions _ _
  refine ⟨s, ⟨Hr'.comparisons ++ HS'.comparisons ++ HG'.comparisons ++ Hpos.comparisons ++
      Hm.comparisons⟩,
    by positivity, le_rfl, gate_append (gate_append (gate_append (gate_append hHr' hHS') hHG') hHpos) hHm, ?_⟩
  intro i a ha hca
  set geom := (A.test i).geometry with hgeom
  have hcw : geom.commonStart = (A.test i).workingAnchor - R.backstep :=
    (A.test i).geometry_backstep
  have hca_start : geom.commonStart < a := by linarith
  have hstartA : (A.test i).path.start < a := geom.path_start.trans_lt hca_start
  have hr' : Hr'.Ready (A.test i).path a := ready_of_subset (fun e he => by simp [he]) hca
  have hS' : HS'.Ready (A.test i).path a := ready_of_subset (fun e he => by simp [he]) hca
  have hG' : HG'.Ready (A.test i).path a := ready_of_subset (fun e he => by simp [he]) hca
  have hposA : Real.log Kc ≤ a := by
    have h := (farAt_ready (ready_of_subset (H₁ := Hpos) (fun e he => by simp [he]) hca) hstartA).1
    linarith
  have hcutA : Hm.Ready (A.test i).path a := ready_of_subset (fun e he => by simp [he]) hca
  set U := innerGoodDomain geom q ∩ {z : ℂ | a < z.re} with hUdef
  have hUopen : IsOpen U :=
    (innerGoodDomain_isOpen geom q).inter (isOpen_lt continuous_const Complex.continuous_re)
  set V := innerProxyDomain geom q ∩
    {w : ℂ | (A.test i).workingAnchor - R.backstep + M.offset < w.re ∧ M.position < w.re ∧
      ∀ e ∈ M.far.threshold.comparisons, e.1 = RateExpression.sinceAnchor →
        (A.test i).path.anchor + e.2 < w.re} with hVdef
  have hVopen : IsOpen V :=
    (innerProxyDomain_isOpen geom q).inter (isOpen_proxyCut _ _ _ _)
  have hUfacts : ∀ z ∈ U, (∀ sign, signedHeight sign z ≤ (geom.room sign q).good z.re) ∧
      z ∈ V ∧ z ∈ fullCoupledDomain geom p ∧
        (A.test i).workingAnchor - R.backstep + s ≤ z.re := by
    intro z hz
    have hh : ∀ sign, signedHeight sign z ≤ (geom.room sign q).good z.re :=
      fun sign => (hz.1.2 sign).le
    obtain ⟨hprox, -⟩ := innerGood_mem_proxyDomain geom q hz.1.1 hh
    obtain ⟨sign, j, -, -, -, -, hcd⟩ := innerGood_band_piece geom q p hq hz.1.1 hh
    have hzre : a < z.re := hz.2
    have hcut := farAt_lt hcutA hstartA (show a - 0 < z.re by linarith)
    exact ⟨hh, ⟨hprox, by
      show (A.test i).workingAnchor - R.backstep + M.offset < z.re; linarith, hcut.1, hcut.2⟩,
      ⟨sign, hcd⟩, by linarith⟩
  have hwinU : ∀ z ∈ U, (A.test i).InWindow G.bounds.threshold z.re := fun z hz =>
    ⟨by linarith [(hUfacts z hz).2.2.2],
      hrayG i a hG' hstartA z.re (by linarith [(show a < z.re from hz.2)]) (by linarith [(show a < z.re from hz.2)])⟩
  have hdr : DifferentiableOn ℂ (M.scale i r) V := M.scale_holomorphic i q r hq (Or.inr rfl)
  set g : ℂ → ℂ := fun z => Complex.exp (-(c : ℂ) * M.scale i r z) with hgdef
  have hgd : DifferentiableOn ℂ g V :=
    (Complex.differentiable_exp.comp_differentiableOn ((differentiableOn_const _).mul hdr))
  set Fv : ℂ → ℂ := fun z => fullCoupledValue G i z * g z with hFdef
  have hGsmooth : ContDiffOn ℝ 1 (fullCoupledValue G i) U := fun z hz =>
    (contDiffOn_fullCoupledValue Q i z (hUfacts z hz).2.2.1 (hwinU z hz)).contDiffWithinAt
  have hgsmooth : ContDiffOn ℝ 1 g U :=
    ((hgd.contDiffOn hVopen).restrict_scalars ℝ).mono fun z hz => (hUfacts z hz).2.1
  have hFsmooth : ContDiffOn ℝ 1 Fv U := hGsmooth.mul hgsmooth
  have hstrip : ∀ z ∈ U, a < z.re ∧ z.im ∈ Icc (-W) W := by
    intro z hz
    refine ⟨hz.2, abs_le.mp ?_⟩
    have him := innerGood_im_bound geom q hz.1.1 (hUfacts z hz).1
    have hc := (A.test i).geometry.constant_positive
    have hcb := A.geometry_bound i
    calc |z.im| ≤ geom.constant ^ 2 := him
      _ ≤ W := by simp only [hWdef]; gcongr
  have hbound : ∀ z ∈ U, ‖pathDefect Fv z‖ ≤ Mv * Real.exp (-z.re) := by
    intro z hz
    obtain ⟨hh, hzV, ⟨sign, hcd⟩, hzs⟩ := hUfacts z hz
    have hGd : DifferentiableAt ℝ (fullCoupledValue G i) z :=
      (contDiffOn_fullCoupledValue Q i z ⟨sign, hcd⟩ (hwinU z hz)).differentiableAt (by norm_num)
    have hgdz : DifferentiableAt ℂ g z := (hgd z hzV).differentiableAt (hVopen.mem_nhds hzV)
    have hdef : pathDefect Fv z = g z * pathDefect (fullCoupledValue G i) z := by
      rw [show Fv = fun w => fullCoupledValue G i w * g w from rfl,
        pathDefect_mul hGd (hgdz.restrictScalars ℝ), pathDefect_eq_zero_of_differentiableAt hgdz]
      ring
    have hgn : ‖g z‖ ≤ 1 := by
      have h1 := (hreal i z (by linarith [(show a < z.re from hz.2)])
        (hrayR i a hr' hstartA z.re (by linarith [(show a < z.re from hz.2)]) (by linarith [(show a < z.re from hz.2)])) hh).2
      simp only [hgdef, Complex.norm_exp]
      apply Real.exp_le_one_iff.mpr
      simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      nlinarith
    have hS := norm_fullCoupledValue_defect_le Q S hcd (by linarith)
      (hrayS i a hS' hstartA z.re (by linarith [(show a < z.re from hz.2)]) (by linarith [(show a < z.re from hz.2)]))
    rw [hdef, norm_mul]
    exact (mul_le_mul hgn hS (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  obtain ⟨_, hhol, hcont, hnorm, _⟩ := hcorrection U Fv (-W) W a Mv hUopen hFsmooth
    (by linarith) hMv hstrip hbound
  refine ⟨fun z => (Complex.I / 2) * areaCauchyTransform (zeroExtendedPathDefect U Fv) z,
    hcont, ?_, hhol⟩
  intro z
  calc _ ≤ C₀ * (1 + (W - -W)) * Mv * Real.exp (-a) := hnorm z
    _ ≤ Kc * Real.exp (-a) := by
        gcongr; simp only [hKcdef]; linarith
    _ ≤ Kc * Real.exp (-Real.log Kc) := by
        gcongr
    _ = 1 := by rw [Real.exp_neg, Real.exp_log hKc]; field_simp

/-- `inner_cauchy_correction_within` without the bound of its width. -/
theorem inner_cauchy_correction (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (q : Fin m) (hq : q < p)
    (c : ℝ) (hc : 0 ≤ c) :
    ∃ (s : ℝ) (H : RateThreshold m), 0 ≤ s ∧ (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i (a : ℝ), (A.test i).workingAnchor - R.backstep + s ≤ a → H.Ready (A.test i).path a →
      ∃ T : ℂ → ℂ, Continuous T ∧ (∀ z, ‖T z‖ ≤ 1) ∧
        DifferentiableOn ℂ (fun z => fullCoupledValue G i z *
            Complex.exp (-(c : ℂ) * (Q.inner_proxies hp).scale i (innerNext p q hq) z) - T z)
          (innerGoodDomain (A.test i).geometry q ∩ {z | a < z.re}) := by
  obtain ⟨s, H, hs, -, hH, h⟩ := inner_cauchy_correction_within G Q hp q hq c hc
  exact ⟨s, H, hs, hH, h⟩

/-- Exceptional path constants are nonnegative. -/
theorem exceptional_nonneg {P : FreePath F} (j : Fin m) : 0 ≤ P.exceptional j := by
  unfold FreePath.exceptional
  split
  · norm_num
  · rename_i x hx
    exact Real.log_nonneg (by linarith [P.uncapped_positive _ x hx])

/-- A norm bound by an exponential gives the same bound for `log⁺`. -/
theorem logPlusNorm_le_of_norm_le_exp {x : ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : ‖x‖ ≤ Real.exp t) : logPlusNorm x ≤ t := by
  unfold logPlusNorm
  rw [Real.log_le_iff_le_exp (zero_lt_one.trans_le (le_max_left _ _))]
  exact max_le (by simpa using Real.one_le_exp ht) h

/-- `e^x + 1 ≤ e^{x+1}` for `x ≥ 0`. -/
theorem exp_add_one_le_exp_add_one {x : ℝ} (hx : 0 ≤ x) :
    Real.exp x + 1 ≤ Real.exp (x + 1) := by
  have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have h2 : 2 ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  rw [Real.exp_add]; nlinarith

set_option maxHeartbeats 1000000 in
/-- The maximum-principle step at level `q`.
Divide by `exp (C' Ẑ_{q+1})`, subtract the Cauchy transform of the small
sources, and compare on the good-contour domain past a safe left column one
fixed backstep earlier with the infinity barrier `δ Re (Ẑ_q e^{a₀ s})` and the
left barrier `C₀ e^{(1+κ) f_q(u_b)} Re (Ẑ_q^{-κ})`.
Source: 03-separation.tex:450–481. -/
theorem innerLevelGrowth_within_of_prior (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (q : Fin m) (hq : q < p) {c : ℝ} (hc : 0 < c)
    (rate : ReferenceRateBelow A c) {S₀ : ℝ} (hprior : InnerPriorGrowthWithin G (Q.inner_proxies hp) q S₀) :
    InnerLevelGrowthWithin G (Q.inner_proxies hp) q hq
      (S₀ + 3 * (Q.inner_proxies hp).offset + 5 + c * Real.log 3 + |R.safeIntervalLength|) := by
  set M := Q.inner_proxies hp with hMdef
  set r := innerNext p q hq with hrdef
  obtain ⟨K₀, s₀, Hp, hK₀, hs₀, hs₀le, hHp, hP1, hP2⟩ := hprior
  obtain ⟨K₁, s₁, Hl, hK₁, hs₁, hs₁le, hHl, hlat⟩ := inner_lateral_growth_within G Q hp q hq
  obtain ⟨sc, Hc, hsc, hscle, hHc, hcorr⟩ := inner_cauchy_correction_within G Q hp q hq K₁ hK₁.le
  obtain ⟨a₀, s₃, Ha, ha₀, hs₃, hs₃le, hHa, hang⟩ := inner_barrier_angle_of_proxies_within G Q hp q hq
  have hscle' : sc ≤ M.offset + 1 := hscle
  have hs₃le' : s₃ ≤ M.offset + 1 := hs₃le
  obtain ⟨Hr, hHr, hreal⟩ := inner_proxy_real_parts G Q hp q hq
  -- the fixed backstep at the lower rate constant `c` multiplies the reference logarithm by three
  set sB := c * Real.log 3 with hsBdef
  have hsB : 0 ≤ sB := mul_nonneg hc.le (Real.log_nonneg (by norm_num))
  have hback := reference_backstep_of_rate A hc rate q 3 (by norm_num)
  set L := R.safeIntervalLength with hLdef
  -- the window reaches the fixed width `W` before the point; every threshold read there holds on it
  set W := sB + |L| + 1 with hWdef
  obtain ⟨Hp', hHp', hrayP⟩ := exists_ray_threshold Q hp Hp hHp W
  obtain ⟨Hl', hHl', hrayL⟩ := exists_ray_threshold Q hp Hl hHl W
  obtain ⟨Hc', hHc', hrayC⟩ := exists_ray_threshold Q hp Hc hHc W
  obtain ⟨Ha', hHa', hrayA⟩ := exists_ray_threshold Q hp Ha hHa W
  obtain ⟨Hr', hHr', hrayR⟩ := exists_ray_threshold Q hp Hr hHr W
  obtain ⟨HG', hHG', hrayG⟩ := exists_ray_threshold Q hp G.bounds.threshold
    G.bounds.threshold_expressions W
  -- the cut of the proxies, one unit before the window
  let Hm : RateThreshold m := farAt p M.far.threshold M.position (W + 1)
  have hHm : ∀ e ∈ Hm.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 :=
    farAt_gate p M.far.expressions _ _
  have hoff := M.offset_nonnegative
  set S := s₀ + s₁ + sc + s₃ + M.offset + 1 with hSdef
  set A₀ := 4 * K₀ + 1 with hA₀def
  have hA₀ : 0 ≤ A₀ := by positivity
  refine ⟨2 * K₁ + 2 + 8 * A₀, S + sB + |L| + 1,
    ⟨Hp'.comparisons ++ Hl'.comparisons ++ Hc'.comparisons ++ Ha'.comparisons ++ Hr'.comparisons ++
      HG'.comparisons ++ Hm.comparisons⟩, by positivity, by positivity,
    by rw [hSdef]; linarith,
    gate_append (gate_append (gate_append (gate_append (gate_append (gate_append hHp' hHl') hHc') hHa')
      hHr') hHG') hHm,
    ?_⟩
  intro i z₀ hz₀ hre₀ hready₀
  have hstart₀ : (A.test i).path.start < z₀.re :=
    (A.test i).geometry.path_start.trans_lt hz₀.1
  have hPw := hrayP i z₀.re (ready_of_subset (fun e he => by simp [he]) hready₀) hstart₀
  have hLw := hrayL i z₀.re (ready_of_subset (fun e he => by simp [he]) hready₀) hstart₀
  have hCw := hrayC i z₀.re (ready_of_subset (fun e he => by simp [he]) hready₀) hstart₀
  have hAw := hrayA i z₀.re (ready_of_subset (fun e he => by simp [he]) hready₀) hstart₀
  have hRw := hrayR i z₀.re (ready_of_subset (fun e he => by simp [he]) hready₀) hstart₀
  have hGw := hrayG i z₀.re (ready_of_subset (fun e he => by simp [he]) hready₀) hstart₀
  have hcut₀ : Hm.Ready (A.test i).path z₀.re := ready_of_subset (fun e he => by simp [he]) hready₀
  set geom := (A.test i).geometry with hgeom
  set D := (A.test i).path.exceptional q with hDdef
  have hD : 0 ≤ D := exceptional_nonneg q
  have hcw : geom.commonStart = (A.test i).workingAnchor - R.backstep :=
    (A.test i).geometry_backstep
  have hSnn : 0 ≤ S := by positivity
  -- the safe left column, in the window
  set a := z₀.re - sB - |L| - 1 with hadef
  have haS : (A.test i).workingAnchor - R.backstep + S ≤ a := by
    simp only [hadef]; linarith
  have hstart_a : (A.test i).geometry.commonStart < a := by
    have := geom.path_start; linarith
  have haW : z₀.re - W ≤ a := by simp only [hadef, hWdef]; linarith
  obtain ⟨ub, hub, hsafe⟩ := G.bounds.safe_columns i a hstart_a (fun u hu =>
    hGw u (by linarith [hu.1]) (by linarith [hu.1]))
  have hubS : (A.test i).workingAnchor - R.backstep + S ≤ ub := haS.trans hub.1
  have hub_lt : ub + sB + 1 ≤ z₀.re := by
    have := hub.2; have := le_abs_self L; linarith
  have hstart_ub : geom.commonStart < ub := by linarith
  set U := innerGoodDomain geom q ∩ {w : ℂ | ub < w.re} with hUdef
  obtain ⟨hclU, hfrU⟩ := innerGoodDomain_slab_closure geom q hstart_ub
  set V := innerProxyDomain geom q ∩
    {w : ℂ | (A.test i).workingAnchor - R.backstep + M.offset < w.re ∧ M.position < w.re ∧
      ∀ e ∈ M.far.threshold.comparisons, e.1 = RateExpression.sinceAnchor →
        (A.test i).path.anchor + e.2 < w.re} with hVdef
  have hVopen : IsOpen V :=
    (innerProxyDomain_isOpen geom q).inter (isOpen_proxyCut _ _ _ _)
  -- facts on the closure
  have hcl : ∀ w ∈ closure U, ub ≤ w.re ∧
      (∀ sign, signedHeight sign w ≤ (geom.room sign q).good w.re) ∧
      (A.test i).workingAnchor - R.backstep + S ≤ w.re ∧ w ∈ V ∧
        w ∈ fullCoupledDomain geom p := by
    intro w hw
    obtain ⟨hwub, hwh⟩ := hclU w hw
    have hws : geom.commonStart < w.re := by linarith
    obtain ⟨hprox, -⟩ := innerGood_mem_proxyDomain geom q hws hwh
    obtain ⟨sign, j, -, -, -, -, hcd⟩ := innerGood_band_piece geom q p hq hws hwh
    have hcut := farAt_lt hcut₀ hstart₀ (show z₀.re - (W + 1) < w.re by linarith [hub.1, haW])
    exact ⟨hwub, hwh, by linarith, ⟨hprox, by
      show (A.test i).workingAnchor - R.backstep + M.offset < w.re; linarith, hcut.1, hcut.2⟩,
      ⟨sign, hcd⟩⟩
  have hUcl : U ⊆ closure U := subset_closure
  have hclV : closure U ⊆ V := fun w hw => (hcl w hw).2.2.2.1
  have hclF : closure U ⊆ fullCoupledDomain geom p := fun w hw => (hcl w hw).2.2.2.2
  have hdr : DifferentiableOn ℂ (M.scale i r) V :=
    M.scale_holomorphic i q r hq (Or.inr rfl)
  have hdq : DifferentiableOn ℂ (M.scale i q) V := M.scale_holomorphic i q q hq (Or.inl rfl)
  have hdL : DifferentiableOn ℂ (M.logarithm i q) V := M.logarithm_holomorphic i q hq
  have hGc : ContinuousOn (fullCoupledValue G i) (closure U) :=
    continuousOn_fullCoupledValue_closure Q i hclF fun w hw =>
      ⟨by linarith [(hcl w hw).2.2.1],
        hGw w.re (by linarith [(hcl w hw).1, hub.1]) (by linarith [(hcl w hw).1])⟩
  obtain ⟨T, hTc, hTb, hTd⟩ := hcorr i ub (by linarith) (hCw ub (by linarith [hub.1]) (by linarith))
  set h : ℂ → ℂ := fun w => fullCoupledValue G i w *
    Complex.exp (-(K₁ : ℂ) * M.scale i r w) - T w with hhdef
  have hh : DiffContOnCl ℂ h U := ⟨hTd, (hGc.mul ((Complex.continuous_exp.comp_continuousOn
    ((continuousOn_const.mul (hdr.continuousOn.mono hclV))))) ).sub hTc.continuousOn⟩
  have hZ : DiffContOnCl ℂ (M.scale i q) U :=
    ⟨hdq.mono (hUcl.trans hclV), hdq.continuousOn.mono hclV⟩
  have hL : DiffContOnCl ℂ (M.logarithm i q) U :=
    ⟨hdL.mono (hUcl.trans hclV), hdL.continuousOn.mono hclV⟩
  set f := (A.test i).path.referenceLog q with hfdef
  set fb := f ub with hfbdef
  have hfb1 : 1 ≤ Real.exp fb := Real.one_le_exp
    (le_of_lt (lt_trans zero_lt_one (geom.reference_positive true q q ub
      (by rw [geom.common_start]; exact hstart_ub))))
  -- pointwise data on the closure
  have hangw : ∀ w ∈ closure U, |(M.logarithm i q w).im| < Real.pi / 2 ∧
      |(M.logarithm i q w).re - f w.re| ≤ 1 ∧
      Real.exp (a₀ * w.re) / 2 * (M.scale i q w).re ≤
        (M.scale i q w * Complex.exp ((a₀ : ℂ) * w)).re := fun w hw =>
    hang i w (by linarith [(hcl w hw).2.2.1])
      (hAw w.re (by linarith [(hcl w hw).1, hub.1]) (by linarith [(hcl w hw).1])) (hcl w hw).2.1
  have hrealw : ∀ w ∈ closure U, 1 ≤ (M.scale i q w).re ∧ 1 ≤ (M.scale i r w).re :=
    fun w hw => hreal i w (by linarith [(hcl w hw).1])
      (hRw w.re (by linarith [(hcl w hw).1, hub.1]) (by linarith [(hcl w hw).1])) (hcl w hw).2.1
  have hliftw : ∀ w ∈ closure U, Complex.exp (M.logarithm i q w) = M.scale i q w :=
    fun w hw => M.lifted_identity i q w hq (hcl w hw).2.2.2.1.1 (hcl w hw).2.2.2.1.2
  -- the divisor is at most one
  have hdiv : ∀ w ∈ closure U, ‖Complex.exp (-(K₁ : ℂ) * M.scale i r w)‖ ≤ 1 := by
    intro w hw
    rw [Complex.norm_exp]
    apply Real.exp_le_one_iff.mpr
    have h1 := (hrealw w hw).2
    simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    nlinarith
  have hhle : ∀ w ∈ closure U, ‖h w‖ ≤ ‖fullCoupledValue G i w‖ *
      ‖Complex.exp (-(K₁ : ℂ) * M.scale i r w)‖ + 1 := by
    intro w hw
    calc ‖h w‖ ≤ ‖fullCoupledValue G i w * Complex.exp (-(K₁ : ℂ) * M.scale i r w)‖ + ‖T w‖ :=
          norm_sub_le _ _
      _ ≤ _ := by rw [norm_mul]; linarith [hTb w]
  set E₀ := (A.test i).path.enteringExceptional q with hE₀def
  -- the prior growth on the closure
  have hP1cl : ∀ w ∈ closure U, logPlusNorm (fullCoupledValue G i w) ≤
      K₀ * (M.scale i q w).re + K₀ * (1 + E₀) := by
    intro w hw
    refine ContinuousWithinAt.closure_le (f := fun w => logPlusNorm (fullCoupledValue G i w))
      (g := fun w => K₀ * (M.scale i q w).re + K₀ * (1 + E₀)) hw ?_ ?_ ?_
    · exact (continuous_logPlusNorm.comp_continuousOn hGc w hw).mono hUcl
    · exact (((continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
        (hdq.continuousOn.mono hclV))).add continuousOn_const) w hw).mono hUcl
    · intro y hy
      exact hP1 i y hy.1 (by linarith [(hcl y (hUcl hy)).2.2.1])
        (hPw y.re (by linarith [(hcl y (hUcl hy)).1, hub.1]) (by linarith [(hcl y (hUcl hy)).1]))
  have hgrowth : ∀ w ∈ closure U, ‖h w‖ ≤
      Real.exp (K₀ * (M.scale i q w).re + (K₀ * (1 + E₀) + 1)) := by
    intro w hw
    have hG := norm_le_exp_of_logPlusNorm_le (hP1cl w hw)
    have hE : 0 ≤ E₀ := enteringExceptional_nonneg _ q
    have hnn : 0 ≤ K₀ * (M.scale i q w).re + K₀ * (1 + E₀) := by
      have := (hrealw w hw).1; positivity
    calc ‖h w‖ ≤ ‖fullCoupledValue G i w‖ * 1 + 1 :=
          (hhle w hw).trans (by gcongr; exact hdiv w hw)
      _ ≤ Real.exp (K₀ * (M.scale i q w).re + K₀ * (1 + E₀)) + 1 := by linarith
      _ ≤ _ := by rw [← add_assoc]; exact exp_add_one_le_exp_add_one hnn
  set Λ := K₁ * (1 + D) + 1 with hΛdef
  have hfront : ∀ w ∈ frontier U, ‖h w‖ ≤ Real.exp Λ ∨
      (w.re = ub ∧ ‖h w‖ ≤ Real.exp (A₀ * Real.exp fb)) := by
    intro w hw
    have hwcl : w ∈ closure U := frontier_subset_closure hw
    by_cases hlatw : ∃ sign, signedHeight sign w = (geom.room sign q).good w.re
    · left
      obtain ⟨sign, hsign⟩ := hlatw
      have hb := hlat i sign w (by linarith [(hcl w hwcl).2.2.1])
        (hLw w.re (by linarith [(hcl w hwcl).1, hub.1]) (by linarith [(hcl w hwcl).1])) hsign
      have hG := norm_le_exp_of_logPlusNorm_le hb
      have hdivw : ‖Complex.exp (-(K₁ : ℂ) * M.scale i r w)‖ =
          Real.exp (-(K₁ * (M.scale i r w).re)) := by
        rw [Complex.norm_exp]; congr 1
        simp [Complex.mul_re]
      have hnn : 0 ≤ K₁ * (1 + D) := by positivity
      calc ‖h w‖ ≤ ‖fullCoupledValue G i w‖ * ‖Complex.exp (-(K₁ : ℂ) * M.scale i r w)‖ + 1 :=
            hhle w hwcl
        _ ≤ Real.exp (K₁ * (M.scale i r w).re + K₁ * (1 + D)) *
              Real.exp (-(K₁ * (M.scale i r w).re)) + 1 := by
            rw [hdivw]; gcongr
        _ = Real.exp (K₁ * (1 + D)) + 1 := by
            rw [← Real.exp_add]; congr 2; ring
        _ ≤ Real.exp Λ := exp_add_one_le_exp_add_one hnn
    · right
      simp only [not_exists] at hlatw
      have hwre : w.re = ub := by
        rcases hfrU w hw with h1 | ⟨sign, h2⟩
        · exact h1
        · exact absurd h2 (hlatw sign)
      refine ⟨hwre, ?_⟩
      have hwU : w ∈ innerGoodDomain geom q := ⟨by linarith [(hcl w hwcl).1],
        fun sign => lt_of_le_of_ne ((hcl w hwcl).2.1 sign) (hlatw sign)⟩
      have hb := hP2 i ub (by linarith) (hPw ub (by linarith [hub.1]) (by linarith)) hsafe w hwU hwre
      obtain ⟨-, hXw, -⟩ := hangw w hwcl
      have hZle : (M.scale i q w).re ≤ Real.exp (fb + 1) := by
        calc (M.scale i q w).re ≤ ‖M.scale i q w‖ := Complex.re_le_norm _
          _ = Real.exp (M.logarithm i q w).re := by
              rw [← hliftw w hwcl, Complex.norm_exp]
          _ ≤ Real.exp (fb + 1) := by
              apply Real.exp_le_exp.mpr
              have := (abs_le.mp hXw).2; rw [hwre] at this; linarith
      have he : Real.exp (fb + 1) ≤ 3 * Real.exp fb := by
        rw [Real.exp_add]
        have := Real.exp_one_lt_three; have := Real.exp_pos fb; nlinarith
      have hG := norm_le_exp_of_logPlusNorm_le hb
      have hnn : 0 ≤ K₀ * (M.scale i q w).re + K₀ := by
        have := (hrealw w hwcl).1; positivity
      calc ‖h w‖ ≤ ‖fullCoupledValue G i w‖ * 1 + 1 :=
            (hhle w hwcl).trans (by gcongr; exact hdiv w hwcl)
        _ ≤ Real.exp (K₀ * (M.scale i q w).re + K₀) + 1 := by linarith
        _ ≤ Real.exp (K₀ * (M.scale i q w).re + K₀ + 1) := exp_add_one_le_exp_add_one hnn
        _ ≤ Real.exp (A₀ * Real.exp fb) := by
            apply Real.exp_le_exp.mpr
            simp only [hA₀def]
            nlinarith
  have hz₀U : z₀ ∈ U := ⟨hz₀, by show ub < z₀.re; linarith⟩
  have hmono : MonotoneOn f (Ici ub) :=
    (referenceLog_strictMonoOn geom q).monotoneOn.mono (fun x hx => lt_of_lt_of_le hstart_ub hx)
  have hmax := norm_le_of_two_barriers (f := f) (fb := fb) (B := geom.constant ^ 2)
    (c := K₀ * (1 + E₀) + 1) hh hZ hL (by positivity) hA₀ hK₀.le ha₀
    (fun w hw => (hcl w hw).1) hliftw (fun w hw => (hangw w hw).1)
    (fun w hw => (hangw w hw).2.1) hmono rfl (fun w hw => (hangw w hw).2.2)
    (fun w hw => (hrealw w hw).1)
    (fun w hw => innerGood_im_bound geom q (by linarith [(hcl w hw).1]) (hcl w hw).2.1)
    hgrowth hfront hz₀U
  -- the left barrier is bounded at the target after the backstep
  have hz₀cl : z₀ ∈ closure U := hUcl hz₀U
  have hX₀ := (abs_le.mp (hangw z₀ hz₀cl).2.1).1
  have hfz : 3 * fb ≤ f z₀.re := hback i ub z₀.re hstart_ub (by linarith)
  have hleft : 4 * A₀ * Real.exp (3 / 2 * fb) * Real.exp (-(M.logarithm i q z₀).re / 2) ≤
      8 * A₀ := by
    have h1 : Real.exp (3 / 2 * fb) * Real.exp (-(M.logarithm i q z₀).re / 2) ≤ 2 := by
      rw [← Real.exp_add]
      calc Real.exp (3 / 2 * fb + -(M.logarithm i q z₀).re / 2) ≤ Real.exp (1 / 2) :=
            Real.exp_le_exp.mpr (by linarith)
        _ ≤ 2 := by
            have := Real.exp_one_lt_three
            have h2 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
              rw [← Real.exp_add]; norm_num
            nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    calc 4 * A₀ * Real.exp (3 / 2 * fb) * Real.exp (-(M.logarithm i q z₀).re / 2) =
          4 * A₀ * (Real.exp (3 / 2 * fb) * Real.exp (-(M.logarithm i q z₀).re / 2)) := by ring
      _ ≤ 4 * A₀ * 2 := by gcongr
      _ = 8 * A₀ := by ring
  have hhz : ‖h z₀‖ ≤ Real.exp (Λ + 8 * A₀) :=
    hmax.trans (Real.exp_le_exp.mpr (by linarith))
  -- restore the divisor and the correction
  have hR1 := (hrealw z₀ hz₀cl).2
  have hGeq : fullCoupledValue G i z₀ =
      (h z₀ + T z₀) * Complex.exp ((K₁ : ℂ) * M.scale i r z₀) := by
    simp only [hhdef, sub_add_cancel, mul_assoc, ← Complex.exp_add]
    rw [show -(K₁ : ℂ) * M.scale i r z₀ + (K₁ : ℂ) * M.scale i r z₀ = 0 by ring,
      Complex.exp_zero, mul_one]
  have hnormG : ‖fullCoupledValue G i z₀‖ ≤
      Real.exp (Λ + 8 * A₀ + 1 + K₁ * (M.scale i r z₀).re) := by
    have hnn : 0 ≤ Λ + 8 * A₀ := by positivity
    rw [hGeq, norm_mul, Complex.norm_exp]
    have hre' : ((K₁ : ℂ) * M.scale i r z₀).re = K₁ * (M.scale i r z₀).re := by
      simp [Complex.mul_re]
    rw [hre', Real.exp_add (Λ + 8 * A₀ + 1)]
    gcongr
    calc ‖h z₀ + T z₀‖ ≤ ‖h z₀‖ + ‖T z₀‖ := norm_add_le _ _
      _ ≤ Real.exp (Λ + 8 * A₀) + 1 := by linarith [hTb z₀]
      _ ≤ _ := exp_add_one_le_exp_add_one hnn
  have hlog := logPlusNorm_le_of_norm_le_exp (by positivity) hnormG
  calc logPlusNorm (fullCoupledValue G i z₀) ≤ Λ + 8 * A₀ + 1 + K₁ * (M.scale i r z₀).re := hlog
    _ ≤ (2 * K₁ + 2 + 8 * A₀) * (M.scale i r z₀).re + (2 * K₁ + 2 + 8 * A₀) * D := by
        simp only [hΛdef]
        nlinarith

/-- The maximum-principle step at level `q` with the fixed backstep of the geometry constants
(`innerLevelGrowth_within_of_prior` at the common bound). Source: 03-separation.tex:450–481. -/
theorem innerLevelGrowth_of_prior (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (q : Fin m) (hq : q < p)
    (hprior : InnerPriorGrowth G (Q.inner_proxies hp) q) :
    InnerLevelGrowth G (Q.inner_proxies hp) q hq := by
  obtain ⟨S₀, h⟩ := hprior.within
  exact (innerLevelGrowth_within_of_prior G Q hp q hq A.commonBound_positive
    (referenceRateBelow_commonBound A) h).growth

end Hilbert16.Separation
