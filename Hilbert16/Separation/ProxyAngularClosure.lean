import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.ProxyPhaseStrip
/-!
The enlarged angular ranges hold on the whole complex closure of every
sufficiently far fixed cut. Continuity transfers numerical tail bounds
without extending arbitrary vanishing moduli to boundary points.
Source: §3, lines 855–883.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Fixed numerical forward bounds on the two errors give the actual
proxy coordinate's half-strip bounds on the entire cut closure. -/
theorem proxy_logarithm_half_ranges_on_cut_closure (B : CoupledProxyFamily G)
    (i : ι) (r : Fin m) (hpr : p ≤ r) (left δ : ℝ)
    (hgeometry : ∀ u : ℝ, left ≤ u → (A.test i).geometry.error.value u ≤ 1)
    (hproxy : ∀ u : ℝ, left ≤ u → B.error.value u ≤ δ) :
    ∀ z ∈ closure (B.domain i ∩ {w : ℂ | left < w.re}),
      |(B.logarithm i r z).im| ≤ Real.pi / 2 + δ ∧
      (0 ≤ z.im → -δ ≤ (B.logarithm i r z).im ∧
        (B.logarithm i r z).im ≤ Real.pi / 2 + δ) ∧
      (z.im ≤ 0 → -(Real.pi / 2 + δ) ≤ (B.logarithm i r z).im ∧
        (B.logarithm i r z).im ≤ δ) := by
  let U := B.domain i ∩ {w : ℂ | left < w.re}
  have hlog : ContinuousOn (fun z => (B.logarithm i r z).im) (closure U) :=
    Complex.continuous_im.comp_continuousOn
      ((B.logarithm_holomorphic i r (Or.inl hpr)).continuousOn.mono
        (closure_mono inter_subset_left))
  have hrate : Continuous ((A.test i).path.rate r) :=
    ((A.test i).path.referenceLog_smooth r).continuous_deriv (by simp)
  have hlinear : Continuous (fun z : ℂ => z.im * (A.test i).path.rate r z.re) :=
    Complex.continuous_im.mul (hrate.comp Complex.continuous_re)
  have herrorMajorant : Continuous (fun z : ℂ => |z.im| * (A.test i).path.rate r z.re + δ) :=
    (Complex.continuous_im.abs.mul (hrate.comp Complex.continuous_re)).add continuous_const
  have hstrip (z : ℂ) (hz : z ∈ U) : |(B.logarithm i r z).im| ≤ Real.pi / 2 + δ :=
    (abs_proxy_logarithm_im_le B hpr hz.1 (hgeometry z.re hz.2.le)).trans
      (add_le_add le_rfl (hproxy z.re hz.2.le))
  have hcoarse (z : ℂ) (hz : z ∈ U) :
      |(B.logarithm i r z).im - z.im * (A.test i).path.rate r z.re| ≤
        |z.im| * (A.test i).path.rate r z.re + δ := by
    have hgeom := hgeometry z.re hz.2.le
    have hbound := proxy_logarithm_angular_imaginary B hpr hz.1 hgeom
    obtain ⟨sign, hsign⟩ := hz.1
    obtain ⟨j, _, hband, _⟩ := (B.narrowing i).coupled_subset sign hsign
    have hstart : ((A.test i).geometry.room sign r).start < z.re := by
      rw [(A.test i).geometry.common_start]
      simpa only [(A.test i).geometry.common_start] using hband.1
    have hpositive := (A.test i).geometry.rates_positive sign r z.re hstart
    have hpaid := mul_le_mul_of_nonneg_right hgeom (mul_nonneg (abs_nonneg z.im) hpositive.le)
    nlinarith [hproxy z.re hz.2.le]
  intro z hz
  have hstripCl : |(B.logarithm i r z).im| ≤ Real.pi / 2 + δ :=
    le_on_closure hstrip hlog.abs continuousOn_const hz
  have hcoarseCl : |(B.logarithm i r z).im - z.im * (A.test i).path.rate r z.re| ≤
      |z.im| * (A.test i).path.rate r z.re + δ :=
    le_on_closure hcoarse (hlog.sub hlinear.continuousOn).abs herrorMajorant.continuousOn hz
  have hstripPair := abs_le.mp hstripCl
  have hcoarsePair := abs_le.mp hcoarseCl
  refine ⟨hstripCl, ?_, ?_⟩
  · intro him
    rw [abs_of_nonneg him] at hcoarsePair
    exact ⟨by linarith [hcoarsePair.1], hstripPair.2⟩
  · intro him
    rw [abs_of_nonpos him] at hcoarsePair
    exact ⟨hstripPair.1, by nlinarith [hcoarsePair.2]⟩

/-- Every prescribed positive angular enlargement works simultaneously
for all retained coordinates on sufficiently far fixed-cut closures.
The cut start depends on the member, while the enlargement does not. -/
theorem exists_proxy_logarithm_angular_closure_tail (B : CoupledProxyFamily G)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ i, ∃ start : ℝ, ∀ left : ℝ, start ≤ left → ∀ r : Fin m, p ≤ r →
      ∀ z ∈ closure (B.domain i ∩ {w : ℂ | left < w.re}),
        |(B.logarithm i r z).im| ≤ Real.pi / 2 + δ ∧
        (0 ≤ z.im → -δ ≤ (B.logarithm i r z).im ∧
          (B.logarithm i r z).im ≤ Real.pi / 2 + δ) ∧
        (z.im ≤ 0 → -(Real.pi / 2 + δ) ≤ (B.logarithm i r z).im ∧
          (B.logarithm i r z).im ≤ δ) := by
  intro i
  obtain ⟨geometryStart, hgeometry⟩ := eventually_atTop.mp
    ((A.test i).geometry.error.tends_zero.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨proxyStart, hproxy⟩ := eventually_atTop.mp
    (B.error.tends_zero.eventually (gt_mem_nhds hδ))
  refine ⟨max geometryStart proxyStart, ?_⟩
  intro left hleft r hpr
  apply proxy_logarithm_half_ranges_on_cut_closure B i r hpr left δ
  · intro u hu
    exact (hgeometry u ((le_max_left _ _).trans (hleft.trans hu))).le
  · intro u hu
    exact (hproxy u ((le_max_right _ _).trans (hleft.trans hu))).le

end Hilbert16.Separation

#print axioms Hilbert16.Separation.proxy_logarithm_half_ranges_on_cut_closure
#print axioms Hilbert16.Separation.exists_proxy_logarithm_angular_closure_tail
