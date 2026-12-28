import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ComparisonThresholds
import Hilbert16.PackageProofs.HolomorphicProxies.Top.LaterScaleSpeeds
import Hilbert16.PackageProofs.HolomorphicProxies.Top.SignedPhase
import Hilbert16.PackageProofs.SourceRatios.ProxyLogarithms
import Hilbert16.PackageProofs.SourceRatios.ProxyPhaseStrip
import Hilbert16.PackageProofs.SourceRatios.SideStripCoverage
import Hilbert16.PackageProofs.WeightedMaximum.ProxyPhaseStrip
/-!
# Estimates at the actual proxy sides

Inward vertical limits preserve the lifted exponential identity, the
fixed-coordinate angular bounds, and each retained scale's own norm bound.
Source: 03-separation.tex:321–433,959–1012.
-/

noncomputable section
namespace Hilbert16.PackageProofs.WideRectangleUpgrade
open Set Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.HolomorphicProxies
open Hilbert16.PackageProofs.SourceRatios
open scoped Topology BigOperators

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Each actual side is a limit of admitted inward vertical points. -/
theorem side_mem_closure_coupledDomain (geometry : AngularGeometry P)
    (sign : Bool) (p : Fin m) {u : ℝ} (hu : geometry.commonStart < u) :
    atHeight sign u ((geometry.room sign p).side u) ∈
      closure (coupledDomain geometry sign p) := by
  have hroom : (geometry.room sign p).start < u := by rwa [geometry.common_start]
  have horder := (geometry.room sign p).ordered u hroom
  have hcollar := (geometry.room sign p).collar_positive u hroom
  have hwidth := (geometry.room sign p).side_positive u hroom
  have hgood := ((geometry.room sign p).collar_small u hroom).1
  have hside : 0 < (geometry.room sign p).side u := by linarith
  have hline : Continuous (atHeight sign u) := by
    unfold atHeight
    fun_prop
  have hlim : Tendsto (atHeight sign u) (𝓝[<] (geometry.room sign p).side u)
      (𝓝 (atHeight sign u ((geometry.room sign p).side u))) :=
    hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsLT hside] with v hv
  apply mem_coupledDomain_of_nonneg_height_lt_side geometry
    (by simpa only [atHeight_re] using hu)
    (by simpa only [signedHeight_atHeight] using hv.1.le)
  simpa only [atHeight_re, signedHeight_atHeight] using hv.2

variable {Tag : Type} {n : ℕ} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
  {G : CoupledFamily A E p ell}

/-- A continuous numerical inequality along an inward slice extends to
the actual side at the same real coordinate. Error moduli need no continuity. -/
theorem le_on_proxy_side_of_vertical (B : CoupledProxyFamily G)
    (i : ι) (sign : Bool) {u c : ℝ}
    (hu : (B.narrowing i).geometry.commonStart < u) (f : ℂ → ℝ)
    (hf : ContinuousAt f
      (atHeight sign u (((B.narrowing i).geometry.room sign p).side u)))
    (hbound : ∀ v ∈ Ioo 0 (((B.narrowing i).geometry.room sign p).side u),
      c ≤ f (atHeight sign u v)) :
    c ≤ f (atHeight sign u (((B.narrowing i).geometry.room sign p).side u)) := by
  have hroom : (((B.narrowing i).geometry.room sign p)).start < u := by
    rwa [(B.narrowing i).geometry.common_start]
  have horder := (((B.narrowing i).geometry.room sign p)).ordered u hroom
  have hcollar := (((B.narrowing i).geometry.room sign p)).collar_positive u hroom
  have hwidth := (((B.narrowing i).geometry.room sign p)).side_positive u hroom
  have hgood := ((((B.narrowing i).geometry.room sign p)).collar_small u hroom).1
  have hside : 0 < (((B.narrowing i).geometry.room sign p)).side u := by linarith
  have hline : Continuous (atHeight sign u) := by unfold atHeight; fun_prop
  have hlim : Tendsto (fun v => f (atHeight sign u v))
      (𝓝[<] (((B.narrowing i).geometry.room sign p).side u))
      (𝓝 (f (atHeight sign u (((B.narrowing i).geometry.room sign p).side u)))) :=
    (hf.comp hline.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsLT hside] with v hv
  exact hbound v hv

/-- The actual selected interpolation keeps each retained scale's own
exponential norm bound, including collar endpoints. -/
theorem norm_proxy_scale_le_own_reference (B : CoupledProxyFamily G)
    {i : ι} {r : Fin m} {z : ℂ} (hpr : p ≤ r) (hz : z ∈ B.domain i) :
    ‖B.scale i r z‖ ≤ Real.exp ((A.test i).path.referenceLog r z.re +
      (A.test i).geometry.error.value z.re) + B.error.value z.re := by
  obtain ⟨sign, hsign⟩ := hz
  have hold := (B.narrowing i).coupled_subset sign hsign
  let M := Real.exp ((A.test i).path.referenceLog r z.re + (A.test i).geometry.error.value z.re)
  have hband (j : Fin m) (hjr : j ≤ r)
      (hmem : z ∈ ((A.test i).geometry.room sign j).domain) :
      ‖((A.test i).geometry.determination sign j).scale r z‖ ≤ M := by
    rw [BandDetermination.scale, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have h := (abs_le.mp ((A.test i).geometry.angular_real sign j r z hjr hmem)).2
    linarith
  have hraw : ‖B.rawRate i r z‖ ≤ M := by
    rw [B.rate_on i sign r hpr hsign]
    rcases (G.packet i sign).cover z hold with ⟨j, hjp, hpiece⟩ | ⟨j, hj, hcollar⟩
    · rw [((G.packet i sign).closed_rate_local j hjp r z hpr hpiece hold).eq_of_nhds]
      exact hband j (hjp.trans hpr) hpiece.1
    · have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
      have hnext := (collar_inward_next (A.test i).geometry hjnext hcollar).1
      have hnextp : (⟨j.val + 1, hjnext⟩ : Fin m) ≤ p := Nat.succ_le_of_lt hj
      have ha := hband j (hj.le.trans hpr) hcollar.1
      have hb := hband ⟨j.val + 1, hjnext⟩ (hnextp.trans hpr) hnext
      obtain ⟨θ, hθ, heq⟩ := ((G.packet i sign).joinRule j hj).real_range z hcollar
      rw [(G.packet i sign).rate_interpolation j hj r z hpr hcollar hold, ← heq]
      have hleft : ‖1 - (θ : ℂ)‖ = 1 - θ := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_of_nonneg (sub_nonneg.mpr hθ.2)]
      calc
        _ ≤ ‖(1 - (θ : ℂ)) * _‖ + ‖(θ : ℂ) * _‖ := norm_add_le _ _
        _ = (1 - θ) * ‖_‖ + θ * ‖_‖ := by
          rw [norm_mul, norm_mul, hleft, Complex.norm_of_nonneg hθ.1]
        _ ≤ (1 - θ) * M + θ * M := add_le_add
          (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hθ.2))
          (mul_le_mul_of_nonneg_left hb hθ.1)
        _ = M := by ring
  calc
    _ ≤ ‖B.scale i r z - B.rawRate i r z‖ + ‖B.rawRate i r z‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ B.error.value z.re + M := add_le_add
      (B.scale_approximation i r z hpr ⟨sign, hsign⟩) hraw
    _ = _ := add_comm _ _

/-- The actual side retains the lifted exponential identity and the
fixed-coordinate real, phase and individual scale estimates. -/
theorem proxy_side_estimates (B : CoupledProxyFamily G)
    (i : ι) (sign : Bool) {u : ℝ}
    (hu : (B.narrowing i).geometry.commonStart < u)
    (hgeometry : (A.test i).geometry.error.value u ≤ 1) :
    let z := atHeight sign u (((B.narrowing i).geometry.room sign p).side u)
    (∀ r, p ≤ r → Complex.exp (B.logarithm i r z) = B.scale i r z) ∧
    (A.test i).path.referenceLog p u - (A.test i).geometry.error.value u - B.error.value u ≤
      (B.logarithm i p z).re ∧
    |(B.logarithm i p z).im - z.im * (A.test i).path.rate p u| ≤
      (A.test i).geometry.error.value u * |z.im| * (A.test i).path.rate p u + B.error.value u ∧
    (∀ r, p ≤ r → ‖B.scale i r z‖ ≤ Real.exp ((A.test i).path.referenceLog r u +
      (A.test i).geometry.error.value u) + B.error.value u) ∧ B.x i z = 0 := by
  let z := atHeight sign u (((B.narrowing i).geometry.room sign p).side u)
  have hzL := side_mem_closure_coupledDomain (B.narrowing i).geometry sign p hu
  have hsubset : coupledDomain (B.narrowing i).geometry sign p ⊆ B.domain i :=
    fun w hw => ⟨sign, hw⟩
  have hz : z ∈ closure (B.domain i) := closure_mono hsubset hzL
  have hmem (v : ℝ) (hv : v ∈ Ioo 0 (((B.narrowing i).geometry.room sign p).side u)) :
      atHeight sign u v ∈ B.domain i := by
    refine ⟨sign, mem_coupledDomain_of_nonneg_height_lt_side (B.narrowing i).geometry
      (by simpa only [atHeight_re] using hu) ?_ ?_⟩
    · simpa only [signedHeight_atHeight] using hv.1.le
    · simpa only [atHeight_re, signedHeight_atHeight] using hv.2
  have hlog (r : Fin m) (hr : p ≤ r) : ContinuousAt (B.logarithm i r) z :=
    (B.logarithm_holomorphic i r (Or.inl hr) z hz).continuousAt
  have hscale (r : Fin m) (hr : p ≤ r) : ContinuousAt (B.scale i r) z :=
    (B.scale_holomorphic i r hr z hz).continuousAt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have heq : EqOn (fun w => Complex.exp (B.logarithm i r w)) (B.scale i r) (B.domain i) :=
      fun w hw => B.lifted_identity i r w hr hw
    exact heq.of_subset_closure
      ((B.logarithm_holomorphic i r (Or.inl hr)).continuousOn.cexp)
      ((B.scale_holomorphic i r hr).continuousOn) subset_closure subset_rfl hz
  · apply le_on_proxy_side_of_vertical B i sign hu (fun w => (B.logarithm i p w).re)
      (Complex.continuous_re.continuousAt.comp (hlog p le_rfl))
    intro v hv
    simpa only [atHeight_re] using proxy_logarithm_re_lower B le_rfl (hmem v hv)
  · let f : ℂ → ℝ := fun w =>
      (A.test i).geometry.error.value u * |w.im| * (A.test i).path.rate p u + B.error.value u -
        |(B.logarithm i p w).im - w.im * (A.test i).path.rate p u|
    have hf : ContinuousAt f z :=
      (((continuousAt_const.mul Complex.continuous_im.continuousAt.abs).mul
        continuousAt_const).add continuousAt_const).sub
        (((Complex.continuous_im.continuousAt.comp (hlog p le_rfl)).sub
          (Complex.continuous_im.continuousAt.mul continuousAt_const)).abs)
    have h := le_on_proxy_side_of_vertical B i sign hu f hf (c := 0) (by
      intro v hv
      have h := Hilbert16.PackageProofs.WeightedMaximum.proxy_logarithm_angular_imaginary B le_rfl (hmem v hv)
        (by simpa only [atHeight_re] using hgeometry)
      dsimp only [f]
      exact sub_nonneg.mpr (by simpa only [atHeight_re] using h))
    exact sub_nonneg.mp h
  · intro r hr
    have h := le_on_proxy_side_of_vertical B i sign hu (fun w => -‖B.scale i r w‖)
      (hscale r hr).norm.neg
      (c := -(Real.exp ((A.test i).path.referenceLog r u +
        (A.test i).geometry.error.value u) + B.error.value u)) (by
        intro v hv
        simpa only [atHeight_re, neg_le_neg_iff] using
          norm_proxy_scale_le_own_reference B hr (hmem v hv))
    exact neg_le_neg_iff.mp h
  · have hroom : (((B.narrowing i).geometry.room sign p)).start < u := by
      rwa [(B.narrowing i).geometry.common_start]
    have h := (B.narrowing i).geometry.side_equation sign p u hroom
    rw [B.side_defining i sign z hzL] at h
    exact h


end Hilbert16.PackageProofs.WideRectangleUpgrade
