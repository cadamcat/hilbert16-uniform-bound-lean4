import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.LaterScaleSpeeds
import Hilbert16.Separation.BranchAvoidance
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CoupledSlices
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InwardBias
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.ProxyPhaseStrip
/-!
Uniform width of the actual proxy domain. Estimates on fixed vertical
slices extend to its outer sides, whose defining barrier vanishes.
Source: §3, lines 959–1012.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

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
      have h := proxy_logarithm_angular_imaginary B le_rfl (hmem v hv)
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

/-- A central phase and a small later-scale tail make the power barrier
strictly positive, with a fixed margin independent of its power. -/
theorem re_barrier_pos_of_central_phase {d : ℕ} (q : Fin d)
    (scale : Fin d → ℂ) (L : ℂ) {W K : ℝ}
    (hidentity : Complex.exp L = scale q) (hL : 16 ≤ L.re)
    (hphase : |L.im| ≤ 1) (hW : 0 ≤ W) (hK : 1 ≤ K)
    (htail : W * (∑ r ∈ Finset.univ.filter (q < ·), ‖scale r‖) ≤ ‖scale q‖ / 4) :
    0 < (scale q - (W : ℂ) * ∑ r ∈ Finset.univ.filter (q < ·), scale r -
      scale q / Complex.exp ((K : ℂ) * Complex.log L)).re := by
  have hnorm : 0 < ‖scale q‖ := by rw [← hidentity, Complex.norm_exp]; positivity
  have hcos : (1 : ℝ) / 2 ≤ Real.cos L.im := by
    have h := abs_le.mp hphase
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := L.im)]
  have hreal : ‖scale q‖ / 2 ≤ (scale q).re := by
    rw [← hidentity, Complex.norm_exp, Complex.exp_re]
    nlinarith [Real.exp_pos L.re]
  have htailNorm : ‖(W : ℂ) * ∑ r ∈ Finset.univ.filter (q < ·), scale r‖ ≤ ‖scale q‖ / 4 := by
    rw [norm_mul, Complex.norm_of_nonneg hW]
    exact (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hW).trans htail
  have hquotient : ‖scale q / Complex.exp ((K : ℂ) * Complex.log L)‖ ≤ ‖scale q‖ / 16 := by
    have heq : scale q / Complex.exp ((K : ℂ) * Complex.log L) = scale q * inverseLogPower K L := by
      rw [inverseLogPower, neg_mul, Complex.exp_neg]
      ring
    rw [heq, norm_mul]
    simpa only [div_eq_mul_inv, one_mul] using
      mul_le_mul_of_nonneg_left (norm_inverseLogPower_le hK hL) (norm_nonneg (scale q))
  have htailReal := (Complex.re_le_norm _).trans htailNorm
  have hquotientReal := (Complex.re_le_norm _).trans hquotient
  simp only [Complex.sub_re]
  linarith

/-- Original small errors and large retained gaps give a uniform
reciprocal-current-rate lower bound for both actual outer sides. -/
theorem proxy_side_width_of_numerical_bounds (B : CoupledProxyFamily G)
    (i : ι) (sign : Bool) {u : ℝ}
    (hu : (B.narrowing i).geometry.commonStart < u)
    (hgeometry : (A.test i).geometry.error.value u ≤ 1)
    (hproxy : B.error.value u ≤ 1 / 4)
    (hreference : 18 ≤ (A.test i).path.referenceLog p u)
    (hgap : ∀ r : Fin m, p < r → 3 + Real.log (8 * (1 + |B.sideWeight| * (m : ℝ))) ≤
      (A.test i).path.referenceLog p u - (A.test i).path.referenceLog r u) :
    1 / (4 * (A.test i).path.rate p u) ≤
      (((B.narrowing i).geometry.room sign p).side u) := by
  let geometry := (B.narrowing i).geometry
  let z := atHeight sign u ((geometry.room sign p).side u)
  let D : ℝ := 1 + |B.sideWeight| * (m : ℝ)
  have hD : 0 < D := by dsimp only [D]; positivity
  have hroom : (geometry.room sign p).start < u := by rwa [geometry.common_start]
  have hrate := geometry.rates_positive sign p u hroom
  have hside : 0 < (geometry.room sign p).side u := by
    have hgood := ((geometry.room sign p).collar_small u hroom).1
    have horder := (geometry.room sign p).ordered u hroom
    have hc := (geometry.room sign p).collar_positive u hroom
    have hs := (geometry.room sign p).side_positive u hroom
    linarith
  obtain ⟨hidentity, hreal, hphase, hnorm, hzero⟩ := proxy_side_estimates B i sign hu hgeometry
  have hL : 16 ≤ (B.logarithm i p z).re := by dsimp only [z, geometry]; linarith
  have hrealRay := (real_mem_coupledDomain_iff geometry true p u).mpr hu
  have hold := (B.narrowing i).coupled_subset true hrealRay
  have hstart := (real_mem_coupledDomain_iff (A.test i).geometry true p u).mp hold
  have horiginal : ((A.test i).geometry.room true p).start < u := by
    rwa [(A.test i).geometry.common_start]
  have hnormPositive : 0 < ‖B.scale i p z‖ := by
    rw [← hidentity p le_rfl, Complex.norm_exp]
    positivity
  let M := ‖B.scale i p z‖ / (4 * D)
  have hM : 0 ≤ M := (div_pos hnormPositive (by positivity)).le
  have htailTerm (r : Fin m) (hr : p < r) : ‖B.scale i r z‖ ≤ M := by
    have hfr := (A.test i).geometry.reference_positive true p r u horiginal
    have hE : 1 ≤ Real.exp ((A.test i).path.referenceLog r u + 1) := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show 0 ≤ _ by linarith)
    have hbound : ‖B.scale i r z‖ ≤ 2 * Real.exp ((A.test i).path.referenceLog r u + 1) := by
      have h := (hnorm r hr.le).trans (add_le_add
        (Real.exp_le_exp.mpr (by linarith : (A.test i).path.referenceLog r u +
          (A.test i).geometry.error.value u ≤ (A.test i).path.referenceLog r u + 1)) hproxy)
      change ‖B.scale i r z‖ ≤ _ at h
      linarith
    apply (le_div_iff₀ (show 0 < 4 * D by positivity)).mpr
    calc
      _ ≤ (2 * Real.exp ((A.test i).path.referenceLog r u + 1)) * (4 * D) :=
        mul_le_mul_of_nonneg_right hbound (by positivity)
      _ = Real.exp ((A.test i).path.referenceLog r u + 1 + Real.log (8 * D)) := by
        rw [Real.exp_add ((A.test i).path.referenceLog r u + 1) (Real.log (8 * D)),
          Real.exp_log (by positivity)]
        ring
      _ ≤ Real.exp ((A.test i).path.referenceLog p u - 2) :=
        Real.exp_le_exp.mpr (by have h := hgap r hr; change 3 + Real.log (8 * D) ≤ _ at h; linarith)
      _ ≤ ‖B.scale i p z‖ := by
        rw [← hidentity p le_rfl, Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        change _ ≤ (B.logarithm i p z).re at hreal
        linarith
  have hsum : (∑ r ∈ Finset.univ.filter (p < ·), ‖B.scale i r z‖) ≤ (m : ℝ) * M := by
    calc
      _ ≤ ∑ _r ∈ Finset.univ.filter (p < ·), M :=
        Finset.sum_le_sum (fun r hr => htailTerm r (Finset.mem_filter.mp hr).2)
      _ ≤ ∑ _r : Fin m, M := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun _ _ _ => hM)
      _ = _ := by simp
  have hW : 0 ≤ geometry.sideWeight := geometry.sideWeight_positive.le
  have hWm : geometry.sideWeight * (m : ℝ) ≤ D := by
    have h := mul_le_mul_of_nonneg_right
      ((B.side_weight_bound i).trans (le_abs_self B.sideWeight)) (Nat.cast_nonneg m)
    dsimp only [D]
    linarith
  have htail : geometry.sideWeight * (∑ r ∈ Finset.univ.filter (p < ·), ‖B.scale i r z‖) ≤
      ‖B.scale i p z‖ / 4 := by
    calc
      _ ≤ geometry.sideWeight * ((m : ℝ) * M) := mul_le_mul_of_nonneg_left hsum hW
      _ = (geometry.sideWeight * (m : ℝ)) * M := by ring
      _ ≤ D * M := mul_le_mul_of_nonneg_right hWm hM
      _ = ‖B.scale i p z‖ / 4 := by dsimp only [M]; field_simp
  by_contra hsmall
  have hheight : (geometry.room sign p).side u * (A.test i).path.rate p u < 1 / 4 := by
    have h := (lt_div_iff₀ (show 0 < 4 * (A.test i).path.rate p u by positivity)).mp (lt_of_not_ge hsmall)
    nlinarith
  have him : |z.im| = (geometry.room sign p).side u := by
    dsimp only [z]
    rw [atHeight_im]
    cases sign <;> simp [lateralSign, abs_of_pos hside]
  have hphaseSmall : |(B.logarithm i p z).im| ≤ 1 := by
    have htriangle := abs_sub_le (B.logarithm i p z).im
      (z.im * (A.test i).path.rate p u) 0
    simp only [sub_zero, abs_mul, abs_of_pos hrate, him] at htriangle
    change |(B.logarithm i p z).im - z.im * (A.test i).path.rate p u| ≤ _ at hphase
    rw [him] at hphase
    have hpay := mul_le_mul_of_nonneg_right hgeometry
      (mul_nonneg hside.le hrate.le)
    nlinarith
  have hpositive := re_barrier_pos_of_central_phase p (B.scale i · z) (B.logarithm i p z)
    (hidentity p le_rfl) hL hphaseSmall hW
    (show 1 ≤ geometry.sidePower by linarith [geometry.sidePower_lower]) htail
  change 0 < B.x i z at hpositive
  change B.x i z = 0 at hzero
  linarith

/-- One permitted numerical threshold gives the same side-width bound
for every member and both sides, without controlling the narrowed epsilon. -/
theorem exists_proxy_side_width_threshold (B : CoupledProxyFamily G) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → B.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign u, (B.narrowing i).geometry.commonStart < u →
        far.threshold.Ready (A.test i).path u →
        1 / (4 * (A.test i).path.rate p u) ≤
          (((B.narrowing i).geometry.room sign p).side u) := by
  obtain ⟨base, hbase, hgeometry⟩ := exists_coupled_threshold_error_and_height B.far zero_lt_one
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    (B.error.tends_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)))
  let gap := 3 + Real.log (8 * (1 + |B.sideWeight| * (m : ℝ)))
  let level := max 18 (max (Real.exp U) gap)
  let far := enlargeCoupledFarThreshold base level
  refine ⟨far, fun i u h => hbase i u (raiseComparisonThreshold_ready_base h), ?_⟩
  intro i sign u hu hready
  have hpath := ((B.narrowing i).geometry.path_start).trans_lt hu
  have hcommon : (A.test i).geometry.commonStart < u :=
    (A.test i).geometry.commonStart_lt_of_mem_coupledDomain ((B.narrowing i).coupled_subset sign
      (real_mem_coupled_domain (B.narrowing i).geometry sign p u hu))
  have hgeometryBound := (hgeometry i u (raiseComparisonThreshold_ready_base hready) hcommon).1
  have hclock : Real.exp U ≤ Real.exp u := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons (A.test i).path.smallestNode
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    change level ≤ (A.test i).path.referenceLog (A.test i).path.smallestNode u at h
    rw [(A.test i).path.smallest_log u hpath] at h
    exact ((le_max_left _ _).trans (le_max_right 18 (max (Real.exp U) gap))).trans h
  have hproxyBound := (hU u (Real.exp_le_exp.mp hclock)).le
  have hreference : 18 ≤ (A.test i).path.referenceLog p u := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    exact (le_max_left _ _).trans h
  apply proxy_side_width_of_numerical_bounds B i sign hu hgeometryBound hproxyBound hreference
  intro r hr
  obtain ⟨e, he, hexpr⟩ := A.gap_comparisons p r hr
  have h := raiseComparisonThreshold_level hready he
  rw [hexpr] at h
  dsimp only [RateExpression.eval] at h
  have hgapLevel : gap ≤ level := (le_max_right _ _).trans (le_max_right _ _)
  change 3 + Real.log (8 * (1 + |B.sideWeight| * (m : ℝ))) ≤ _
  dsimp only [gap] at hgapLevel
  linarith

/-- A large preceding slope admits the whole physical tube of any fixed
preceding-rate width into the actual full proxy domain. -/
theorem mem_proxy_domain_of_preceding_rate_tube (B : CoupledProxyFamily G)
    {i : ι} (hp : 0 < p.val) {W : ℝ} (hW : 0 < W) {z : ℂ}
    (hstart : (B.narrowing i).geometry.commonStart < z.re)
    (hsides : ∀ sign, 1 / (4 * (A.test i).path.rate p z.re) ≤
      (((B.narrowing i).geometry.room sign p).side z.re))
    (hslope : 8 * W ≤ precedingSlope (A.test i).path p hp z.re)
    (hheight : |z.im| < 2 * W / (A.test i).path.rate (previousLevel p hp) z.re) :
    z ∈ B.domain i := by
  have hroom : (((B.narrowing i).geometry.room true p)).start < z.re := by
    rwa [(B.narrowing i).geometry.common_start]
  have hrate := (B.narrowing i).geometry.rates_positive true p z.re hroom
  have hprevroom : (((B.narrowing i).geometry.room true (previousLevel p hp))).start < z.re := by
    rwa [(B.narrowing i).geometry.common_start]
  have hprev := (B.narrowing i).geometry.rates_positive true (previousLevel p hp) z.re hprevroom
  have hslopeMul := (le_div_iff₀ hrate).mp hslope
  dsimp only [precedingSlope, precedingGapSpeed] at hslopeMul
  have hwidth : 2 * W / (A.test i).path.rate (previousLevel p hp) z.re ≤
      1 / (4 * (A.test i).path.rate p z.re) := by
    apply (div_le_div_iff₀ hprev (show 0 < 4 * (A.test i).path.rate p z.re by positivity)).mpr
    nlinarith
  have hbound : |z.im| < 1 / (4 * (A.test i).path.rate p z.re) := hheight.trans_le hwidth
  apply outerSideStrip_subset_fullCoupledDomain (B.narrowing i).geometry p
  refine ⟨hstart, ?_, ?_⟩
  · have h := (abs_lt.mp hbound).1
    linarith [hsides false]
  · exact (abs_lt.mp hbound).2.trans_le (hsides true)

/-- The actual wide tube is admitted above one common far threshold and
one common slope cutoff, with its preceding coordinate already holomorphic. -/
theorem exists_proxy_preceding_rate_tube_threshold (B : CoupledProxyFamily G)
    (W : ℝ) (hW : 0 < W) :
    ∃ far : CoupledFarThreshold G, ∀ i (hp : 0 < p.val) z,
      (B.narrowing i).geometry.commonStart < z.re →
      far.threshold.Ready (A.test i).path z.re →
      8 * W ≤ precedingSlope (A.test i).path p hp z.re →
      |z.im| < 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
      z ∈ B.domain i := by
  obtain ⟨far, _, hside⟩ := exists_proxy_side_width_threshold B
  exact ⟨far, fun i hp z hstart hready hslope hheight =>
    mem_proxy_domain_of_preceding_rate_tube B hp hW hstart
      (fun sign => hside i sign z.re hstart hready) hslope hheight⟩

end Hilbert16.Separation

#print axioms Hilbert16.Separation.side_mem_closure_coupledDomain
#print axioms Hilbert16.Separation.le_on_proxy_side_of_vertical
#print axioms Hilbert16.Separation.norm_proxy_scale_le_own_reference
#print axioms Hilbert16.Separation.proxy_side_estimates

#print axioms Hilbert16.Separation.re_barrier_pos_of_central_phase
#print axioms Hilbert16.Separation.proxy_side_width_of_numerical_bounds

#print axioms Hilbert16.Separation.exists_proxy_side_width_threshold
#print axioms Hilbert16.Separation.mem_proxy_domain_of_preceding_rate_tube
#print axioms Hilbert16.Separation.exists_proxy_preceding_rate_tube_threshold
