import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.LaterScaleSpeeds
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.Separation.AngularClosure
import Hilbert16.Separation.BiasCorrections
import Hilbert16.Separation.BiasDomination
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CompatibleRates
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.FinalProxyFamily
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.OuterDerivativeThreshold
import Hilbert16.Separation.OuterZeros
import Hilbert16.Separation.Pending.DominatedOuterBandControl
import Hilbert16.Separation.Pending.NonfinalProxyAssembly
import Hilbert16.Separation.Pending.NonfinalProxyAssemblyMargin
import Hilbert16.Separation.Pending.NonfinalSliceDerivative
import Hilbert16.Separation.Pending.NonfinalSliceDisk
import Hilbert16.Separation.Pending.NonfinalZeroMargin
import Hilbert16.Separation.Pending.PositiveRealHarnack
import Hilbert16.Separation.RateDecay
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RootNarrowing
/-!
Holomorphic proxies on a common narrowed full coupled domain at a nonfinal
retained index of any coupling depth: corrected later rates, their lifted
logarithms and positive proxy sides inside the old room. The first-band case
used by the main theorem is assembled in `HolomorphicProxiesPackage`.
Source: §3, lines 321–433 and 1376–1379.
-/

open Set Filter Metric Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- A defect envelope of the form `C e^{-u}` is dominated by an exponential
scale times its positive speed once the cut passes one explicit logarithm. -/
private lemma exp_neg_mul_le_exp_sub_one_mul
    {C κ f Λ u : ℝ} (hC : 0 < C) (hκ : 0 < κ) (hf : 1 ≤ f) (hΛ : 1 / κ ≤ Λ)
    (hu : Real.log (C * κ) ≤ u) :
    C * Real.exp (-u) ≤ Real.exp (f - 1) * Λ := by
  have hCK : 0 < C * κ := mul_pos hC hκ
  have hexp : Real.exp (-u) ≤ 1 / (C * κ) := by
    have h3 : Real.exp (-Real.log (C * κ)) = (C * κ)⁻¹ := by
      rw [Real.exp_neg, Real.exp_log hCK]
    have h4 : Real.exp (-u) ≤ Real.exp (-Real.log (C * κ)) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [h3] at h4
    simpa [one_div] using h4
  have hleft : C * Real.exp (-u) ≤ 1 / κ := by
    calc C * Real.exp (-u) ≤ C * (1 / (C * κ)) :=
          mul_le_mul_of_nonneg_left hexp hC.le
      _ = 1 / κ := by field_simp
  have hΛ0 : (0 : ℝ) ≤ Λ := (by positivity : (0 : ℝ) < 1 / κ).le.trans hΛ
  have hexp1 : 1 ≤ Real.exp (f - 1) := Real.one_le_exp (by linarith)
  calc C * Real.exp (-u) ≤ 1 / κ := hleft
    _ ≤ Λ := hΛ
    _ = 1 * Λ := (one_mul Λ).symm
    _ ≤ Real.exp (f - 1) * Λ := by gcongr

/-- A rate subject to the subexponential real-rate bound is beaten by its own
exponential scale once the reference logarithm passes
`2^12 C^2 (k+2)! / ε`. -/
private lemma rate_le_epsilon_scale_of_log_large
    {c C ε x rate : ℝ} {k : ℕ} (hc : 0 ≤ c) (hcC : c ≤ C) (hC : 0 ≤ C) (hε : 0 < ε)
    (hx : 1 ≤ x)
    (hrate : rate ≤ c * x * (1 + Real.log x) ^ k)
    (hxR : 2 ^ 12 * C ^ 2 * (((k + 2).factorial : ℕ) : ℝ) / ε ≤ x) :
    2 ^ 12 * c * rate ≤ ε * Real.exp x := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlogx : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
  have hone : (0 : ℝ) ≤ 1 + Real.log x := by linarith [Real.log_nonneg hx]
  have hlex : 1 + Real.log x ≤ x := by linarith
  have hpow : (1 + Real.log x) ^ k ≤ x ^ k := pow_le_pow_left₀ hone hlex k
  have hrate' : rate ≤ c * x ^ (k + 1) := by
    calc rate ≤ c * x * (1 + Real.log x) ^ k := hrate
      _ ≤ c * x * x ^ k := mul_le_mul_of_nonneg_left hpow (mul_nonneg hc hx0.le)
      _ = c * x ^ (k + 1) := by ring
  have hfact : (0 : ℝ) < (((k + 2).factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 2)
  have hexp : x ^ (k + 2) / (((k + 2).factorial : ℕ) : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x (le_trans zero_lt_one.le hx) (k + 2)
  have hcoef : 2 ^ 12 * C ^ 2 ≤ ε * x / (((k + 2).factorial : ℕ) : ℝ) := by
    rw [le_div_iff₀ hfact]
    have h := (div_le_iff₀ hε).mp hxR
    nlinarith
  have hsplit : ε * (x ^ (k + 2) / (((k + 2).factorial : ℕ) : ℝ)) =
      (ε * x / (((k + 2).factorial : ℕ) : ℝ)) * x ^ (k + 1) := by
    rw [show x ^ (k + 2) = x ^ (k + 1) * x by ring]
    field_simp
  calc 2 ^ 12 * c * rate ≤ 2 ^ 12 * c * (c * x ^ (k + 1)) := by gcongr
    _ = 2 ^ 12 * c ^ 2 * x ^ (k + 1) := by ring
    _ ≤ 2 ^ 12 * C ^ 2 * x ^ (k + 1) := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx0.le _)
        nlinarith
    _ ≤ (ε * x / (((k + 2).factorial : ℕ) : ℝ)) * x ^ (k + 1) :=
        mul_le_mul_of_nonneg_right hcoef (pow_nonneg hx0.le _)
    _ = ε * (x ^ (k + 2) / (((k + 2).factorial : ℕ) : ℝ)) := hsplit.symm
    _ ≤ ε * Real.exp x := mul_le_mul_of_nonneg_left hexp hε.le

/-- A sector bound of the form `‖f z‖ ≤ 2 Re f z` makes the real part
nonnegative. -/
private lemma re_nonneg_of_norm_le_two_mul_re {f : ℂ → ℂ} {z : ℂ}
    (h : ‖f z‖ ≤ 2 * (f z).re) : 0 ≤ (f z).re := by
  have := norm_nonneg (f z)
  linarith

/-- The distance of a vertical slice point from its real coordinate is the
signed height. -/
private lemma norm_atHeight_sub_real (sign : Bool) (u v : ℝ) :
    ‖atHeight sign u v - (u : ℂ)‖ = |v| := by
  have h : atHeight sign u v - (u : ℂ) =
      Complex.I * ((lateralSign sign * v : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [atHeight]
  rw [h, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_mul]
  cases sign <;> simp [lateralSign]

set_option maxHeartbeats 4000000 in
/-- Vertical-slice derivative control of `inwardBiasedCoupledBarrier` across
`Ioo ((room sign p).good u) ((room sign p).side u)` at a nonfinal retained
index `p.val + 1 < m`, half a unit past the room start and the correction cut,
for an inward bias in the sector that dominates the geometry and correction
errors by the fixed factor: negative vertical derivative at zeros
(transversality) and vertical derivative magnitude bounded by
`M * exp (referenceLog p u + 1) * rate p u`. The corrected scales are
holomorphic, so interior Cauchy estimates on disks of radius comparable to the
bias over the speed compare them with the determination scales, whose
first derivatives are the angular speeds.
Source: 02-flags.tex:355–360, 389–406, 510–553, 636–697; 03-separation.tex:321–433. -/
theorem exists_nonfinal_inwardBiasedCoupledBarrier_vertical_deriv_control
    (G : CoupledFamily A E p ell) (Q : CoupledQuantitativeControl G)
    (_S : CoupledSourceEnvelope G) (hnonfinal : p.val + 1 < m)
    (base : CoupledFarThreshold G) (bias : ℂ → ℂ) (cutFloor : ℝ)
    (hfloor : 0 ≤ cutFloor)
    (hbiasAnalytic : AnalyticOnNhd ℂ bias {z : ℂ | -1 < z.re})
    (hbiasSector : ∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1 → ‖bias z‖ ≤ 2 * (bias z).re)
    (hbiasSmall : ∀ z : ℂ, cutFloor ≤ z.re → ‖bias z‖ ≤ 1)
    (hdominate : ∀ i (ub : ℝ), cutFloor ≤ ub → (A.test i).workingAnchor - R.backstep ≤ ub →
      (∀ u, ub ≤ u → base.threshold.Ready (A.test i).path u) →
      ∀ z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
          {w : ℂ | ub < w.re},
        nonfinalBiasDomination Q * ((A.test i).geometry.error.value z.re +
          ∑ r ∈ Finset.univ.filter (p ≤ ·),
            ‖correctedFullCoupledRate G i ub r z - fullCoupledRate G i r z‖) ≤
          (bias z).re)
    (error : VanishingModulus)
    (hcorrection : ∀ i (ub : ℝ), cutFloor ≤ ub → (A.test i).workingAnchor - R.backstep ≤ ub →
      (∀ u, ub ≤ u → base.threshold.Ready (A.test i).path u) →
      let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
        {z : ℂ | ub < z.re}
      (∀ r : Fin m, p ≤ r → AnalyticOnNhd ℂ (inwardBiasedCoupledRate G i ub bias r) U) ∧
      AnalyticOnNhd ℂ (inwardBiasedCoupledLogarithm G i ub bias p) U ∧
      (∀ z ∈ U, Complex.exp (inwardBiasedCoupledLogarithm G i ub bias p z) =
        inwardBiasedCoupledRate G i ub bias p z) ∧
      (∀ z ∈ U, ‖inwardBiasedCoupledLogarithm G i ub bias p z - fullRawLog G i p z‖ ≤
        error.value z.re) ∧
      ∀ z ∈ U, 16 ≤ (inwardBiasedCoupledLogarithm G i ub bias p z).re) :
    ∃ (derivativeFar : CoupledFarThreshold G) (M : ℝ), 0 < M ∧
      (∀ i u, derivativeFar.threshold.Ready (A.test i).path u →
        base.threshold.Ready (A.test i).path u) ∧
      ∀ i (ub : ℝ), cutFloor ≤ ub → (A.test i).workingAnchor - R.backstep ≤ ub →
        (∀ u, ub ≤ u → derivativeFar.threshold.Ready (A.test i).path u) →
        ∀ sign u, max (A.test i).geometry.commonStart ub + 1 / 2 ≤ u →
        ∀ v ∈ Ioo (((A.test i).geometry.room sign p).good u)
          (((A.test i).geometry.room sign p).side u),
        (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
          (A.test i).geometry.sidePower (atHeight sign u v)).re = 0 →
        (∃ d : ℝ, d < 0 ∧ HasDerivAt
          (fun t : ℝ => (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower (atHeight sign u t)).re) d v) ∧
        ∀ t ∈ Icc (((A.test i).geometry.room sign p).good u) v,
          HasDerivAt
            (fun s => (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower (atHeight sign u s)).re)
            (deriv (fun s => (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower (atHeight sign u s)).re) t) t ∧
          ‖deriv (fun s => (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower (atHeight sign u s)).re) t‖ ≤
            M * Real.exp ((A.test i).path.referenceLog p u + 1) * (A.test i).path.rate p u := by
  classical
  obtain ⟨decayFar, Kd, hKd, _hdecayQ, hdecay⟩ := exists_fullCoupledRate_defect_decay G Q
  obtain ⟨Uerr, hUerr⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1024)))
  obtain ⟨Uerr2, hUerr2⟩ := eventually_atTop.mp
    (error.tends_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1024)))
  let Cdec : ℝ := 1024 * Kd * Real.exp (1 / 64)
  let Crat : ℝ := 512 * (|Q.sideWeight| + 1) * (m + 1) * Kd * Real.exp (1 / 64)
  let Rfloor : ℝ := max (Uerr + 1 / 64)
    (max Uerr2 (max 1 (max (Real.log (Cdec * A.commonBound))
      (Real.log (Crat * A.commonBound)))))
  let Rlog : ℝ := max 1
    (2 ^ 12 * A.commonBound ^ 2 * (((A.polylogBound + 2).factorial : ℕ) : ℝ) / Q.epsilon p)
  obtain ⟨errFar, herrBase, herrFar⟩ :=
    exists_coupled_threshold_error_and_height base (by norm_num : (0 : ℝ) < 1 / 1024)
  obtain ⟨derFar, hderBase, hderFar⟩ :=
    exists_coupled_outer_derivative_threshold errFar Q (cutFloor + 1)
  let G0 : ℝ := 2 ^ 9 * (|Q.sideWeight| + 1) * (m + 1)
  obtain ⟨floorFar, hfloorBase, hfloorGreat⟩ :=
    exists_coupled_threshold_real_floor (enlargeCoupledFarThreshold derFar G0) Rfloor
  let far : CoupledFarThreshold G :=
    enlargeCoupledFarThreshold floorFar (max G0 (max Rlog (max (8 * A.commonBound) 64)))
  refine ⟨combineCoupledFarThreshold far decayFar, 2, by norm_num, ?_, ?_⟩
  · intro i u h
    have h1 : far.threshold.Ready (A.test i).path u := (combineCoupledFarThreshold_ready h).1
    have h2 : floorFar.threshold.Ready (A.test i).path u := by
      have hw' : (raiseComparisonThreshold floorFar.threshold A.threshold
          (max G0 (max Rlog (max (8 * A.commonBound) 64)))).Ready (A.test i).path u := h1
      exact fun e he => hw' e (List.mem_append_left _ he)
    exact herrBase i u (hderBase i u (fun e he => (hfloorBase i u h2) e (List.mem_append_left _ he)))
  · intro i ub hub hanchor hready sign u hu v hv hzero
    have hfarOf : ∀ w : ℝ, ub ≤ w → far.threshold.Ready (A.test i).path w :=
      fun w hw => (combineCoupledFarThreshold_ready (hready w hw)).1
    have hdecayOf : ∀ w : ℝ, ub ≤ w → decayFar.threshold.Ready (A.test i).path w :=
      fun w hw => (combineCoupledFarThreshold_ready (hready w hw)).2
    have hfarToFloor : ∀ w : ℝ, far.threshold.Ready (A.test i).path w →
        floorFar.threshold.Ready (A.test i).path w := by
      intro w hw
      have hw' : (raiseComparisonThreshold floorFar.threshold A.threshold
          (max G0 (max Rlog (max (8 * A.commonBound) 64)))).Ready (A.test i).path w := hw
      exact fun e he => hw' e (List.mem_append_left _ he)
    have hfloorToDer : ∀ w : ℝ, floorFar.threshold.Ready (A.test i).path w →
        derFar.threshold.Ready (A.test i).path w := by
      intro w hw
      exact fun e he => (hfloorBase i w hw) e (List.mem_append_left _ he)
    have hbaseOf : ∀ w : ℝ, ub ≤ w → base.threshold.Ready (A.test i).path w :=
      fun w hw => herrBase i w (hderBase i w (hfloorToDer w (hfarToFloor w (hfarOf w hw))))
    have huMax : max (A.test i).geometry.commonStart ub < u := by linarith
    have huCommon : (A.test i).geometry.commonStart < u := (le_max_left _ _).trans_lt huMax
    have huUb : ub < u := (le_max_right _ _).trans_lt huMax
    have huUbHalf : ub + 1 / 2 ≤ u := by
      have := le_max_right (A.test i).geometry.commonStart ub
      linarith
    have huCommonHalf : (A.test i).geometry.commonStart + 1 / 2 ≤ u := by
      have := le_max_left (A.test i).geometry.commonStart ub
      linarith
    have hpathStart : (A.test i).path.start < u :=
      (A.test i).geometry.path_start.trans_lt huCommon
    have hroomStart : ((A.test i).geometry.room sign p).start < u := by
      rwa [(A.test i).geometry.common_start]
    have hfarU : far.threshold.Ready (A.test i).path u := hfarOf u huUb.le
    have hfarU' : (raiseComparisonThreshold floorFar.threshold A.threshold
        (max G0 (max Rlog (max (8 * A.commonBound) 64)))).Ready (A.test i).path u := hfarU
    have hfloorReady : floorFar.threshold.Ready (A.test i).path u :=
      hfarToFloor u hfarU
    have hfloorU : Rfloor < u :=
      hfloorGreat i u hpathStart.le hfloorReady
    have hderU := hderFar i u huCommon (hfloorToDer u hfloorReady)
    obtain ⟨-, -, hlog18, hrate2eps⟩ := hderU
    have hlevelOf : ∀ {e : RateExpression m × ℝ}, e ∈ A.threshold.comparisons →
        (max G0 (max Rlog (max (8 * A.commonBound) 64))) ≤ e.1.eval (A.test i).path u := by
      intro e he
      have h := hfarU' (e.1, max e.2 (max G0 (max Rlog (max (8 * A.commonBound) 64))))
        (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩))
      exact le_trans (le_max_right _ _) h
    have hRlogLe : Rlog ≤ (A.test i).path.referenceLog p u := by
      obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
      have h := hlevelOf he
      rw [hexpr] at h
      exact le_trans (le_trans (le_max_left Rlog (max (8 * A.commonBound) 64))
        (le_max_right G0 (max Rlog (max (8 * A.commonBound) 64)))) h
    have hspeedLe : 8 * A.commonBound ≤ (A.test i).path.rate p u := by
      obtain ⟨e, he, hexpr⟩ := A.speed_comparisons p
      have h := hlevelOf he
      rw [hexpr] at h
      exact le_trans (le_trans (le_trans (le_max_left (8 * A.commonBound) 64)
        (le_max_right Rlog (max (8 * A.commonBound) 64)))
        (le_max_right G0 (max Rlog (max (8 * A.commonBound) 64)))) h
    have hspeed64 : 64 ≤ (A.test i).path.rate p u := by
      obtain ⟨e, he, hexpr⟩ := A.speed_comparisons p
      have h := hlevelOf he
      rw [hexpr] at h
      exact le_trans (le_trans (le_trans (le_max_right (8 * A.commonBound) 64)
        (le_max_right Rlog (max (8 * A.commonBound) 64)))
        (le_max_right G0 (max Rlog (max (8 * A.commonBound) 64)))) h
    have hgap : ∀ r : Fin m, p < r →
        G0 ≤ (A.test i).path.referenceLog p u - (A.test i).path.referenceLog r u := by
      intro r hr
      obtain ⟨e, he, hexpr⟩ := A.gap_comparisons p r hr
      have h := hlevelOf he
      have hval : RateExpression.eval (A.test i).path e.1 u =
          (A.test i).path.referenceLog p u - (A.test i).path.referenceLog r u := by
        rw [hexpr]
        simp [RateExpression.eval]
        ring
      rw [hval] at h
      have hlevel : G0 ≤ max G0 (max Rlog (max (8 * A.commonBound) 64)) := le_max_left _ _
      linarith [hlevel, h]
    have herrNear : ∀ x : ℝ, |x - u| ≤ 1 / 64 →
        (A.test i).geometry.error.value x ≤ 1 / 1024 := by
      intro x hx
      have hle : Uerr + 1 / 64 ≤ Rfloor := le_max_left _ _
      have hx' : Uerr < x := by linarith [(abs_le.mp hx).1]
      have hcut : (A.test i).workingAnchor - R.backstep ≤ x := by
        rw [← (A.test i).geometry_backstep]
        linarith [(abs_le.mp hx).1]
      exact (A.geometry_error_bound i x hcut).trans (hUerr x hx'.le).le
    have herrU16 : (A.test i).geometry.error.value u ≤ 1 / 16 := by
      have := herrNear u (by norm_num)
      linarith
    have hratePos : 0 < (A.test i).path.rate p u := by linarith
    have hconstLe : (A.test i).geometry.constant ≤ A.commonBound := A.geometry_bound i
    have hcpos : 0 < (A.test i).geometry.constant := (A.test i).geometry.constant_positive
    have hcommonPos : 0 < A.commonBound := A.commonBound_positive
    have hepsPos : 0 < Q.epsilon p := Q.epsilon_positive p
    have hvMem : atHeight sign u v ∈ ((A.test i).geometry.room sign p).domain := by
      refine (atHeight_mem_band_iff _ _ _).mpr ⟨hroomStart, ?_, ?_⟩
      · have hord := ((A.test i).geometry.room sign p).ordered u hroomStart
        have hcol := ((A.test i).geometry.room sign p).collar_positive u hroomStart
        linarith [hord.1, hv.1]
      · have hord := ((A.test i).geometry.room sign p).ordered u hroomStart
        have hside := ((A.test i).geometry.room sign p).side_positive u hroomStart
        linarith [hord.2.2, hv.2]
    have hv_abs : |v| ≤ 1 / 8 := by
      have hw := (A.test i).geometry.angular_width sign p (atHeight sign u v) hvMem
      rw [atHeight_im, atHeight_re] at hw
      have h1 : |lateralSign sign * v| = |v| := by cases sign <;> simp [lateralSign]
      rw [h1] at hw
      have hconst : (A.test i).geometry.constant / (A.test i).path.rate p u ≤ 1 / 8 := by
        rw [div_le_iff₀ hratePos]
        nlinarith
      linarith
    have ht_abs : ∀ t : ℝ, t ∈ Icc (((A.test i).geometry.room sign p).good u) v → |t| ≤ 1 / 8 := by
      intro t ht
      have htmem : atHeight sign u t ∈ ((A.test i).geometry.room sign p).domain := by
        refine (atHeight_mem_band_iff _ _ _).mpr ⟨hroomStart, ?_, ?_⟩
        · have hord := ((A.test i).geometry.room sign p).ordered u hroomStart
          have hcol := ((A.test i).geometry.room sign p).collar_positive u hroomStart
          linarith [hord.1, ht.1]
        · have hord := ((A.test i).geometry.room sign p).ordered u hroomStart
          have hside := ((A.test i).geometry.room sign p).side_positive u hroomStart
          linarith [hord.2.2, ht.2, hv.2]
      have hw := (A.test i).geometry.angular_width sign p (atHeight sign u t) htmem
      rw [atHeight_im, atHeight_re] at hw
      have h1 : |lateralSign sign * t| = |t| := by cases sign <;> simp [lateralSign]
      rw [h1] at hw
      have hconst : (A.test i).geometry.constant / (A.test i).path.rate p u ≤ 1 / 8 := by
        rw [div_le_iff₀ hratePos]
        nlinarith
      linarith
    have hzvInterior : atHeight sign u v ∈ coupledInterior (A.test i).geometry sign p p := by
      refine height_mem_outer_interior_of_ge_good (u := u) (v := v)
        (A.test i).geometry sign p huCommon hv.1.le ?_
      have hord := ((A.test i).geometry.room sign p).ordered u hroomStart
      have hside := ((A.test i).geometry.room sign p).side_positive u hroomStart
      linarith [hord.2.2, hv.2]
    have hgoodPos : 0 < ((A.test i).geometry.room sign p).good u :=
      (((A.test i).geometry.room sign p).collar_small u hroomStart).1
    have hzvClipped : atHeight sign u v ∈
        coupledDomain (rootClippedGeometry (A.test i).geometry) sign p := by
      refine mem_rootClipped_coupledDomain_of_nonneg_below_outer_side (z := atHeight sign u v)
        (A.test i).geometry sign p ?_ ?_ ?_
      · rw [atHeight_re]; exact huCommon
      · rw [signedHeight_atHeight]; linarith [hv.1, hgoodPos]
      · rw [signedHeight_atHeight, atHeight_re]; exact hv.2
    have hzvU : atHeight sign u v ∈
        fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩ {z : ℂ | ub < z.re} :=
      ⟨⟨sign, hzvClipped⟩, by simpa [atHeight_re] using huUb⟩
    obtain ⟨hscaleAn, hlogAn, hident, hlogErr, hlogLow⟩ :=
      hcorrection i ub hub hanchor (fun w hw => hbaseOf w hw)
    have herrSmall : error.value u ≤ 1 / 1024 := by
      have hU2 : Uerr2 ≤ Rfloor := (le_max_left _ _).trans (le_max_right _ _)
      have hlt : Uerr2 < u := by linarith
      exact (hUerr2 u hlt.le).le
    have hlogCloseDet : ‖inwardBiasedCoupledLogarithm G i ub bias p (atHeight sign u v) -
        ((A.test i).geometry.determination sign p).logarithm p (atHeight sign u v)‖ ≤ 1 := by
      have h1 := hlogErr (atHeight sign u v) hzvU
      rw [atHeight_re] at h1
      rw [fullRawLog_on_piece G le_rfl hzvInterior hzvClipped p] at h1
      linarith
    have hdetLog : 17 ≤ (((A.test i).geometry.determination sign p).logarithm p
        (atHeight sign u v)).re := by
      have h := (abs_le.mp ((A.test i).geometry.angular_real sign p p (atHeight sign u v)
        le_rfl hvMem)).1
      rw [atHeight_re] at h
      linarith
    have hbiasSectorZv : ‖bias (atHeight sign u v)‖ ≤ 2 * (bias (atHeight sign u v)).re := by
      refine hbiasSector (atHeight sign u v) ?_ ?_
      · rw [atHeight_re]; linarith
      · rw [atHeight_im]
        have h1 : |lateralSign sign * v| = |v| := by cases sign <;> simp [lateralSign]
        rw [h1]; linarith
    have hbiasSmallZv : ‖bias (atHeight sign u v)‖ ≤ 1 := by
      refine hbiasSmall (atHeight sign u v) ?_
      rw [atHeight_re]
      exact le_trans hub huUb.le
    have hdomZv := hdominate i ub hub hanchor (fun w hw => hbaseOf w hw) (atHeight sign u v) hzvU
    have hdet := detBarrier_re_mem_of_inwardBarrier_re_eq_zero Q hzvInterior hzvClipped
      (by rw [atHeight_re]; exact huUb) hbiasSectorZv hbiasSmallZv
      (hident (atHeight sign u v) hzvU) hlogCloseDet
      (hlogLow (atHeight sign u v) hzvU) hdetLog hdomZv hzero
    let β : ℝ := (((A.test i).geometry.determination sign p).barrier p
      (A.test i).geometry.sideWeight (A.test i).geometry.sidePower (atHeight sign u v)).re
    have hdet1 : (bias (atHeight sign u v)).re / 2 ≤ β := hdet.1
    have hdet2 : β ≤ 2 * (bias (atHeight sign u v)).re := hdet.2
    have hβ0 : 0 ≤ β := by
      have hb0 : 0 ≤ (bias (atHeight sign u v)).re :=
        re_nonneg_of_norm_le_two_mul_re hbiasSectorZv
      linarith
    have hβle2 : β ≤ 2 := by
      have hb1 : (bias (atHeight sign u v)).re ≤ 1 :=
        (Complex.re_le_norm _).trans hbiasSmallZv
      linarith
    have hballHalfSub : Metric.ball (atHeight sign u v) (1 / 2) ⊆ {z : ℂ | -1 < z.re} := by
      intro x hx
      have hd : ‖x - atHeight sign u v‖ < 1 / 2 := mem_ball_iff_norm.mp hx
      have hre : |x.re - (atHeight sign u v).re| ≤ ‖x - atHeight sign u v‖ := by
        simpa using Complex.abs_re_le_norm (x - atHeight sign u v)
      rw [atHeight_re] at hre
      have hlow := (abs_le.mp hre).1
      have hu0 : (0 : ℝ) < u := lt_of_le_of_lt (le_trans hfloor hub) huUb
      have hstep : x.re > u - 1 / 2 := by linarith [hlow, hd]
      change -1 < x.re
      linarith [hstep, hu0]
    have hballHalfSector : ∀ x ∈ Metric.ball (atHeight sign u v) (1 / 2), 0 ≤ x.re ∧ |x.im| ≤ 1 := by
      intro x hx
      have hd : ‖x - atHeight sign u v‖ < 1 / 2 := mem_ball_iff_norm.mp hx
      have hre : |x.re - u| ≤ ‖x - atHeight sign u v‖ := by
        have h := Complex.abs_re_le_norm (x - atHeight sign u v)
        simpa [atHeight_re] using h
      have him : |x.im - lateralSign sign * v| ≤ ‖x - atHeight sign u v‖ := by
        have h := Complex.abs_im_le_norm (x - atHeight sign u v)
        simpa [atHeight_im] using h
      have hre' := (abs_le.mp hre).1
      have hsum : |x.im| ≤ |x.im - lateralSign sign * v| + |lateralSign sign * v| := by
        have h := abs_add_le (x.im - lateralSign sign * v) (lateralSign sign * v)
        simpa using h
      have himv : |lateralSign sign * v| = |v| := by cases sign <;> simp [lateralSign]
      rw [himv] at hsum
      constructor
      · have huUbHalf : ub + 1 / 2 ≤ u := by
          have := le_max_right (A.test i).geometry.commonStart ub
          linarith
        linarith
      · linarith
    have hballOneSub : Metric.ball ((u : ℂ)) 1 ⊆ {z : ℂ | -1 < z.re} := by
      intro x hx
      have hd : ‖x - (u : ℂ)‖ < 1 := mem_ball_iff_norm.mp hx
      have hre : |x.re - u| ≤ ‖x - (u : ℂ)‖ := by
        simpa using Complex.abs_re_le_norm (x - (u : ℂ))
      have hlow := (abs_le.mp hre).1
      have hRfloor1 : (1 : ℝ) ≤ Rfloor := by
        dsimp only [Rfloor]
        exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hstep : x.re > u - 1 := by linarith [hlow, hd]
      change -1 < x.re
      linarith [hstep, hRfloor1, hfloorU]
    have hballOneSector : ∀ x ∈ Metric.ball ((u : ℂ)) 1, 0 ≤ x.re ∧ |x.im| ≤ 1 := by
      intro x hx
      have hd : ‖x - (u : ℂ)‖ < 1 := mem_ball_iff_norm.mp hx
      have hre : |x.re - u| ≤ ‖x - (u : ℂ)‖ := by
        simpa using Complex.abs_re_le_norm (x - (u : ℂ))
      have him : |x.im| ≤ ‖x - (u : ℂ)‖ := by
        have h := Complex.abs_im_le_norm (x - (u : ℂ))
        simpa using h
      have hlow := (abs_le.mp hre).1
      constructor
      · have hRfloor1 : (1 : ℝ) ≤ Rfloor := by
          dsimp only [Rfloor]
          exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
        linarith [hlow, hd, hRfloor1, hfloorU]
      · linarith [him, hd]
    have harnackOuter : (bias ((u : ℂ))).re ≤ 2 * (bias (atHeight sign u v)).re := by
      refine re_le_two_mul_re_of_re_nonneg (f := bias) (z := atHeight sign u v)
        (w := ((u : ℂ))) (R := 1 / 2) (by norm_num) ?_ ?_ ?_
      · exact hbiasAnalytic.differentiableOn.mono hballHalfSub
      · intro x hx
        exact re_nonneg_of_norm_le_two_mul_re
          (hbiasSector x (hballHalfSector x hx).1 (hballHalfSector x hx).2)
      · rw [norm_sub_rev, norm_atHeight_sub_real]
        linarith
    have harnackInner : ∀ w : ℂ, ‖w - (u : ℂ)‖ ≤ 1 / 4 →
        (bias w).re ≤ 2 * (bias ((u : ℂ))).re := by
      intro w hw
      refine re_le_two_mul_re_of_re_nonneg (f := bias) (z := ((u : ℂ))) (w := w)
        (R := 1) (by norm_num) ?_ ?_ ?_
      · exact hbiasAnalytic.differentiableOn.mono hballOneSub
      · intro x hx
        exact re_nonneg_of_norm_le_two_mul_re
          (hbiasSector x (hballOneSector x hx).1 (hballOneSector x hx).2)
      · simpa using hw
    have hbiasBound : ∀ w : ℂ, ‖w - (u : ℂ)‖ ≤ 1 / 4 → (bias w).re ≤ 8 * β := by
      intro w hw
      have h1 := harnackInner w hw
      have h2 := harnackOuter
      have h3 : (bias (atHeight sign u v)).re ≤ 2 * β := by linarith
      linarith
    have hDpos : 0 < nonfinalBiasDomination Q := by
      unfold nonfinalBiasDomination
      positivity
    have hD16 : (2 : ℝ) ^ 16 ≤ nonfinalBiasDomination Q := by
      unfold nonfinalBiasDomination
      have h1 : (1 : ℝ) ≤ (|Q.sideWeight| + 1) * (m + 1) := by
        have hs : (0 : ℝ) ≤ |Q.sideWeight| := abs_nonneg _
        have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) 16]
    have herr16 : ∀ x : ℝ, |x - u| ≤ 1 / 64 →
        16 * (A.test i).geometry.error.value x ≤ β := by
      intro x hx
      have hxub : ub < x := by linarith [huUbHalf, (abs_le.mp hx).1]
      have hxcommon : (A.test i).geometry.commonStart < x := by
        linarith [huCommonHalf, (abs_le.mp hx).1]
      have hxmem : (x : ℂ) ∈
          fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩ {z : ℂ | ub < z.re} :=
        ⟨⟨sign, real_mem_rootClipped_coupledDomain (A.test i).geometry sign p hxcommon⟩,
          by simpa using hxub⟩
      have hdomx := hdominate i ub hub hanchor (fun w hw => hbaseOf w hw) (x : ℂ) hxmem
      have hbiasx : (bias (x : ℂ)).re ≤ 8 * β := by
        apply hbiasBound
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        linarith [(abs_le.mp hx).2]
      have hsum : 0 ≤ ∑ r ∈ Finset.univ.filter (p ≤ ·),
          ‖correctedFullCoupledRate G i ub r (x : ℂ) - fullCoupledRate G i r (x : ℂ)‖ :=
        Finset.sum_nonneg (fun r _ => norm_nonneg _)
      have herrn : 0 ≤ (A.test i).geometry.error.value x := (A.test i).geometry.error.nonnegative x
      have hkey : nonfinalBiasDomination Q * (A.test i).geometry.error.value x ≤ 8 * β := by
        calc nonfinalBiasDomination Q * (A.test i).geometry.error.value x
            ≤ nonfinalBiasDomination Q *
              ((A.test i).geometry.error.value x + ∑ r ∈ Finset.univ.filter (p ≤ ·),
                ‖correctedFullCoupledRate G i ub r (x : ℂ) - fullCoupledRate G i r (x : ℂ)‖) := by
              gcongr
              linarith
          _ ≤ (bias (x : ℂ)).re := hdomx
          _ ≤ 8 * β := hbiasx
      have h2 : (A.test i).geometry.error.value x ≤ 8 * β / nonfinalBiasDomination Q := by
        rw [le_div_iff₀ hDpos]
        linarith
      have h3 : 8 * β / nonfinalBiasDomination Q ≤ 8 * β / (2 : ℝ) ^ 16 :=
        div_le_div_of_nonneg_left (by linarith) (by norm_num) hD16
      have h4 : 8 * β / (2 : ℝ) ^ 16 = β / 8192 := by ring_nf
      linarith
    have hrateBound : (A.test i).path.rate p u ≤
        (A.test i).geometry.constant * (A.test i).path.referenceLog p u *
          (1 + Real.log ((A.test i).path.referenceLog p u)) ^ A.polylogBound := by
      have hbase := ((A.test i).geometry.real_rate_bounds sign p p u hroomStart).2
      have hk : (A.test i).geometry.polylogPower ≤ A.polylogBound := A.polylog_bound i
      have hx1 : (1 : ℝ) ≤ 1 + Real.log ((A.test i).path.referenceLog p u) := by
        have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ (A.test i).path.referenceLog p u)
        linarith
      have hcpos' : 0 ≤ (A.test i).geometry.constant * (A.test i).path.referenceLog p u := by
        positivity
      calc (A.test i).path.rate p u ≤
            (A.test i).geometry.constant * (A.test i).path.referenceLog p u *
              (1 + Real.log ((A.test i).path.referenceLog p u)) ^ (A.test i).geometry.polylogPower := hbase
        _ ≤ (A.test i).geometry.constant * (A.test i).path.referenceLog p u *
              (1 + Real.log ((A.test i).path.referenceLog p u)) ^ A.polylogBound :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 hk) hcpos'
    have hxR : 2 ^ 12 * A.commonBound ^ 2 *
        (((A.polylogBound + 2).factorial : ℕ) : ℝ) / Q.epsilon p ≤
        (A.test i).path.referenceLog p u := by
      exact (le_max_right _ _).trans hRlogLe
    have hscaleLarge : 2 ^ 12 * (A.test i).geometry.constant * (A.test i).path.rate p u ≤
        (A.test i).geometry.epsilon p * Real.exp ((A.test i).path.referenceLog p u) := by
      rw [Q.epsilon_fixed i p]
      exact rate_le_epsilon_scale_of_log_large hcpos.le hconstLe (le_of_lt hcommonPos) hepsPos
        (by linarith : (1 : ℝ) ≤ (A.test i).path.referenceLog p u) hrateBound hxR
    have hdefectFull : ∀ r : Fin m, p ≤ r → ∀ w : ℂ, |w.re - u| ≤ 1 / 64 →
        w ∈ coupledDomain (rootClippedGeometry (A.test i).geometry) sign p →
        ‖pathDefect (fullCoupledRate G i r) w‖ ≤ Kd * Real.exp (-(u - 1 / 64)) := by
      intro r hr w hwr hwclip
      have hworig : w ∈ coupledDomain (A.test i).geometry sign p :=
        (rootClippedNarrowing (A.test i).geometry p).coupled_subset sign hwclip
      have hreadyw : decayFar.threshold.Ready (A.test i).path w.re := by
        apply hdecayOf w.re
        linarith [huUbHalf, (abs_le.mp hwr).1]
      have hanchorw : (A.test i).workingAnchor - R.backstep ≤ w.re := by
        linarith [hanchor, huUbHalf, (abs_le.mp hwr).1]
      have hfd := hdecay i r w hr ⟨sign, hworig⟩ hanchorw hreadyw
      have hmono : Real.exp (-w.re) ≤ Real.exp (-(u - 1 / 64)) := by
        apply Real.exp_le_exp.mpr
        linarith [(abs_le.mp hwr).1]
      calc ‖pathDefect (fullCoupledRate G i r) w‖ ≤ Kd * Real.exp (-w.re) := hfd
        _ ≤ Kd * Real.exp (-(u - 1 / 64)) := by gcongr
    have hdefectDisk : ∀ r : Fin m, p ≤ r → ∀ w : ℂ, |w.re - u| ≤ 1 / 64 →
        w ∈ coupledInterior (A.test i).geometry sign p p →
        w ∈ coupledDomain (rootClippedGeometry (A.test i).geometry) sign p →
        ‖pathDefect (((A.test i).geometry.determination sign p).scale r) w‖ ≤
          Kd * Real.exp (-(u - 1 / 64)) := by
      intro r hr w hwr hwint hwclip
      have hworig : w ∈ coupledDomain (A.test i).geometry sign p :=
        (rootClippedNarrowing (A.test i).geometry p).coupled_subset sign hwclip
      have hclosed : w ∈ coupledClosedInterior (A.test i).geometry sign p p := by
        obtain ⟨hband, hrest⟩ := hwint
        exact ⟨hband, fun h => (hrest.1 h).le, fun h => (hrest.2 h).le⟩
      have heq1 : fullCoupledRate G i r =ᶠ[𝓝 w] (G.packet i sign).rate r := by
        filter_upwards [(Q.domains_open i sign).mem_nhds hworig] with x hx
        exact fullCoupledRate_eqOn Q i sign r hr hx
      have heq2 := (G.packet i sign).closed_rate_local p le_rfl r w hr hclosed hworig
      have hpd : pathDefect (fullCoupledRate G i r) w =
          pathDefect (((A.test i).geometry.determination sign p).scale r) w :=
        (pathDefect_congr heq1).trans (pathDefect_congr heq2)
      rw [← hpd]
      exact hdefectFull r hr w hwr hwclip
    have hCdecPos : 0 < Cdec := by
      have h2 : (0 : ℝ) < Real.exp (1 / 64) := Real.exp_pos _
      dsimp only [Cdec]
      positivity
    have hCratPos : 0 < Crat := by
      have h1 : (0 : ℝ) < |Q.sideWeight| + 1 := by linarith [abs_nonneg Q.sideWeight]
      have h2 : (0 : ℝ) < Real.exp (1 / 64) := Real.exp_pos _
      dsimp only [Crat]
      positivity
    have hrateGeC (r : Fin m) : 1 / A.commonBound ≤ (A.test i).path.rate r u := by
      have hsmall : ((A.test i).geometry.room sign p).start < u := hroomStart
      have hlog1 : (1 : ℝ) < (A.test i).path.referenceLog r u :=
        (A.test i).geometry.reference_positive sign p r u hsmall
      have hlow := ((A.test i).geometry.real_rate_bounds sign p r u hsmall).1
      have h1 : (1 : ℝ) / A.commonBound ≤ 1 / (A.test i).geometry.constant :=
        one_div_le_one_div_of_le hcpos hconstLe
      have h2 : (1 : ℝ) / (A.test i).geometry.constant ≤
          (A.test i).path.referenceLog r u / (A.test i).geometry.constant :=
        div_le_div_of_nonneg_right (by linarith) hcpos.le
      linarith
    have hfloorDec : Real.log (Cdec * A.commonBound) ≤ u := by
      have hle : Real.log (Cdec * A.commonBound) ≤ Rfloor := by
        have h1 : Real.log (Cdec * A.commonBound) ≤
            max (Real.log (Cdec * A.commonBound)) (Real.log (Crat * A.commonBound)) :=
          le_max_left _ _
        have h2 : max (Real.log (Cdec * A.commonBound)) (Real.log (Crat * A.commonBound)) ≤
            max 1 (max (Real.log (Cdec * A.commonBound)) (Real.log (Crat * A.commonBound))) :=
          le_max_right _ _
        have h3 : max 1 (max (Real.log (Cdec * A.commonBound)) (Real.log (Crat * A.commonBound))) ≤
            max Uerr2 (max 1 (max (Real.log (Cdec * A.commonBound))
              (Real.log (Crat * A.commonBound)))) := le_max_right _ _
        have h4 : max Uerr2 (max 1 (max (Real.log (Cdec * A.commonBound))
              (Real.log (Crat * A.commonBound)))) ≤
            max (Uerr + 1 / 64) (max Uerr2 (max 1 (max (Real.log (Cdec * A.commonBound))
              (Real.log (Crat * A.commonBound))))) := le_max_right _ _
        dsimp only [Rfloor]
        exact ((h1.trans h2).trans h3).trans h4
      linarith
    have hfloorRat : Real.log (Crat * A.commonBound) ≤ u := by
      have hle : Real.log (Crat * A.commonBound) ≤ Rfloor := by
        have h1 : Real.log (Crat * A.commonBound) ≤
            max (Real.log (Cdec * A.commonBound)) (Real.log (Crat * A.commonBound)) :=
          le_max_right _ _
        have h2 : max (Real.log (Cdec * A.commonBound)) (Real.log (Crat * A.commonBound)) ≤
            max 1 (max (Real.log (Cdec * A.commonBound)) (Real.log (Crat * A.commonBound))) :=
          le_max_right _ _
        have h3 : max 1 (max (Real.log (Cdec * A.commonBound)) (Real.log (Crat * A.commonBound))) ≤
            max Uerr2 (max 1 (max (Real.log (Cdec * A.commonBound))
              (Real.log (Crat * A.commonBound)))) := le_max_right _ _
        have h4 : max Uerr2 (max 1 (max (Real.log (Cdec * A.commonBound))
              (Real.log (Crat * A.commonBound)))) ≤
            max (Uerr + 1 / 64) (max Uerr2 (max 1 (max (Real.log (Cdec * A.commonBound))
              (Real.log (Crat * A.commonBound))))) := le_max_right _ _
        dsimp only [Rfloor]
        exact ((h1.trans h2).trans h3).trans h4
      linarith
    have hdefectSmallDisk : 2 ^ 6 * (|Q.sideWeight| + 1) * (m + 1) *
        (Kd * Real.exp (-(u - 1 / 64))) ≤
        Real.exp ((A.test i).path.referenceLog p u) * (A.test i).path.rate p u := by
      have hmain := exp_neg_mul_le_exp_sub_one_mul hCratPos hcommonPos
        (by linarith : (1 : ℝ) ≤ (A.test i).path.referenceLog p u)
        (hrateGeC p) hfloorRat
      have hEq : 2 ^ 6 * (|Q.sideWeight| + 1) * (m + 1) *
          (Kd * Real.exp (-(u - 1 / 64))) = (1 / 8) * (Crat * Real.exp (-u)) := by
        have hexp : Real.exp (-(u - 1 / 64)) = Real.exp (1 / 64) * Real.exp (-u) := by
          rw [← Real.exp_add]
          congr 1
          ring
        dsimp only [Crat]
        rw [hexp]
        ring
      rw [hEq]
      have hle : Real.exp ((A.test i).path.referenceLog p u - 1) ≤
          Real.exp ((A.test i).path.referenceLog p u) :=
        Real.exp_le_exp.mpr (by linarith)
      have hratePos' : 0 < (A.test i).path.rate p u := hratePos
      calc (1 / 8) * (Crat * Real.exp (-u)) ≤
            (1 / 8) * (Real.exp ((A.test i).path.referenceLog p u - 1) *
              (A.test i).path.rate p u) := by gcongr
        _ ≤ Real.exp ((A.test i).path.referenceLog p u) * (A.test i).path.rate p u := by
            have hnn : 0 ≤ Real.exp ((A.test i).path.referenceLog p u - 1) *
                (A.test i).path.rate p u := by positivity
            nlinarith
    let S : ℝ := Real.exp ((A.test i).path.referenceLog p u + 1) * (A.test i).path.rate p u
    let ρ : ℝ := β / (4 * S)
    have hSpos : 0 < S := by
      dsimp only [S]
      positivity
    have hdisk : ∀ t : ℝ, t ∈ Icc (((A.test i).geometry.room sign p).good u) v →
        0 < β ∧ closedBall (atHeight sign u t) ρ ⊆
          coupledDomain (rootClippedGeometry (A.test i).geometry) sign p ∩
            coupledInterior (A.test i).geometry sign p p ∩ {z : ℂ | ub < z.re} := by
      intro t ht
      exact nonfinal_slice_closedBall_subset Q hu herrNear hrate2eps hspeed64 hlog18
        (fun r hr => by simpa only [G0] using hgap r hr) hscaleLarge
        hdefectDisk hdefectSmallDisk hv ht hβle2 herr16
    have hβpos : 0 < β :=
      (hdisk (((A.test i).geometry.room sign p).good u) ⟨le_rfl, hv.1.le⟩).1
    have hρpos : 0 < ρ := by
      dsimp only [ρ]
      have : 0 < 4 * S := by positivity
      positivity
    have hS4 : 64 ≤ S := by
      dsimp only [S]
      have h1 : (1 : ℝ) ≤ Real.exp ((A.test i).path.referenceLog p u + 1) :=
        Real.one_le_exp (by linarith)
      nlinarith
    have hρsmall : ρ ≤ 1 / 64 := by
      dsimp only [ρ]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * S)]
      nlinarith
    have hdefectSlice : ∀ t : ℝ, t ∈ Icc (((A.test i).geometry.room sign p).good u) v →
        ∀ r : Fin m, p ≤ r → ∀ w ∈ closedBall (atHeight sign u t) ρ,
          ‖pathDefect (fullCoupledRate G i r) w‖ ≤ Kd * Real.exp (-(u - 1 / 64)) := by
      intro t ht r hr w hw
      have hwmem := (hdisk t ht).2 hw
      have hd : ‖w - atHeight sign u t‖ ≤ ρ := mem_closedBall_iff_norm.mp hw
      have hre : |w.re - u| ≤ ‖w - atHeight sign u t‖ := by
        have h := Complex.abs_re_le_norm (w - atHeight sign u t)
        simpa [atHeight_re] using h
      exact hdefectFull r hr w (by linarith) hwmem.1.1
    have hdefectSmallSlice : ∀ t : ℝ, t ∈ Icc (((A.test i).geometry.room sign p).good u) v →
        ∀ r : Fin m, p ≤ r →
          1024 * (Kd * Real.exp (-(u - 1 / 64))) ≤
            ‖((A.test i).geometry.determination sign p).scale r (atHeight sign u t)‖ *
              (A.test i).path.rate r u := by
      intro t ht r hr
      have hmain := exp_neg_mul_le_exp_sub_one_mul hCdecPos hcommonPos
        (by
          have hlog1 : (1 : ℝ) < (A.test i).path.referenceLog r u :=
            (A.test i).geometry.reference_positive sign p r u hroomStart
          linarith)
        (hrateGeC r) hfloorDec
      have hEq : 1024 * (Kd * Real.exp (-(u - 1 / 64))) = Cdec * Real.exp (-u) := by
        have hexp : Real.exp (-(u - 1 / 64)) = Real.exp (1 / 64) * Real.exp (-u) := by
          rw [← Real.exp_add]
          congr 1
          ring
        dsimp only [Cdec]
        rw [hexp]
        ring
      have htmem : atHeight sign u t ∈ ((A.test i).geometry.room sign p).domain := by
        refine (atHeight_mem_band_iff _ _ _).mpr ⟨hroomStart, ?_, ?_⟩
        · have hord := ((A.test i).geometry.room sign p).ordered u hroomStart
          have hcol := ((A.test i).geometry.room sign p).collar_positive u hroomStart
          linarith [hord.1, ht.1]
        · have hord := ((A.test i).geometry.room sign p).ordered u hroomStart
          have hside := ((A.test i).geometry.room sign p).side_positive u hroomStart
          linarith [hord.2.2, ht.2, hv.2]
      have hscale : Real.exp ((A.test i).path.referenceLog r u - 1) ≤
          ‖((A.test i).geometry.determination sign p).scale r (atHeight sign u t)‖ := by
        rw [BandDetermination.scale, Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        have h := (abs_le.mp ((A.test i).geometry.angular_real sign p r (atHeight sign u t)
          hr htmem)).1
        rw [atHeight_re] at h
        linarith
      rw [hEq]
      have hratePos' : 0 < (A.test i).path.rate r u := by
        have h1 : (0 : ℝ) < 1 / A.commonBound := by positivity
        linarith [hrateGeC r]
      calc Cdec * Real.exp (-u) ≤
            Real.exp ((A.test i).path.referenceLog r u - 1) * (A.test i).path.rate r u := hmain
        _ ≤ ‖((A.test i).geometry.determination sign p).scale r (atHeight sign u t)‖ *
              (A.test i).path.rate r u := by gcongr
    have hballError : ∀ t : ℝ, t ∈ Icc (((A.test i).geometry.room sign p).good u) v →
        ∀ w ∈ closedBall (atHeight sign u t) ρ,
          (A.test i).geometry.error.value w.re ≤ 1 / 1024 := by
      intro t ht w hw
      have hd : ‖w - atHeight sign u t‖ ≤ ρ := mem_closedBall_iff_norm.mp hw
      have hre : |w.re - u| ≤ ‖w - atHeight sign u t‖ := by
        have h := Complex.abs_re_le_norm (w - atHeight sign u t)
        simpa [atHeight_re] using h
      exact herrNear w.re (by linarith)
    have hradius : ∀ t : ℝ, t ∈ Icc (((A.test i).geometry.room sign p).good u) v →
        ∀ r : Fin m, p ≤ r → 1024 * ρ * (A.test i).path.rate r u ≤ 1 := by
      intro t ht r hr
      have hratele : (A.test i).path.rate r u ≤ (A.test i).path.rate p u := by
        rcases eq_or_lt_of_le hr with h | h
        · rw [h]
        · exact ((A.test i).geometry.real_rate_order sign p p r u hroomStart h).le
      dsimp only [ρ]
      have h4S : (0 : ℝ) < 4 * S := by positivity
      rw [show (1024 : ℝ) * (β / (4 * S)) * (A.test i).path.rate r u =
          256 * β * (A.test i).path.rate r u / S by field_simp; ring]
      have hSexp : S = Real.exp ((A.test i).path.referenceLog p u + 1) *
          (A.test i).path.rate p u := rfl
      have hexp19 : (512 : ℝ) ≤ Real.exp 19 := by
        have h := Real.pow_div_factorial_le_exp 19 (by norm_num : (0 : ℝ) ≤ 19) 3
        have h3 : ((3).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
        rw [h3] at h
        norm_num at h
        linarith
      have hexpGe : (512 : ℝ) ≤ Real.exp ((A.test i).path.referenceLog p u + 1) := by
        have h1 : (19 : ℝ) ≤ (A.test i).path.referenceLog p u + 1 := by linarith
        exact hexp19.trans (Real.exp_le_exp.mpr h1)
      have hexpPos' : (0 : ℝ) < Real.exp ((A.test i).path.referenceLog p u + 1) := Real.exp_pos _
      have hratePos' : 0 < (A.test i).path.rate p u := hratePos
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < S), hSexp]
      nlinarith [hexpGe, hratele, hβle2, hratePos]
    have hratio : ∀ t : ℝ, t ∈ Icc (((A.test i).geometry.room sign p).good u) v →
        2 ^ 6 * (|Q.sideWeight| + 1) * (m + 1) *
          ((8 * β / nonfinalBiasDomination Q) / ρ + 4 * (Kd * Real.exp (-(u - 1 / 64)))) ≤
          Real.exp ((A.test i).path.referenceLog p u - 1) * (A.test i).path.rate p u := by
      intro t ht
      have hdiv : 8 * β / nonfinalBiasDomination Q / ρ =
          32 * S / nonfinalBiasDomination Q := by
        dsimp only [ρ]
        field_simp
        ring
      have hSexp : S = Real.exp ((A.test i).path.referenceLog p u - 1) *
          (A.test i).path.rate p u * Real.exp 2 := by
        dsimp only [S]
        rw [show (A.test i).path.referenceLog p u + 1 =
          ((A.test i).path.referenceLog p u - 1) + 2 by ring, Real.exp_add]
        ring
      have hexp1le3 : Real.exp 1 ≤ 3 := by
        have h := Real.exp_bound' (x := 1) (by norm_num) (by norm_num) (n := 3) (by norm_num)
        norm_num at h
        linarith
      have hexp2le : Real.exp 2 ≤ 16 := by
        have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]
          norm_num
        rw [hsq]
        nlinarith [hexp1le3, Real.exp_pos 1]
      have hDval : nonfinalBiasDomination Q = 2 ^ 16 * (|Q.sideWeight| + 1) * (m + 1) := rfl
      have hterm1 : 2 ^ 6 * (|Q.sideWeight| + 1) * (m + 1) *
          (32 * S / nonfinalBiasDomination Q) ≤
          Real.exp ((A.test i).path.referenceLog p u - 1) * (A.test i).path.rate p u / 2 := by
        have hcoef : 2 ^ 6 * (|Q.sideWeight| + 1) * (m + 1) *
            (32 * S / nonfinalBiasDomination Q) = S / 32 := by
          rw [hDval]
          have hne1 : (|Q.sideWeight| + 1) ≠ 0 := by positivity
          have hne2 : ((m : ℝ) + 1) ≠ 0 := by positivity
          field_simp
          ring
        rw [hcoef, hSexp]
        have hTnn : 0 ≤ Real.exp ((A.test i).path.referenceLog p u - 1) *
            (A.test i).path.rate p u := by positivity
        nlinarith [hexp2le]
      have hterm2 : 2 ^ 6 * (|Q.sideWeight| + 1) * (m + 1) *
          (4 * (Kd * Real.exp (-(u - 1 / 64)))) ≤
          Real.exp ((A.test i).path.referenceLog p u - 1) * (A.test i).path.rate p u / 2 := by
        have hmain := exp_neg_mul_le_exp_sub_one_mul hCratPos hcommonPos
          (by linarith : (1 : ℝ) ≤ (A.test i).path.referenceLog p u) (hrateGeC p) hfloorRat
        have hexp : Real.exp (-(u - 1 / 64)) = Real.exp (1 / 64) * Real.exp (-u) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have hEq : 2 ^ 6 * (|Q.sideWeight| + 1) * (m + 1) *
            (4 * (Kd * Real.exp (-(u - 1 / 64)))) = (1 / 2) * (Crat * Real.exp (-u)) := by
          dsimp only [Crat]
          rw [hexp]
          ring
        rw [hEq]
        linarith
      rw [hdiv]
      calc 2 ^ 6 * (|Q.sideWeight| + 1) * (m + 1) *
            (32 * S / nonfinalBiasDomination Q + 4 * (Kd * Real.exp (-(u - 1 / 64))))
          = 2 ^ 6 * (|Q.sideWeight| + 1) * (m + 1) * (32 * S / nonfinalBiasDomination Q) +
            2 ^ 6 * (|Q.sideWeight| + 1) * (m + 1) *
              (4 * (Kd * Real.exp (-(u - 1 / 64)))) := by ring
        _ ≤ Real.exp ((A.test i).path.referenceLog p u - 1) * (A.test i).path.rate p u / 2 +
            Real.exp ((A.test i).path.referenceLog p u - 1) * (A.test i).path.rate p u / 2 :=
            add_le_add hterm1 hterm2
        _ = Real.exp ((A.test i).path.referenceLog p u - 1) * (A.test i).path.rate p u := by ring
    have hclose : ∀ t : ℝ, t ∈ Icc (((A.test i).geometry.room sign p).good u) v →
        ∀ r : Fin m, p ≤ r → ∀ w ∈ sphere (atHeight sign u t) ρ,
          ‖correctedFullCoupledRate G i ub r w - fullCoupledRate G i r w‖ ≤
            8 * β / nonfinalBiasDomination Q := by
      intro t ht r hr w hw
      have hwball : w ∈ closedBall (atHeight sign u t) ρ := sphere_subset_closedBall hw
      have hwmem := (hdisk t ht).2 hwball
      have hdomw := hdominate i ub hub hanchor (fun w hw => hbaseOf w hw) w
        ⟨⟨sign, hwmem.1.1⟩, hwmem.2⟩
      have hwt : ‖w - (u : ℂ)‖ ≤ 1 / 4 := by
        have hd : ‖w - atHeight sign u t‖ = ρ := mem_sphere_iff_norm.mp hw
        have h1 : ‖atHeight sign u t - (u : ℂ)‖ = |t| := norm_atHeight_sub_real sign u t
        calc ‖w - (u : ℂ)‖ ≤ ‖w - atHeight sign u t‖ + ‖atHeight sign u t - (u : ℂ)‖ := by
              have h := dist_triangle w (atHeight sign u t) (u : ℂ)
              simpa [dist_eq_norm] using h
          _ = ρ + |t| := by rw [hd, h1]
          _ ≤ 1 / 64 + 1 / 8 := by linarith [hρsmall, ht_abs t ht]
          _ ≤ 1 / 4 := by norm_num
      have hbiasw : (bias w).re ≤ 8 * β := hbiasBound w hwt
      have hsingle : ‖correctedFullCoupledRate G i ub r w - fullCoupledRate G i r w‖ ≤
          ∑ x ∈ Finset.univ.filter (p ≤ ·),
            ‖correctedFullCoupledRate G i ub x w - fullCoupledRate G i x w‖ :=
        Finset.single_le_sum
          (f := fun x => ‖correctedFullCoupledRate G i ub x w - fullCoupledRate G i x w‖)
          (fun x _ => norm_nonneg _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
      have hsum : (∑ r ∈ Finset.univ.filter (p ≤ ·),
            ‖correctedFullCoupledRate G i ub r w - fullCoupledRate G i r w‖) ≤
          8 * β / nonfinalBiasDomination Q := by
        rw [le_div_iff₀ hDpos]
        have herrnn : 0 ≤ (A.test i).geometry.error.value w.re :=
          (A.test i).geometry.error.nonnegative w.re
        have hstep : nonfinalBiasDomination Q *
              (∑ r ∈ Finset.univ.filter (p ≤ ·),
                ‖correctedFullCoupledRate G i ub r w - fullCoupledRate G i r w‖) ≤
            nonfinalBiasDomination Q *
              ((A.test i).geometry.error.value w.re +
                ∑ r ∈ Finset.univ.filter (p ≤ ·),
                  ‖correctedFullCoupledRate G i ub r w - fullCoupledRate G i r w‖) := by
          have hDle : 0 ≤ nonfinalBiasDomination Q := hDpos.le
          have hnn : 0 ≤ ∑ r ∈ Finset.univ.filter (p ≤ ·),
              ‖correctedFullCoupledRate G i ub r w - fullCoupledRate G i r w‖ :=
            Finset.sum_nonneg (fun r _ => norm_nonneg _)
          nlinarith
        linarith
      linarith
    have hslice : ∀ t : ℝ, t ∈ Icc (((A.test i).geometry.room sign p).good u) v →
        ∃ X : ℂ, HasDerivAt
            (fun s : ℝ => (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower (atHeight sign u s)).re)
            (-lateralSign sign * X.im) t ∧
          0 < lateralSign sign * X.im ∧
          ‖X‖ ≤ 2 * Real.exp ((A.test i).path.referenceLog p u + 1) *
            (A.test i).path.rate p u := by
      intro t ht
      exact nonfinal_inwardBarrier_slice_derivative Q hfloor hbiasAnalytic hbiasSmall
        (by linarith : cutFloor + 1 / 2 ≤ u) herrU16 hrate2eps hspeed64 hlog18
        (fun r hr => by simpa only [G0] using hgap r hr)
        ht.1 (lt_of_le_of_lt ht.2 hv.2)
        hscaleAn hlogAn hident hlogLow hρpos (hdisk t ht).2 (hclose t ht)
        (hdefectSlice t ht) (hballError t ht) (hradius t ht)
        (hdefectSmallSlice t ht) (hratio t ht)
    refine ⟨?_, ?_⟩
    · obtain ⟨X, hX, hpos, -⟩ := hslice v ⟨hv.1.le, le_rfl⟩
      exact ⟨_, by nlinarith, hX⟩
    · intro t ht
      obtain ⟨X, hX, -, hnorm⟩ := hslice t ht
      refine ⟨by rw [hX.deriv]; exact hX, ?_⟩
      rw [hX.deriv, Real.norm_eq_abs]
      have habs : |-lateralSign sign * X.im| ≤ ‖X‖ := by
        rw [abs_mul, abs_neg]
        have hs : |lateralSign sign| = 1 := by cases sign <;> simp [lateralSign]
        rw [hs, one_mul]
        exact Complex.abs_im_le_norm X
      linarith

/-- At a positive nonfinal retained index the corrected later rates and lifted
logarithms, with positive proxy sides of the full barrier
`Z_p - w ∑_{l>p} Z_l - Z_p / L_p^σ`, form a holomorphic proxy family.
Source: 03-separation.tex:321–433, 1376–1379. -/
theorem exists_nonfinal_coupled_proxy_family (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (S : CoupledSourceEnvelope G)
    (hnonfinal : p.val + 1 < m) (hpos : 0 < p.val) : Nonempty (CoupledProxyFamily G) := by
  obtain ⟨base, error, rawError, bias, cutFloor, D, hfloor, hD, hQ, hnumeric,
      hbiasAnalytic, _, hbiasSmall, hbiasSector, hdominate, hcorrection⟩ :=
    exists_inward_coupled_corrections_with_outer_band_control_dominated G Q
  obtain ⟨derivativeFar, M, hM, hbase, hvertical⟩ :=
    exists_nonfinal_inwardBiasedCoupledBarrier_vertical_deriv_control G Q S hnonfinal
      base bias cutFloor hfloor hbiasAnalytic hbiasSector hbiasSmall hdominate error
      (fun i ub hub hanchor hready => by
        obtain ⟨_, hscale, hlog, hidentity, _, hlogError, hlogLower, _⟩ :=
          hcorrection i ub hub hanchor hready
        exact ⟨hscale, hlog p (Or.inl le_rfl), fun z hz => hidentity p z le_rfl hz,
          fun z hz => hlogError p z (Or.inl le_rfl) hz, hlogLower⟩)
  exact exists_coupled_proxy_family_of_vertical_barrier_deriv_margin G Q hpos base error
    rawError bias cutFloor D M hfloor hD hM hQ hnumeric hcorrection derivativeFar hbase hvertical

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_nonfinal_coupled_proxy_family
