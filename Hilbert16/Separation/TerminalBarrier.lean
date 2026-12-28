import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BiasCorrections
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.CompatibleRates
import Hilbert16.Separation.CoupledRegions
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.DefectCorrection
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InwardBias
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.ProxyCorrections
import Hilbert16.Separation.RateCorrection
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RawLogarithms
import Hilbert16.Separation.RootNarrowing
import Hilbert16.Separation.SourceGeometry
/-!
Continuous terminal representatives use the original outer determination
and the actual area Cauchy corrections. Their barrier estimates hold on
the old side without extending an interior identity to that side.
Source: §3, lines 413–433.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

/-- The selected terminal side lies in the extra room of its own band. -/
theorem side_height_mem_band {sign : Bool} (room : BandRoom sign) {u : ℝ}
    (hu : room.start < u) : atHeight sign u (room.side u) ∈ room.domain := by
  apply (atHeight_mem_band_iff room _ _).mpr
  have horder := room.ordered u hu
  have hc := room.collar_positive u hu
  have hs := room.side_positive u hu
  exact ⟨hu, by linarith, by linarith⟩

/-- The old outer side has a neighborhood in the pure outer piece, even
though the side itself is excluded from the coupled working domain. -/
theorem side_height_mem_outer_interior {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (sign : Bool) (p : Fin m)
    {u : ℝ} (hu : geometry.commonStart < u) :
    atHeight sign u ((geometry.room sign p).side u) ∈ coupledInterior geometry sign p p := by
  have hpstart : (geometry.room sign p).start < u := by rwa [geometry.common_start]
  refine ⟨side_height_mem_band _ hpstart, ?_, fun h => (lt_irrefl p h).elim⟩
  intro hpos
  let prev : Fin m := ⟨p.val - 1, by have := p.isLt; omega⟩
  have hprev : prev < p := by change p.val - 1 < p.val; omega
  have hprevstart : (geometry.room sign prev).start < u := by rwa [geometry.common_start]
  have horder := ((geometry.room sign prev).ordered u hprevstart).2.1
  have hwidth := (geometry.room sign prev).side_positive u hprevstart
  have hsides := side_height_strictMono geometry sign hu hprev
  simp only [atHeight_re, signedHeight_atHeight]
  change (geometry.room sign prev).good u + (geometry.room sign prev).collarWidth u < _
  linarith

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The actual area correction of the full retained rate. -/
noncomputable def fullCoupledRateCorrection (G : CoupledFamily A E p ell)
    (i : ι) (ub : ℝ) (r : Fin m) (z : ℂ) : ℂ :=
  (Complex.I / 2) * areaCauchyTransform
    (zeroExtendedPathDefect
      (fullCoupledDomain (A.test i).geometry p ∩ {w : ℂ | ub < w.re})
      (fullCoupledRate G i r)) z

/-- The original pure outer scale minus its actual full-domain correction
defines the terminal representative, including on the old side. -/
noncomputable def terminalCoupledRate (G : CoupledFamily A E p ell)
    (i : ι) (sign : Bool) (ub : ℝ) (r : Fin m) (z : ℂ) : ℂ :=
  ((A.test i).geometry.determination sign p).scale r z -
    fullCoupledRateCorrection G i ub r z

/-- The compatible terminal lift uses the original outer logarithm. -/
noncomputable def terminalCoupledLogarithm (G : CoupledFamily A E p ell)
    (i : ι) (sign : Bool) (ub : ℝ) (r : Fin m) (z : ℂ) : ℂ :=
  subtractiveLogLift (((A.test i).geometry.determination sign p).logarithm r z)
    (fullCoupledRateCorrection G i ub r z)

/-- The terminal barrier with arbitrary numerical side parameters. -/
noncomputable def terminalCoupledBarrier (G : CoupledFamily A E p ell)
    (i : ι) (sign : Bool) (ub W K : ℝ) (z : ℂ) : ℂ :=
  scalePowerBarrier (terminalCoupledRate G i sign ub p z)
    (terminalCoupledLogarithm G i sign ub p z) K -
      (W : ℂ) * ∑ r ∈ Finset.univ.filter (p < ·), terminalCoupledRate G i sign ub r z

/-- A further inward subtraction from the terminal representative. -/
noncomputable def terminalInwardBarrier (G : CoupledFamily A E p ell)
    (i : ι) (sign : Bool) (ub W K : ℝ) (bias : ℂ → ℂ) (z : ℂ) : ℂ :=
  scalePowerBarrier (terminalCoupledRate G i sign ub p z - bias z)
    (subtractiveLogLift (terminalCoupledLogarithm G i sign ub p z) (bias z)) K -
      (W : ℂ) * ∑ r ∈ Finset.univ.filter (p < ·), terminalCoupledRate G i sign ub r z

/-- On the actual pure outer piece, terminal representatives equal the
corrected full scales and their selected compatible logarithms. -/
theorem terminalCoupled_eq_on_outer_piece (Q : CoupledQuantitativeControl G)
    {i : ι} {sign : Bool} {ub : ℝ} {z : ℂ}
    (hpiece : z ∈ coupledInterior (A.test i).geometry sign p p)
    (hz : z ∈ coupledDomain (rootClippedGeometry (A.test i).geometry) sign p)
    (r : Fin m) (hr : p ≤ r) :
    terminalCoupledRate G i sign ub r z = correctedFullCoupledRate G i ub r z ∧
      terminalCoupledLogarithm G i sign ub r z = correctedCoupledLogarithm G i ub r z := by
  have horiginal := (rootClippedNarrowing (A.test i).geometry p).coupled_subset sign hz
  have hrawRate := (fullCoupledRate_eqOn Q i sign r hr horiginal).trans
    ((G.packet i sign).rate_piece p le_rfl r z hr hpiece horiginal)
  have hrawLog := (fullRawLog_eqOn G i sign r hz).trans
    (rawLateralLog_eventuallyEq_on_closed_piece G le_rfl
      (coupledInterior_subset_closedInterior _ _ _ _ hpiece) r).eq_of_nhds
  have hrate : terminalCoupledRate G i sign ub r z = correctedFullCoupledRate G i ub r z := by
    unfold terminalCoupledRate
    rw [← hrawRate]
    rfl
  refine ⟨hrate, ?_⟩
  rw [correctedCoupledLogarithm, ite_eq_left hr]
  change terminalCoupledLogarithm G i sign ub r z =
    fullRawLog G i r z + Complex.log
      (correctedFullCoupledRate G i ub r z / Complex.exp (fullRawLog G i r z))
  rw [hrawLog, ← hrate]
  dsimp only [terminalCoupledLogarithm, terminalCoupledRate, subtractiveLogLift,
    BandDetermination.scale]
  rw [sub_div, div_self (Complex.exp_ne_zero _)]

/-- The actual corrected functions have the terminal representatives as
their relative germs when approaching the old side from the clipped domain. -/
theorem terminalCoupled_germs_at_side (Q : CoupledQuantitativeControl G)
    (i : ι) (sign : Bool) (ub : ℝ) {u : ℝ}
    (hu : (A.test i).geometry.commonStart < u) :
    ∀ᶠ z in 𝓝[coupledDomain (rootClippedGeometry (A.test i).geometry) sign p]
      (atHeight sign u (((A.test i).geometry.room sign p).side u)),
      ∀ r, p ≤ r →
        terminalCoupledRate G i sign ub r z = correctedFullCoupledRate G i ub r z ∧
        terminalCoupledLogarithm G i sign ub r z = correctedCoupledLogarithm G i ub r z := by
  have hpure := side_height_mem_outer_interior (A.test i).geometry sign p hu
  have hneighborhood := (coupledInterior_isOpen (A.test i).geometry sign p p).mem_nhds hpure
  filter_upwards [mem_nhdsWithin_of_mem_nhds hneighborhood, self_mem_nhdsWithin] with z hz hclip
  exact fun r hr => terminalCoupled_eq_on_outer_piece Q hz hclip r hr

/-- The terminal barrier differs from the original outer barrier by a
fixed finite multiple of the common absolute rate-correction bound. -/
theorem norm_terminalCoupledBarrier_sub_le (G : CoupledFamily A E p ell)
    {i : ι} {sign : Bool} {ub W K δ : ℝ} {z : ℂ}
    (hW : 0 ≤ W) (hK : 2 ≤ K) (hKupper : K ≤ 4) (hδ : 0 ≤ δ) (hδupper : δ ≤ 1)
    (hL : 17 ≤ (((A.test i).geometry.determination sign p).logarithm p z).re)
    (hcorrection : ∀ r, p ≤ r → ‖fullCoupledRateCorrection G i ub r z‖ ≤ δ) :
    ‖terminalCoupledBarrier G i sign ub W K z -
      ((A.test i).geometry.determination sign p).barrier p W K z‖ ≤ (2 + W * m) * δ := by
  let B := (A.test i).geometry.determination sign p
  have hp := norm_scalePowerBarrier_subtractive_sub_le hL hK hKupper
    ((hcorrection p le_rfl).trans hδupper)
  have hsum : ‖∑ r ∈ Finset.univ.filter (p < ·), fullCoupledRateCorrection G i ub r z‖ ≤
      (m : ℝ) * δ := by
    calc
      _ ≤ ∑ r ∈ Finset.univ.filter (p < ·), ‖fullCoupledRateCorrection G i ub r z‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ Finset.univ.filter (p < ·), δ := Finset.sum_le_sum
        (fun r hr => hcorrection r (Finset.mem_filter.mp hr).2.le)
      _ ≤ ∑ _r : Fin m, δ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun _ _ _ => hδ)
      _ = _ := by simp
  have heq : terminalCoupledBarrier G i sign ub W K z - B.barrier p W K z =
      (scalePowerBarrier (B.scale p z - fullCoupledRateCorrection G i ub p z)
        (subtractiveLogLift (B.logarithm p z) (fullCoupledRateCorrection G i ub p z)) K -
          scalePowerBarrier (B.scale p z) (B.logarithm p z) K) +
        (W : ℂ) * ∑ r ∈ Finset.univ.filter (p < ·), fullCoupledRateCorrection G i ub r z := by
    dsimp only [terminalCoupledBarrier, terminalCoupledRate, terminalCoupledLogarithm, B,
      BandDetermination.barrier, scalePowerBarrier]
    rw [Finset.sum_sub_distrib]
    ring
  rw [heq]
  calc
    _ ≤ ‖scalePowerBarrier (B.scale p z - fullCoupledRateCorrection G i ub p z)
        (subtractiveLogLift (B.logarithm p z) (fullCoupledRateCorrection G i ub p z)) K -
          scalePowerBarrier (B.scale p z) (B.logarithm p z) K‖ +
        ‖(W : ℂ) * ∑ r ∈ Finset.univ.filter (p < ·), fullCoupledRateCorrection G i ub r z‖ :=
      norm_add_le _ _
    _ ≤ 2 * δ + W * ((m : ℝ) * δ) := add_le_add
      (hp.trans (mul_le_mul_of_nonneg_left (hcorrection p le_rfl) (by norm_num)))
      (by rw [norm_mul, Complex.norm_of_nonneg hW]; exact mul_le_mul_of_nonneg_left hsum hW)
    _ = _ := by ring

/-- Terminal representatives are continuous and have uniformly controlled
barriers throughout their original outer rooms at ready points. The
lifted logarithm remains far inside the positive half-plane. -/
theorem exists_terminal_coupled_barrier_control (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) :
    ∃ (far : CoupledFarThreshold G) (error : VanishingModulus),
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i ub, 0 ≤ ub → (A.test i).workingAnchor - R.backstep ≤ ub →
        (∀ u, ub ≤ u → far.threshold.Ready (A.test i).path u) →
        ∀ sign z, z ∈ ((A.test i).geometry.room sign p).domain →
          far.threshold.Ready (A.test i).path z.re →
          (∀ r, p ≤ r → ContinuousAt (terminalCoupledRate G i sign ub r) z) ∧
          ContinuousAt (terminalCoupledLogarithm G i sign ub p) z ∧
          ContinuousAt (terminalCoupledBarrier G i sign ub
            (A.test i).geometry.sideWeight (A.test i).geometry.sidePower) z ∧
          Complex.exp (terminalCoupledLogarithm G i sign ub p z) =
            terminalCoupledRate G i sign ub p z ∧
          17 ≤ (terminalCoupledLogarithm G i sign ub p z).re ∧
          ‖terminalCoupledBarrier G i sign ub (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower z -
            ((A.test i).geometry.determination sign p).barrier p
              (A.test i).geometry.sideWeight (A.test i).geometry.sidePower z‖ ≤
            (2 + (A.test i).geometry.sideWeight * m) * error.value z.re ∧
          (terminalCoupledBarrier G i sign ub (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower z).re ≤
            ((A.test i).geometry.sideDefining sign p z).re +
              (A.test i).geometry.error.value z.re +
                (2 + (A.test i).geometry.sideWeight * m) * error.value z.re := by
  obtain ⟨base, _, error, _, hQ, hcorrection⟩ :=
    exists_fullCoupledRate_correction_common_error_on_ready_cuts G Q
  obtain ⟨geometryFar, hbase, hgeometry⟩ :=
    exists_coupled_threshold_error_and_height base zero_lt_one
  obtain ⟨Uerror, herror⟩ := eventually_atTop.mp
    (error.tends_zero.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨far, hheightFar, hfloor⟩ :=
    exists_coupled_threshold_real_floor (enlargeCoupledFarThreshold geometryFar 19) Uerror
  refine ⟨far, error, fun i u h =>
    hQ i u (hbase i u (raiseComparisonThreshold_ready_base (hheightFar i u h))), ?_⟩
  intro i ub hub hanchor hcutReady sign z hz hready
  let B := (A.test i).geometry.determination sign p
  let c := fullCoupledRateCorrection G i ub
  have hpath := path_start_lt_of_band_mem (A.test i).geometry hz
  have hsmallError : error.value z.re ≤ 1 :=
    (herror z.re (hfloor i z.re hpath.le hready).le).le
  have hgeom := (hgeometry i z.re
    (raiseComparisonThreshold_ready_base (hheightFar i z.re hready))
    ((A.test i).geometry.commonStart_lt_of_mem_room hz)).1
  have hL : 18 ≤ (B.logarithm p z).re := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
    have href := raiseComparisonThreshold_level (hheightFar i z.re hready) he
    rw [hexpr] at href
    change 19 ≤ (A.test i).path.referenceLog p z.re at href
    have hraw := (abs_le.mp ((A.test i).geometry.angular_real sign p p z le_rfl hz)).1
    dsimp only [B]
    linarith
  have hC (r : Fin m) (hr : p ≤ r) : Continuous (c r) ∧
      ∀ w, ‖c r w‖ ≤ error.value w.re := by
    obtain ⟨_, _, hcont, _, hbound⟩ := hcorrection i ub hub hanchor
      (fun u hu => hbase i u (raiseComparisonThreshold_ready_base
        (hheightFar i u (hcutReady u hu)))) r hr
    exact ⟨hcont, hbound⟩
  have hCsmall : ‖c p z‖ ≤ 1 := ((hC p le_rfl).2 z).trans hsmallError
  have hrelative : ‖c p z‖ / Real.exp (B.logarithm p z).re ≤ (1 : ℝ) / 2 := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (B.logarithm p z).re]
  obtain ⟨hidentity, hlift, _⟩ := scalePowerBarrier_subtractive_control
    (by linarith : 17 ≤ (B.logarithm p z).re)
    (A.test i).geometry.sidePower_lower (A.test i).geometry.sidePower_upper hCsmall
  have hliftOne : ‖subtractiveLogLift (B.logarithm p z) (c p z) - B.logarithm p z‖ ≤ 1 := by
    apply hlift.trans
    rw [div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (B.logarithm p z).re]
  have hlogLower : 17 ≤ (terminalCoupledLogarithm G i sign ub p z).re := by
    have hreal := (abs_le.mp ((Complex.abs_re_le_norm _).trans hliftOne)).1
    simp only [Complex.sub_re] at hreal
    change 17 ≤ (subtractiveLogLift (B.logarithm p z) (c p z)).re
    linarith
  have hBlog (r : Fin m) : ContinuousAt (B.logarithm r) z :=
    ((B.logarithm_smooth r).continuousOn z ((A.test i).geometry.domain_inside sign p hz)).continuousAt
      (B.domain_open.mem_nhds ((A.test i).geometry.domain_inside sign p hz))
  have hscale (r : Fin m) (hr : p ≤ r) : ContinuousAt (terminalCoupledRate G i sign ub r) z :=
    (hBlog r).cexp.sub (hC r hr).1.continuousAt
  have hlog : ContinuousAt (terminalCoupledLogarithm G i sign ub p) z :=
    continuousAt_subtractiveLogLift (hBlog p) (hC p le_rfl).1.continuousAt hrelative
  have hbarrier : ContinuousAt (terminalCoupledBarrier G i sign ub
      (A.test i).geometry.sideWeight (A.test i).geometry.sidePower) z := by
    have hslit : terminalCoupledLogarithm G i sign ub p z ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
    have hden : ContinuousAt (fun w => Complex.exp
        (((A.test i).geometry.sidePower : ℂ) * Complex.log
          (terminalCoupledLogarithm G i sign ub p w))) z :=
      (continuousAt_const.mul (hlog.clog hslit)).cexp
    exact ((hscale p le_rfl).sub ((hscale p le_rfl).div hden (Complex.exp_ne_zero _))).sub
      (continuousAt_const.mul (tendsto_finsetSum _ fun r hr =>
        hscale r (Finset.mem_filter.mp hr).2.le))
  have hnorm := norm_terminalCoupledBarrier_sub_le G
    (A.test i).geometry.sideWeight_positive.le (A.test i).geometry.sidePower_lower
    (A.test i).geometry.sidePower_upper (error.nonnegative z.re) hsmallError
    (by linarith : 17 ≤ (B.logarithm p z).re) (fun r hr => (hC r hr).2 z)
  refine ⟨hscale, hlog, hbarrier, hidentity, hlogLower, hnorm, ?_⟩
  have htrace := (Complex.re_le_norm _).trans hnorm
  have hgeometryBound := (Complex.abs_re_le_norm _).trans
    ((A.test i).geometry.side_approximation sign p z hz)
  simp only [Complex.sub_re] at htrace hgeometryBound
  have hraw := (abs_le.mp hgeometryBound).1
  linarith

/-- On the actual old side, its zero equation leaves only the absolute
geometric error and the finite correction error in the real trace bound. -/
theorem terminalCoupledBarrier_side_le (G : CoupledFamily A E p ell)
    {i : ι} {sign : Bool} {ub u δ : ℝ}
    (hu : ((A.test i).geometry.room sign p).start < u)
    (hbound : ‖terminalCoupledBarrier G i sign ub (A.test i).geometry.sideWeight
        (A.test i).geometry.sidePower
        (atHeight sign u (((A.test i).geometry.room sign p).side u)) -
      ((A.test i).geometry.determination sign p).barrier p
        (A.test i).geometry.sideWeight (A.test i).geometry.sidePower
        (atHeight sign u (((A.test i).geometry.room sign p).side u))‖ ≤
      (2 + (A.test i).geometry.sideWeight * m) * δ) :
    (terminalCoupledBarrier G i sign ub (A.test i).geometry.sideWeight
      (A.test i).geometry.sidePower
      (atHeight sign u (((A.test i).geometry.room sign p).side u))).re ≤
        (A.test i).geometry.error.value u +
          (2 + (A.test i).geometry.sideWeight * m) * δ := by
  have htrace := (Complex.re_le_norm _).trans hbound
  have hgeometry := (Complex.abs_re_le_norm _).trans
    ((A.test i).geometry.side_approximation sign p _ (side_height_mem_band _ hu))
  have hzero := (A.test i).geometry.side_equation sign p u hu
  simp only [Complex.sub_re, atHeight_re, hzero, zero_sub, abs_neg] at hgeometry htrace
  linarith [(abs_le.mp hgeometry).2]

/-- At an original zero side, a dominated terminal trace becomes strictly
negative after the sector-controlled inward subtraction. -/
theorem terminalInwardBarrier_neg (G : CoupledFamily A E p ell)
    {i : ι} {sign : Bool} {ub W K bound : ℝ} {bias : ℂ → ℂ} {z : ℂ}
    (hidentity : Complex.exp (terminalCoupledLogarithm G i sign ub p z) =
      terminalCoupledRate G i sign ub p z)
    (hL : 17 ≤ (terminalCoupledLogarithm G i sign ub p z).re)
    (hK : 2 ≤ K) (hKupper : K ≤ 4) (hbias : ‖bias z‖ ≤ 1)
    (hsector : ‖bias z‖ ≤ 2 * (bias z).re)
    (htrace : (terminalCoupledBarrier G i sign ub W K z).re ≤ bound)
    (hdominated : bound < (3 / 4 : ℝ) * (bias z).re) :
    (terminalInwardBarrier G i sign ub W K bias z).re < 0 := by
  have h := (scalePowerBarrier_subtractive_decrease hL hK hKupper hbias hsector).2.2.2
  rw [hidentity] at h
  dsimp only [terminalInwardBarrier, terminalCoupledBarrier] at htrace ⊢
  simp only [Complex.sub_re] at htrace ⊢
  linarith

end Hilbert16.Separation

#print axioms Hilbert16.Separation.side_height_mem_band
#print axioms Hilbert16.Separation.side_height_mem_outer_interior
#print axioms Hilbert16.Separation.terminalCoupled_eq_on_outer_piece
#print axioms Hilbert16.Separation.terminalCoupled_germs_at_side
#print axioms Hilbert16.Separation.norm_terminalCoupledBarrier_sub_le
#print axioms Hilbert16.Separation.exists_terminal_coupled_barrier_control
#print axioms Hilbert16.Separation.terminalCoupledBarrier_side_le
#print axioms Hilbert16.Separation.terminalInwardBarrier_neg
