import Mathlib.Analysis.Real.Pi.Bounds
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.LaterScaleSpeeds
import Hilbert16.Separation.AngularClosure
import Hilbert16.Separation.BarrierDerivative
import Hilbert16.Separation.BiasCorrections
import Hilbert16.Separation.CompatibleRates
import Hilbert16.Separation.FreeBias
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InwardBias
import Hilbert16.Separation.OuterPhase
import Hilbert16.Separation.OuterZeros
import Hilbert16.Separation.ProxyCorrections
import Hilbert16.Separation.RootNarrowing
import Hilbert16.Separation.SmallestLog
import Hilbert16.Separation.TerminalBarrier
/-!
The actual final retained barrier decreases strictly along every outer
vertical interval after quantitative logarithmic and speed floors.
Its derivative is controlled in the original extra room, and the bias
uses fixed disks in its half-plane. Source: §3, lines 413–433.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The terminal inward barrier agrees with the actual corrected barrier
at every admitted pure outer point, not only as a boundary germ. -/
theorem terminalInwardBarrier_eq_on_outer_piece (Q : CoupledQuantitativeControl G)
    {i : ι} {sign : Bool} {ub W K : ℝ} {bias : ℂ → ℂ} {z : ℂ}
    (hpiece : z ∈ coupledInterior (A.test i).geometry sign p p)
    (hclip : z ∈ coupledDomain (rootClippedGeometry (A.test i).geometry) sign p) :
    terminalInwardBarrier G i sign ub W K bias z =
      inwardBiasedCoupledBarrier G i ub bias W K z := by
  have hterminal (r : Fin m) (hr : p ≤ r) :=
    terminalCoupled_eq_on_outer_piece (ub := ub) Q hpiece hclip r hr
  have hsum : ∑ r ∈ Finset.univ.filter (p < ·), terminalCoupledRate G i sign ub r z =
      ∑ r ∈ Finset.univ.filter (p < ·), inwardBiasedCoupledRate G i ub bias r z := by
    apply Finset.sum_congr rfl
    intro r hr
    have hlt := (Finset.mem_filter.mp hr).2
    rw [(hterminal r hlt.le).1]
    simp only [inwardBiasedCoupledRate, ite_eq_right (ne_of_gt hlt)]
  unfold terminalInwardBarrier inwardBiasedCoupledBarrier
  rw [hsum, (hterminal p le_rfl).1, (hterminal p le_rfl).2]
  simp only [inwardBiasedCoupledRate, inwardBiasedCoupledLogarithm, ite_true, scalePowerBarrier]
  ring

/-- At the final retained index, the signed vertical derivative of the
actual terminal real barrier is strictly negative throughout the outer
part of its original room, including the extra room beyond its side. -/
theorem hasDerivAt_re_terminalInwardBarrier_smallest_neg (Q : CoupledQuantitativeControl G)
    {i : ι} (hp : p = (A.test i).path.smallestNode) {sign : Bool}
    {ub W K u v : ℝ} {bias : ℂ → ℂ} {bias' : ℂ}
    (hu : ((A.test i).geometry.room sign p).start < u)
    (hv : v ∈ Ico (((A.test i).geometry.room sign p).good u)
      (((A.test i).geometry.room sign p).upper u))
    (herror : (A.test i).geometry.error.value u < 1)
    (hreference : 18 ≤ (A.test i).path.referenceLog p u)
    (hrate : 2 * (A.test i).geometry.epsilon p ≤ (A.test i).path.rate p u)
    (hK : 1 ≤ K) (hKupper : K ≤ 4)
    (hbias : HasDerivAt bias bias' (atHeight sign u v))
    (hsmall : ‖bias (atHeight sign u v)‖ ≤ 1) (hderiv : ‖bias'‖ ≤ 2) :
    ∃ d : ℝ, d < 0 ∧ HasDerivAt
      (fun t : ℝ => (terminalInwardBarrier G i sign ub W K bias (atHeight sign u t)).re) d v := by
  let geometry := (A.test i).geometry
  let B := geometry.determination sign p
  let z := atHeight sign u v
  have hgood := (atHeight_mem_band_iff _ _ _).mp
    (good_height_mem_band (geometry.room sign p) hu)
  have hz : z ∈ (geometry.room sign p).domain :=
    (atHeight_mem_band_iff _ _ _).mpr ⟨hu, hgood.2.1.trans_le hv.1, hv.2⟩
  obtain ⟨r, hr⟩ := (A.test i).path.smallest_free
  have hrp : F.freeNode r = p := hr.trans hp.symm
  have hfree := B.free_identity z (geometry.domain_inside sign p hz) r
  rw [hrp] at hfree
  have hlog : B.logarithm p z = Complex.exp z := hfree.trans
    (smallest_freeLog_eq_exp_on_band geometry hr sign p hz)
  have hscale : B.scale p z = Complex.exp (Complex.exp z) := by
    rw [BandDetermination.scale, hlog]
  have hfloor : 17 ≤ (Complex.exp z).re := by
    have h := (abs_le.mp (geometry.angular_real sign p p z le_rfl hz)).1
    rw [hlog, atHeight_re] at h
    linarith
  have hphase := signedPhase_mem_first_quadrant_of_ge_good geometry hu hv herror
  change 0 < lateralSign sign * (B.logarithm p z).im ∧
    lateralSign sign * (B.logarithm p z).im < Real.pi / 2 at hphase
  rw [hlog] at hphase
  have hphaseBound : |(Complex.exp z).im| ≤ 2 := by
    have h : |lateralSign sign * (Complex.exp z).im| ≤ 2 := by
      rw [abs_of_pos hphase.1]
      linarith [Real.pi_lt_four]
    cases sign <;> simpa only [lateralSign, Bool.false_eq_true, ↓reduceIte, one_mul,
      neg_one_mul, abs_neg] using h
  have hreal := (scale_re_pos_on_band geometry le_rfl hz).le
  have himag := signed_scale_im_ge_half_norm_of_ge_good geometry hu hv herror hrate
  change 0 ≤ (B.scale p z).re at hreal
  change ‖B.scale p z‖ / 2 ≤ lateralSign sign * (B.scale p z).im at himag
  rw [hscale] at hreal himag
  have hsign := signed_im_biased_power_derivative_pos sign hK hKupper hfloor
    hphase.1.le hphaseBound hreal himag hsmall hderiv
  have hd := hasDerivAt_terminalInwardBarrier_smallest (ub := ub) (W := W) (K := K) Q hp hz hbias
    (by linarith : 3 ≤ (Complex.exp z).re) hsmall
  have hvd := hasDerivAt_re_atHeight sign u v hd
  refine ⟨_, ?_, hvd⟩
  change 0 < lateralSign sign *
    (((Complex.exp (Complex.exp z) * Complex.exp z - bias') *
      (1 - inverseLogPower K (subtractiveLogLift (Complex.exp z) (bias z)) +
        (K : ℂ) * inverseLogPower K (subtractiveLogLift (Complex.exp z) (bias z)) /
          subtractiveLogLift (Complex.exp z) (bias z))).im) at hsign
  nlinarith

/-- A common half-plane bound on the analytic bias turns the final
terminal barrier into a strictly decreasing outer slice. -/
theorem terminalInwardBarrier_smallest_strictAntiOn (Q : CoupledQuantitativeControl G)
    {i : ι} (hp : p = (A.test i).path.smallestNode) {sign : Bool}
    {ub W K u cutFloor : ℝ} {bias : ℂ → ℂ}
    (hfloor : 0 ≤ cutFloor)
    (hbias : AnalyticOnNhd ℂ bias {z : ℂ | -1 < z.re})
    (hbounded : ∀ z : ℂ, cutFloor ≤ z.re → ‖bias z‖ ≤ 1)
    (hu : ((A.test i).geometry.room sign p).start < u) (hlate : cutFloor + 1 ≤ u)
    (herror : (A.test i).geometry.error.value u < 1)
    (hreference : 18 ≤ (A.test i).path.referenceLog p u)
    (hrate : 2 * (A.test i).geometry.epsilon p ≤ (A.test i).path.rate p u)
    (hK : 1 ≤ K) (hKupper : K ≤ 4) :
    StrictAntiOn
      (fun v : ℝ => (terminalInwardBarrier G i sign ub W K bias (atHeight sign u v)).re)
      (Ioo (((A.test i).geometry.room sign p).good u)
        (((A.test i).geometry.room sign p).side u)) := by
  have hpoint (v : ℝ) (hv : v ∈ Ioo (((A.test i).geometry.room sign p).good u)
      (((A.test i).geometry.room sign p).side u)) :
      ∃ d : ℝ, d < 0 ∧ HasDerivAt
        (fun t : ℝ => (terminalInwardBarrier G i sign ub W K bias (atHeight sign u t)).re) d v := by
    have horder := ((A.test i).geometry.room sign p).ordered u hu
    have hwidth := ((A.test i).geometry.room sign p).side_positive u hu
    have hlatez : cutFloor + 1 ≤ (atHeight sign u v).re := by
      simpa only [atHeight_re] using hlate
    have hz : atHeight sign u v ∈ {z : ℂ | -1 < z.re} := by
      simp only [mem_ofPred_eq, atHeight_re]
      linarith
    exact hasDerivAt_re_terminalInwardBarrier_smallest_neg Q hp hu
      ⟨hv.1.le, by linarith [hv.2]⟩ herror hreference hrate hK hKupper
      (hbias _ hz).differentiableAt.hasDerivAt
      (hbounded _ (by rw [atHeight_re]; linarith))
      (norm_deriv_bias_le_two hfloor hbias hbounded hlatez)
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · intro v hv
    obtain ⟨d, _, hd⟩ := hpoint v hv
    exact hd.continuousAt.continuousWithinAt
  · intro v hv
    obtain ⟨d, hdneg, hd⟩ := hpoint v (interior_subset hv)
    rwa [hd.deriv]

/-- The same strict decrease holds for the actual corrected barrier
throughout the admitted outer interval at the final retained level. -/
theorem inwardBiasedCoupledBarrier_smallest_strictAntiOn (Q : CoupledQuantitativeControl G)
    {i : ι} (hp : p = (A.test i).path.smallestNode) {sign : Bool}
    {ub W K u cutFloor : ℝ} {bias : ℂ → ℂ}
    (hfloor : 0 ≤ cutFloor)
    (hbias : AnalyticOnNhd ℂ bias {z : ℂ | -1 < z.re})
    (hbounded : ∀ z : ℂ, cutFloor ≤ z.re → ‖bias z‖ ≤ 1)
    (hu : ((A.test i).geometry.room sign p).start < u) (hlate : cutFloor + 1 ≤ u)
    (herror : (A.test i).geometry.error.value u < 1)
    (hreference : 18 ≤ (A.test i).path.referenceLog p u)
    (hrate : 2 * (A.test i).geometry.epsilon p ≤ (A.test i).path.rate p u)
    (hK : 1 ≤ K) (hKupper : K ≤ 4) :
    StrictAntiOn
      (fun v : ℝ => (inwardBiasedCoupledBarrier G i ub bias W K (atHeight sign u v)).re)
      (Ioo (((A.test i).geometry.room sign p).good u)
        (((A.test i).geometry.room sign p).side u)) := by
  have hanti := terminalInwardBarrier_smallest_strictAntiOn (ub := ub) (W := W)
    Q hp hfloor hbias hbounded hu hlate herror hreference hrate hK hKupper
  have heq (v : ℝ) (hv : v ∈ Ioo (((A.test i).geometry.room sign p).good u)
      (((A.test i).geometry.room sign p).side u)) :
      terminalInwardBarrier G i sign ub W K bias (atHeight sign u v) =
        inwardBiasedCoupledBarrier G i ub bias W K (atHeight sign u v) := by
    have hcommon : (A.test i).geometry.commonStart < u := by
      rwa [(A.test i).geometry.common_start] at hu
    have horder := ((A.test i).geometry.room sign p).ordered u hu
    have hwidth := ((A.test i).geometry.room sign p).side_positive u hu
    apply terminalInwardBarrier_eq_on_outer_piece Q
      (height_mem_outer_interior_of_ge_good (A.test i).geometry sign p
        hcommon hv.1.le (by linarith [hv.2]))
    apply mem_rootClipped_coupledDomain_of_nonneg_below_outer_side
      (A.test i).geometry sign p (by simpa only [atHeight_re] using hcommon)
    · rw [signedHeight_atHeight]
      have := ((A.test i).geometry.room sign p).collar_small u hu
      linarith [hv.1, this.1]
    · simpa only [signedHeight_atHeight, atHeight_re] using hv.2
  intro a ha b hb hab
  dsimp only
  rw [← heq a ha, ← heq b hb]
  exact hanti ha hb hab

end Hilbert16.Separation

#print axioms Hilbert16.Separation.terminalInwardBarrier_eq_on_outer_piece
#print axioms Hilbert16.Separation.hasDerivAt_re_terminalInwardBarrier_smallest_neg
#print axioms Hilbert16.Separation.terminalInwardBarrier_smallest_strictAntiOn
#print axioms Hilbert16.Separation.inwardBiasedCoupledBarrier_smallest_strictAntiOn
