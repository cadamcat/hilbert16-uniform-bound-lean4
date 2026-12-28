import Mathlib.Analysis.Complex.Exponential
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.LaterScaleSpeeds
import Hilbert16.Separation.BandComparisons
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RawLogarithms
import Hilbert16.Separation.RootNarrowing
/-!
The exponential of an interpolated logarithm is relatively close to the
interpolation of its exponentials. Selected join precision makes this
relative discrepancy uniformly small for the actual retained rates,
as used in the lifted logarithm construction of §3, lines 413–422.
-/

open Set Hilbert16.Blueprint

namespace Hilbert16.Separation

/-- The relative discrepancy of the two exponential interpolations is
controlled by the logarithm gap, independently of the exponential size. -/
theorem norm_exp_interpolation_ratio_sub_one_le (a b : ℂ) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hgap : ‖b - a‖ ≤ 1) :
    ‖((1 - (θ : ℂ)) * Complex.exp a + (θ : ℂ) * Complex.exp b) /
      Complex.exp ((1 - (θ : ℂ)) * a + (θ : ℂ) * b) - 1‖ ≤ 2 * ‖b - a‖ := by
  have ht : ‖(θ : ℂ)‖ = θ := Complex.norm_of_nonneg hθ.1
  have hc : ‖(1 : ℂ) - (θ : ℂ)‖ = 1 - θ := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_one] using
      Complex.norm_of_nonneg (show 0 ≤ 1 - θ by linarith [hθ.2])
  have hleft : ‖-(θ : ℂ) * (b - a)‖ ≤ ‖b - a‖ := by
    rw [norm_mul, norm_neg, ht]
    exact mul_le_of_le_one_left (norm_nonneg _) hθ.2
  have hright : ‖((1 : ℂ) - (θ : ℂ)) * (b - a)‖ ≤ ‖b - a‖ := by
    rw [norm_mul, hc]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hθ.1])
  have hleftExp : ‖Complex.exp (-(θ : ℂ) * (b - a)) - 1‖ ≤ 2 * ‖b - a‖ :=
    (Complex.norm_exp_sub_one_le (hleft.trans hgap)).trans
      (mul_le_mul_of_nonneg_left hleft (by norm_num))
  have hrightExp : ‖Complex.exp (((1 : ℂ) - (θ : ℂ)) * (b - a)) - 1‖ ≤ 2 * ‖b - a‖ :=
    (Complex.norm_exp_sub_one_le (hright.trans hgap)).trans
      (mul_le_mul_of_nonneg_left hright (by norm_num))
  have ha : Complex.exp a / Complex.exp ((1 - (θ : ℂ)) * a + (θ : ℂ) * b) =
      Complex.exp (-(θ : ℂ) * (b - a)) := by
    rw [← Complex.exp_sub]
    congr 1
    ring
  have hb : Complex.exp b / Complex.exp ((1 - (θ : ℂ)) * a + (θ : ℂ) * b) =
      Complex.exp (((1 : ℂ) - (θ : ℂ)) * (b - a)) := by
    rw [← Complex.exp_sub]
    congr 1
    ring
  have heq : ((1 - (θ : ℂ)) * Complex.exp a + (θ : ℂ) * Complex.exp b) /
        Complex.exp ((1 - (θ : ℂ)) * a + (θ : ℂ) * b) - 1 =
      (1 - (θ : ℂ)) * (Complex.exp (-(θ : ℂ) * (b - a)) - 1) +
        (θ : ℂ) * (Complex.exp (((1 : ℂ) - (θ : ℂ)) * (b - a)) - 1) := by
    calc
      _ = (1 - (θ : ℂ)) * (Complex.exp a /
            Complex.exp ((1 - (θ : ℂ)) * a + (θ : ℂ) * b)) +
          (θ : ℂ) * (Complex.exp b /
            Complex.exp ((1 - (θ : ℂ)) * a + (θ : ℂ) * b)) - 1 := by ring
      _ = _ := by rw [ha, hb]; ring
  rw [heq]
  calc
    _ ≤ ‖(1 - (θ : ℂ)) * (Complex.exp (-(θ : ℂ) * (b - a)) - 1)‖ +
        ‖(θ : ℂ) * (Complex.exp (((1 : ℂ) - (θ : ℂ)) * (b - a)) - 1)‖ := norm_add_le _ _
    _ = (1 - θ) * ‖Complex.exp (-(θ : ℂ) * (b - a)) - 1‖ +
        θ * ‖Complex.exp (((1 : ℂ) - (θ : ℂ)) * (b - a)) - 1‖ := by
      rw [norm_mul, norm_mul, hc, ht]
    _ ≤ (1 - θ) * (2 * ‖b - a‖) + θ * (2 * ‖b - a‖) :=
      add_le_add (mul_le_mul_of_nonneg_left hleftExp (by linarith [hθ.2]))
        (mul_le_mul_of_nonneg_left hrightExp hθ.1)
    _ = _ := by ring

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- One permitted threshold makes every actual adjacent retained or
preceding logarithm gap at most one, with a common exponential envelope. -/
theorem exists_adjacent_logarithm_decay (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 0 < K ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j : Fin m) (hj : j < p) (r : Fin m) z,
        z ∈ ((A.test i).geometry.room sign j).collar → p.val ≤ r.val + 1 →
        far.threshold.Ready (A.test i).path z.re →
        ‖((A.test i).geometry.determination sign j).logarithm r z -
          ((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).logarithm r z‖ ≤
            K * Real.exp (-z.re) ∧
        ‖((A.test i).geometry.determination sign j).logarithm r z -
          ((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).logarithm r z‖ ≤ 1 := by
  obtain ⟨comparison, D, hD, hQ, hcomparison⟩ := exists_adjacent_band_join_estimate G Q
  obtain ⟨damping, hdampingBase, hdamping⟩ := exists_join_damping_threshold G Q comparison hD.le
  let K := 2 * G.bounds.constant
  let far := enlargeCoupledFarThreshold damping K
  have hK : 0 < K := mul_pos (by norm_num) G.bounds.constant_positive
  refine ⟨far, K, hK, fun i u h => hQ i u
    (hdampingBase i u (raiseComparisonThreshold_ready_base h)), ?_⟩
  intro i sign j hj r z hz hpr hready
  have hbase := raiseComparisonThreshold_ready_base hready
  have hcompare := hdampingBase i z.re hbase
  have hstart := (A.test i).geometry.commonStart_lt_of_mem_room hz.1
  have hcost : 0 ≤ (A.test i).path.joinCost j z.re := div_nonneg (Real.exp_pos _).le
    (((A.test i).geometry.rates_positive sign j z.re
      (far.room_ready i z.re hstart hready sign j)).le)
  have hloss : 0 ≤ Q.cutoffLoss.value z.re * (A.test i).path.joinCost j z.re :=
    mul_nonneg (Q.cutoffLoss.nonnegative _) hcost
  have hbound : ‖((A.test i).geometry.determination sign j).logarithm r z -
      ((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).logarithm r z‖ ≤
        K * Real.exp (-z.re) := by
    calc
      _ ≤ G.bounds.constant * Real.exp (D * (A.test i).path.referenceLog p z.re -
          G.bounds.joinPrecision * (A.test i).path.joinCost j z.re) :=
        (hcomparison i sign j hj r z hz hpr hcompare).1
      _ ≤ G.bounds.constant * Real.exp (D * (A.test i).path.referenceLog p z.re -
          G.bounds.joinPrecision * (A.test i).path.joinCost j z.re +
            Q.cutoffLoss.value z.re * (A.test i).path.joinCost j z.re) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_add_of_nonneg_right hloss))
          G.bounds.constant_positive.le
      _ ≤ G.bounds.constant * (2 * Real.exp (-z.re)) :=
        mul_le_mul_of_nonneg_left (hdamping i j z.re hj.le hbase hstart)
          G.bounds.constant_positive.le
      _ = _ := by dsimp only [K]; ring
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons (A.test i).path.smallestNode
  have heval := raiseComparisonThreshold_level hready he
  rw [hexpr] at heval
  change K ≤ (A.test i).path.referenceLog (A.test i).path.smallestNode z.re at heval
  rw [(A.test i).path.smallest_log z.re ((A.test i).geometry.path_start.trans_lt hstart)] at heval
  have hsmall : K * Real.exp (-z.re) ≤ 1 := by
    simpa only [Real.exp_neg, div_eq_mul_inv] using
      (div_le_one (Real.exp_pos z.re)).mpr heval
  exact ⟨hbound, hbound.trans hsmall⟩

/-- The actual retained full rate divided by the exponential of its
actual full raw logarithm tends uniformly to one, including every collar
endpoint, on a common permitted forward threshold. -/
theorem exists_fullCoupledRate_exp_rawLog_ratio_decay (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 0 < K ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i (r : Fin m) z, p ≤ r →
        z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p →
        far.threshold.Ready (A.test i).path z.re →
        ‖fullCoupledRate G i r z / Complex.exp (fullRawLog G i r z) - 1‖ ≤
          K * Real.exp (-z.re) := by
  obtain ⟨far, K, hK, hQ, hgap⟩ := exists_adjacent_logarithm_decay G Q
  refine ⟨far, 2 * K, mul_pos (by norm_num) hK, hQ, ?_⟩
  rintro i r z hpr ⟨sign, hz⟩ hready
  have horiginal := (rootClippedNarrowing (A.test i).geometry p).coupled_subset sign hz
  rcases (G.packet i sign).cover z horiginal with ⟨j, hjp, hpiece⟩ | ⟨j, hj, hcollar⟩
  · have hrate : fullCoupledRate G i r z =
        ((A.test i).geometry.determination sign j).scale r z :=
      (fullCoupledRate_eqOn Q i sign r hpr horiginal).trans
        ((G.packet i sign).closed_rate_local j hjp r z hpr hpiece horiginal).eq_of_nhds
    have hlog : fullRawLog G i r z =
        ((A.test i).geometry.determination sign j).logarithm r z :=
      (fullRawLog_eqOn G i sign r hz).trans
        (rawLateralLog_eventuallyEq_on_closed_piece G hjp hpiece r).eq_of_nhds
    rw [hrate, hlog, BandDetermination.scale, div_self (Complex.exp_ne_zero _), sub_self,
      norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hK.le) (Real.exp_pos _).le
  · have hindex : p.val ≤ r.val + 1 := by change p.val ≤ r.val at hpr; omega
    obtain ⟨hbound, hsmall⟩ := hgap i sign j hj r z hcollar hindex hready
    have hsmall' : ‖((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).logarithm r z -
        ((A.test i).geometry.determination sign j).logarithm r z‖ ≤ 1 := by
      rw [norm_sub_rev]
      exact hsmall
    obtain ⟨θ, hθ, heq⟩ := ((G.packet i sign).joinRule j hj).real_range z hcollar
    have hrate := (fullCoupledRate_eqOn Q i sign r hpr horiginal).trans
      ((G.packet i sign).rate_interpolation j hj r z hpr hcollar horiginal)
    rw [hrate, fullRawLog_on_collar G hj hcollar hz r, ← heq]
    apply (norm_exp_interpolation_ratio_sub_one_le
      (((A.test i).geometry.determination sign j).logarithm r z)
      (((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).logarithm r z)
      hθ hsmall').trans
    rw [norm_sub_rev]
    exact (mul_le_mul_of_nonneg_left hbound (by norm_num)).trans_eq (by ring)

end Hilbert16.Separation

#print axioms Hilbert16.Separation.norm_exp_interpolation_ratio_sub_one_le
#print axioms Hilbert16.Separation.exists_adjacent_logarithm_decay
#print axioms Hilbert16.Separation.exists_fullCoupledRate_exp_rawLog_ratio_decay
