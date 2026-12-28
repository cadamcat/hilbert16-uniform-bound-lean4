import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.TerminalInnerBackgroundClock
import Hilbert16.CleanRoom.Calculus.TerminalInnerComparisonClock
import Hilbert16.CleanRoom.Calculus.TerminalInnerProxiesClock
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CoupledRegions
import Hilbert16.Separation.ExponentialInterpolation
import Hilbert16.Separation.InnerProxyData
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.RateDecay
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RawLogarithms
import Hilbert16.Separation.RootNarrowing
/-! # Outer rate defects and interpolation

The full retained rates have a common decaying defect envelope. The
ratio to the exponential of the raw logarithm keeps the same clock allowance.
Source: `03-separation.tex:91–112,372–433,1335–1427`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

theorem exists_coupled_rate_defect_decay_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G)
    {v : ℝ} (clock : ClockValuesAtMost Q.far.threshold v) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 0 < K ∧ ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (r : Fin m) z, p ≤ r → z ∈ coupledDomain (A.test i).geometry sign p →
        (A.test i).workingAnchor - R.backstep ≤ z.re → far.threshold.Ready (A.test i).path z.re →
        ‖pathDefect ((G.packet i sign).rate r) z‖ ≤ K * Real.exp (-z.re) := by
  obtain ⟨band, K, hK, bandClock, hbase, hband⟩ :=
    exists_inward_band_defect_decay_threshold_at_clockWithin G (Hilbert16.Separation.CoupledQuantitativeControl.innerProxyInputs Q) p clock
  obtain ⟨comparison, D, hD, comparisonClock, _, hcomparison⟩ :=
    exists_adjacent_band_join_estimate_at_clockWithin G (Hilbert16.Separation.CoupledQuantitativeControl.innerProxyInputs Q) p clock
  let combined := combineCoupledFarThreshold band comparison
  obtain ⟨far, farClock, hfar, hdamping⟩ :=
    exists_join_damping_threshold_at_clockWithin G (Hilbert16.Separation.CoupledQuantitativeControl.innerProxyInputs Q) p combined hD.le clock
      (clockValuesAtMost_combine bandClock comparisonClock)
  let total := 2 * K + 4 * G.bounds.constant
  have htotal : 0 < total := by dsimp only [total]; linarith [G.bounds.constant_positive]
  refine ⟨far, total, htotal, farClock, fun i u h => hbase i u (combineCoupledFarThreshold_ready (hfar i u h)).1, ?_⟩
  intro i sign r z hpr hd hanchor hready
  obtain ⟨hbandReady, hcomparisonReady⟩ := combineCoupledFarThreshold_ready (hfar i z.re hready)
  have hQready := hbase i z.re hbandReady
  rcases (G.packet i sign).cover z hd with ⟨j, hjp, hz⟩ | ⟨j, hj, hz⟩
  · rw [coupled_rate_defect_on_closed_interior G hjp hpr hz hd]
    have hcurrent := (hband i sign j p r z hz.1
      (coupledClosedInterior_below_own_side (A.test i).geometry hjp hz hd).le hjp (by omega) hpr hanchor hbandReady).2 hpr
    exact hcurrent.trans (mul_le_mul_of_nonneg_right
      (by dsimp only [total]; linarith [G.bounds.constant_positive]) (Real.exp_pos _).le)
  · have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
    let next : Fin m := ⟨j.val + 1, hjnext⟩
    obtain ⟨hnextBand, hownSide, hnextSide⟩ := collar_inward_next (A.test i).geometry hjnext hz
    have hnextp : next ≤ p := by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj
    have hDa := (hband i sign j p r z hz.1 hownSide.le hj.le (by omega) hpr hanchor hbandReady).2 hpr
    have hDb := (hband i sign next p r z hnextBand hnextSide.le hnextp
      (by omega) hpr hanchor hbandReady).2 hpr
    have hprNat : p.val ≤ r.val + 1 := by change p.val ≤ r.val at hpr; omega
    have hgap := (hcomparison i sign j hj r z hz hprNat hcomparisonReady).2 hpr
    have hcutoff := join_cutoff_defect_le Q hj hz hQready
    have hproduct : ‖((A.test i).geometry.determination sign next).scale r z -
        ((A.test i).geometry.determination sign j).scale r z‖ *
        ‖pathDefect ((G.packet i sign).joinRule j hj).value z‖ ≤
        4 * G.bounds.constant * Real.exp (-z.re) := by
      calc
        _ = ‖((A.test i).geometry.determination sign j).scale r z -
              ((A.test i).geometry.determination sign next).scale r z‖ *
            ‖pathDefect ((G.packet i sign).joinRule j hj).value z‖ := by rw [norm_sub_rev]
        _ ≤ (G.bounds.constant * Real.exp (D * (A.test i).path.referenceLog p z.re -
              G.bounds.joinPrecision * (A.test i).path.joinCost j z.re)) *
            (2 * Real.exp (Q.cutoffLoss.value z.re * (A.test i).path.joinCost j z.re)) :=
          mul_le_mul hgap hcutoff (norm_nonneg _)
            (mul_nonneg G.bounds.constant_positive.le (Real.exp_pos _).le)
        _ = (2 * G.bounds.constant) * Real.exp (D * (A.test i).path.referenceLog p z.re -
              G.bounds.joinPrecision * (A.test i).path.joinCost j z.re +
                Q.cutoffLoss.value z.re * (A.test i).path.joinCost j z.re) := by
          rw [Real.exp_add]
          ring
        _ ≤ (2 * G.bounds.constant) * (2 * Real.exp (-z.re)) :=
          mul_le_mul_of_nonneg_left (hdamping i j z.re hj.le hready
            ((A.test i).geometry.commonStart_lt_of_mem_room hz.1))
            (mul_nonneg (by norm_num) G.bounds.constant_positive.le)
        _ = _ := by ring
    have hχ : DifferentiableAt ℝ ((G.packet i sign).joinRule j hj).value z :=
      (Q.join_cutoff_smooth i sign j hj z hz).differentiableAt (by norm_num)
    have ha := (band_logarithm_differentiableAt (A.test i).geometry hz.1 r).cexp
    have hb := (band_logarithm_differentiableAt (A.test i).geometry hnextBand r).cexp
    obtain ⟨hχ0, hχ1⟩ := join_cutoff_norms G hj hz
    rw [coupled_rate_defect_on_collar Q hj hpr hz hd]
    exact (norm_pathDefect_interpolation_le hχ ha hb hχ0 hχ1 hDa hDb hproduct).trans_eq
      (by dsimp only [total]; ring)


theorem exists_fullCoupledRate_defect_decay_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G)
    {v : ℝ} (clock : ClockValuesAtMost Q.far.threshold v) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 0 < K ∧ ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i (r : Fin m) z, p ≤ r → z ∈ fullCoupledDomain (A.test i).geometry p →
        (A.test i).workingAnchor - R.backstep ≤ z.re →
        far.threshold.Ready (A.test i).path z.re →
        ‖pathDefect (fullCoupledRate G i r) z‖ ≤ K * Real.exp (-z.re) := by
  obtain ⟨far, K, hK, farClock, hbase, hdecay⟩ := exists_coupled_rate_defect_decay_clockWithin G Q clock
  refine ⟨far, K, hK, farClock, hbase, ?_⟩
  intro i r z hpr hz hanchor hready
  obtain ⟨sign, hd⟩ := hz
  unfold pathDefect
  rw [fderiv_fullCoupledRate Q hpr hd]
  exact hdecay i sign r z hpr hd hanchor hready

theorem exists_fullCoupledRate_exp_rawLog_ratio_decay_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G)
    {v : ℝ} (clock : ClockValuesAtMost Q.far.threshold v) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 0 < K ∧ ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i (r : Fin m) z, p ≤ r →
        z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p →
        far.threshold.Ready (A.test i).path z.re →
        ‖fullCoupledRate G i r z / Complex.exp (fullRawLog G i r z) - 1‖ ≤
          K * Real.exp (-z.re) := by
  obtain ⟨far, K, hK, farClock, hQ, hgap⟩ :=
    exists_adjacent_logarithm_decay_at_clockWithin G (Hilbert16.Separation.CoupledQuantitativeControl.innerProxyInputs Q) p clock
  refine ⟨far, 2 * K, mul_pos (by norm_num) hK, farClock, hQ, ?_⟩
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

#print axioms exists_coupled_rate_defect_decay_clockWithin
#print axioms exists_fullCoupledRate_defect_decay_clockWithin
#print axioms exists_fullCoupledRate_exp_rawLog_ratio_decay_clockWithin

end Hilbert16.CleanRoom
