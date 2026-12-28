import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BandComparisons
import Hilbert16.Separation.BandDefectDecay
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CoupledRegions
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.RateDefects
/-!
Uniform decay of the defects of the actual retained coupled rates,
including every selected interpolation collar and both lateral domains.
This supplies the integrable rate-correction source in §3, lines 379–411.
-/

open Set Hilbert16.Blueprint

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- All actual retained lateral rates have one common exponentially decaying
defect envelope on the coupled domain in the forward window, including its collars.
Source: 03-separation.tex:91–112,174–205,379–411. -/
theorem exists_coupled_rate_defect_decay (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 0 < K ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (r : Fin m) z, p ≤ r → z ∈ coupledDomain (A.test i).geometry sign p →
        (A.test i).workingAnchor - R.backstep ≤ z.re → far.threshold.Ready (A.test i).path z.re →
        ‖pathDefect ((G.packet i sign).rate r) z‖ ≤ K * Real.exp (-z.re) := by
  obtain ⟨band, K, hK, hbase, hband⟩ := exists_inward_band_defect_decay_threshold G Q
  obtain ⟨comparison, D, hD, _, hcomparison⟩ := exists_adjacent_band_join_estimate G Q
  let combined := combineCoupledFarThreshold band comparison
  obtain ⟨far, hfar, hdamping⟩ := exists_join_damping_threshold G Q combined hD.le
  let total := 2 * K + 4 * G.bounds.constant
  have htotal : 0 < total := by dsimp only [total]; linarith [G.bounds.constant_positive]
  refine ⟨far, total, htotal, fun i u h => hbase i u (combineCoupledFarThreshold_ready (hfar i u h)).1, ?_⟩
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

/-- The actual full retained rates, glued from both lateral representatives,
inherit the same common defect envelope in the forward window. -/
theorem exists_fullCoupledRate_defect_decay (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 0 < K ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i (r : Fin m) z, p ≤ r → z ∈ fullCoupledDomain (A.test i).geometry p →
        (A.test i).workingAnchor - R.backstep ≤ z.re →
        far.threshold.Ready (A.test i).path z.re →
        ‖pathDefect (fullCoupledRate G i r) z‖ ≤ K * Real.exp (-z.re) := by
  obtain ⟨far, K, hK, hbase, hdecay⟩ := exists_coupled_rate_defect_decay G Q
  refine ⟨far, K, hK, hbase, ?_⟩
  intro i r z hpr hz hanchor hready
  obtain ⟨sign, hd⟩ := hz
  unfold pathDefect
  rw [fderiv_fullCoupledRate Q hpr hd]
  exact hdecay i sign r z hpr hd hanchor hready

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_coupled_rate_defect_decay
#print axioms Hilbert16.Separation.exists_fullCoupledRate_defect_decay
