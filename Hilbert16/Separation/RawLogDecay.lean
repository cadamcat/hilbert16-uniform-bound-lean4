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
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.RawLogarithms
/-!
Uniform decay of the actual interpolated logarithm defects, including
the logarithm immediately preceding the retained scales. The selected
join precision absorbs its cutoff losses as in §3, lines 379–415.
-/

open Set Hilbert16.Blueprint

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- A common exponential envelope controls every actual lateral raw
logarithm at a retained index or the immediately preceding index,
throughout both coupled domains and their collar endpoints in the forward window.
Source: 03-separation.tex:91–112,174–205,379–411. -/
theorem exists_rawLateralLog_defect_decay (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 0 < K ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (r : Fin m) z, p.val ≤ r.val + 1 →
        z ∈ coupledDomain (A.test i).geometry sign p →
        (A.test i).workingAnchor - R.backstep ≤ z.re → far.threshold.Ready (A.test i).path z.re →
        ‖pathDefect (rawLateralLog G i sign r) z‖ ≤ K * Real.exp (-z.re) := by
  obtain ⟨band, K, hK, hbase, hband⟩ := exists_inward_band_defect_decay_threshold G Q
  obtain ⟨comparison, D, hD, _, hcomparison⟩ := exists_adjacent_band_join_estimate G Q
  let combined := combineCoupledFarThreshold band comparison
  obtain ⟨far, hfar, hdamping⟩ := exists_join_damping_threshold G Q combined hD.le
  let total := 2 * K + 4 * G.bounds.constant
  have htotal : 0 < total := by dsimp only [total]; linarith [G.bounds.constant_positive]
  refine ⟨far, total, htotal,
    fun i u h => hbase i u (combineCoupledFarThreshold_ready (hfar i u h)).1, ?_⟩
  intro i sign r z hpr hd hanchor hready
  obtain ⟨hbandReady, hcomparisonReady⟩ := combineCoupledFarThreshold_ready (hfar i z.re hready)
  have hQready := hbase i z.re hbandReady
  rcases (G.packet i sign).cover z hd with ⟨j, hjp, hz⟩ | ⟨j, hj, hz⟩
  · rw [pathDefect_rawLateralLog_on_closed_piece G hjp hz r]
    have hcurrent := (hband i sign j r r z hz.1
      (coupledClosedInterior_below_own_side (A.test i).geometry hjp hz hd).le
      hjp hpr le_rfl hanchor hbandReady).1
    exact hcurrent.trans (mul_le_mul_of_nonneg_right
      (by dsimp only [total]; linarith [G.bounds.constant_positive]) (Real.exp_pos _).le)
  · have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
    let next : Fin m := ⟨j.val + 1, hjnext⟩
    obtain ⟨hnextBand, hownSide, hnextSide⟩ := collar_inward_next (A.test i).geometry hjnext hz
    have hnextp : next ≤ p := by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj
    have hDa := (hband i sign j r r z hz.1 hownSide.le hj.le hpr le_rfl hanchor hbandReady).1
    have hDb := (hband i sign next r r z hnextBand hnextSide.le hnextp hpr le_rfl hanchor hbandReady).1
    have hgap := (hcomparison i sign j hj r z hz hpr hcomparisonReady).1
    have hcutoff := join_cutoff_defect_le Q hj hz hQready
    have hproduct : ‖((A.test i).geometry.determination sign next).logarithm r z -
        ((A.test i).geometry.determination sign j).logarithm r z‖ *
        ‖pathDefect ((G.packet i sign).joinRule j hj).value z‖ ≤
        4 * G.bounds.constant * Real.exp (-z.re) := by
      calc
        _ = ‖((A.test i).geometry.determination sign j).logarithm r z -
              ((A.test i).geometry.determination sign next).logarithm r z‖ *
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
    have ha := band_logarithm_differentiableAt (A.test i).geometry hz.1 r
    have hb := band_logarithm_differentiableAt (A.test i).geometry hnextBand r
    obtain ⟨hχ0, hχ1⟩ := join_cutoff_norms G hj hz
    rw [pathDefect_congr (rawLateralLog_eventuallyEq_on_collar G hj hz r)]
    exact (norm_pathDefect_interpolation_le hχ ha hb hχ0 hχ1 hDa hDb hproduct).trans_eq
      (by dsimp only [total]; ring)

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_rawLateralLog_defect_decay
