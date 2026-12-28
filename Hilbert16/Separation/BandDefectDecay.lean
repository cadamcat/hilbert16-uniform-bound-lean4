import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BackgroundDecay
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.DefectPropagation
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.SecondaryCosine
/-!
Uniform decay of actual current logarithm and scale defects on inward
original bands, including the logarithm preceding the retained scales.
The finite triangular multiplier is absorbed by the background source costs,
as in the correction construction of §3, lines 379–411.
-/

open Set Hilbert16.Blueprint
open scoped BigOperators

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- One common exponential envelope controls actual retained logarithms,
actual retained scales, and the immediately preceding logarithm in the forward window.
Source: 03-separation.tex:91–112,174–205,379–411. -/
theorem exists_inward_band_defect_decay_threshold (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 0 < K ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j base r : Fin m) z,
        z ∈ ((A.test i).geometry.room sign j).domain →
        signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re → j ≤ p →
        p.val ≤ base.val + 1 → base ≤ r → (A.test i).workingAnchor - R.backstep ≤ z.re →
        far.threshold.Ready (A.test i).path z.re →
        ‖pathDefect (((A.test i).geometry.determination sign j).logarithm r) z‖ ≤
            K * Real.exp (-z.re) ∧
          (p ≤ r → ‖pathDefect (((A.test i).geometry.determination sign j).scale r) z‖ ≤
            K * Real.exp (-z.re)) := by
  obtain ⟨D, hD, hmultiplier⟩ := exists_band_defect_multiplier F
  obtain ⟨background, K, hK, hbase, hbackground⟩ := exists_band_background_decay_threshold G Q hD.le
  obtain ⟨control, hcontrol, herror⟩ := exists_coupled_threshold_error_and_height background zero_lt_one
  let far := enlargeCoupledFarThreshold control 1
  refine ⟨far, (m + 1 : ℝ) * K, mul_pos (by positivity) hK,
    fun i u h => hbase i u (hcontrol i u (raiseComparisonThreshold_ready_base h)), ?_⟩
  intro i sign j base r z hband hside hjp hpbase hbr hanchor hready
  have hready0 := raiseComparisonThreshold_ready_base hready
  have hreadyBackground := hcontrol i z.re hready0
  have horder := referenceLog_antitone_of_enlarged_ready control zero_le_one hready
  have herr := (herror i z.re hready0
    ( (A.test i).geometry.commonStart_lt_of_mem_room hband)).1
  have hpoint (l : Fin m) := hbackground i sign j l z hband hside hjp hanchor hreadyBackground
  have hsum : Real.exp (D * (A.test i).path.referenceLog p z.re) *
      backgroundDefectMass (A.test i).geometry sign j base z ≤
        ((m + 1 : ℝ) * K) * Real.exp (-z.re) := by
    classical
    unfold backgroundDefectMass
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _l ∈ Finset.univ.filter (base ≤ ·), K * Real.exp (-z.re) :=
        Finset.sum_le_sum fun l _ => hpoint l
      _ ≤ ∑ _l : Fin m, K * Real.exp (-z.re) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => mul_nonneg hK.le (Real.exp_pos _).le)
      _ = (m : ℝ) * (K * Real.exp (-z.re)) := by simp
      _ ≤ (m + 1 : ℝ) * (K * Real.exp (-z.re)) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hK.le (Real.exp_pos _).le)
      _ = _ := by ring
  obtain ⟨hlog, hscale⟩ := hmultiplier (A.test i).path (A.test i).geometry sign j p base r z
    hband hjp hpbase hbr horder herr
  exact ⟨hlog.trans hsum, fun hpr => (hscale hpr).trans hsum⟩

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_inward_band_defect_decay_threshold
