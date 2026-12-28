import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.SourceEnvelope.Top.CutoffEnvelope
import Hilbert16.PackageProofs.SourceEnvelope.Top.JoinEnvelope
import Hilbert16.PackageProofs.SourceEnvelope.Top.SecondaryCosine
import Hilbert16.PackageProofs.SourceRatios.ScalarThresholds
/-!
# Uniform damping on selected joins

Source: 03-separation.tex:379–411,617–630,776–790.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

theorem exists_join_damping_threshold (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) {D : ℝ} (hD : 0 ≤ D) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i (j : Fin m) u, j ≤ p → far.threshold.Ready (A.test i).path u →
        (A.test i).geometry.commonStart < u →
        Real.exp (D * (A.test i).path.referenceLog p u - G.bounds.joinPrecision * (A.test i).path.joinCost j u +
          Q.cutoffLoss.value u * (A.test i).path.joinCost j u) ≤ 2 * Real.exp (-u) := by
  have hbeta : 0 < G.bounds.joinPrecision / 4 := div_pos G.bounds.joinPrecision_positive (by norm_num)
  obtain ⟨join, _, hjoin⟩ := exists_joinCost_reference_threshold G Q hbeta
  obtain ⟨T, hT1, hT⟩ := exists_exp_div_pow_ge_affine 1 1 (2 * D) 0 0 zero_lt_one zero_lt_one
  obtain ⟨U, hU⟩ := eventually_atTop.mp (Q.cutoffLoss.tends_zero.eventually (gt_mem_nhds hbeta))
  let combined := combineCoupledFarThreshold base join
  let level := max (2 * T) (Real.exp U)
  have hlevel : 0 ≤ level := (Real.exp_pos U).le.trans (le_max_right _ _)
  let far := enlargeCoupledFarThreshold combined level
  refine ⟨far, fun _ _ h => (combineCoupledFarThreshold_ready (raiseComparisonThreshold_ready_base h)).1, ?_⟩
  intro i j u hjp hready hstart
  have hcombined := raiseComparisonThreshold_ready_base hready
  have hjoinReady := (combineCoupledFarThreshold_ready hcombined).2
  let P := (A.test i).path
  let f := P.referenceLog j u
  let J := P.joinCost j u
  let V := (G.bounds.joinPrecision / 4) * J
  have hscalar : D * f ≤ Real.exp (f / 2) := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons j
    have hf := raiseComparisonThreshold_level hready he
    rw [hexpr] at hf
    change level ≤ f at hf
    have h := hT (f / 2) (by have := (le_max_left _ _).trans hf; linarith)
    norm_num at h
    nlinarith
  have hclock := exp_le_referenceLog_of_enlarged_ready combined hlevel hready ((A.test i).geometry.path_start.trans_lt hstart) j
  have hupper := hjoin i j u hjoinReady hstart
  have horder := referenceLog_antitone_of_enlarged_ready combined hlevel hready
  have hfixed : D * P.referenceLog p u ≤ V :=
    (mul_le_mul_of_nonneg_left (horder hjp) hD).trans (hscalar.trans hupper)
  have hu : U ≤ u := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons P.smallestNode
    have heval := raiseComparisonThreshold_level hready he
    rw [hexpr] at heval
    change level ≤ P.referenceLog P.smallestNode u at heval
    rw [P.smallest_log u ((A.test i).geometry.path_start.trans_lt hstart)] at heval
    exact Real.exp_le_exp.mp ((le_max_right _ _).trans heval)
  have hloss := (hU u hu).le
  have hJ : 0 ≤ J := div_nonneg (Real.exp_pos _).le
    ((A.test i).geometry.rates_positive true j u (far.room_ready i u hstart hready true j)).le
  have hV : 0 ≤ V := mul_nonneg hbeta.le hJ
  have hspare : Real.exp (-V) ≤ 2 * Real.exp (-u) := by
    have hcost : Real.exp ((1 / 2 : ℝ) * Real.exp u) ≤ V :=
      (Real.exp_le_exp.mpr (by change (1 / 2 : ℝ) * Real.exp u ≤ f / 2; linarith)).trans hupper
    have h := spare_cost_le_exp_neg_of_double_exponential zero_lt_one (show (0 : ℝ) < 1 / 2 by norm_num) hcost
    norm_num at h
    exact h
  apply (Real.exp_le_exp.mpr ?_).trans hspare
  have hpay := mul_le_mul_of_nonneg_right hloss hJ
  change D * P.referenceLog p u - G.bounds.joinPrecision * J + Q.cutoffLoss.value u * J ≤ -V
  dsimp only [V] at *
  nlinarith

end Hilbert16.PackageProofs.SourceRatios
