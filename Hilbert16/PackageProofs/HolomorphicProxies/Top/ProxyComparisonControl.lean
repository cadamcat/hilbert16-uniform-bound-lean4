import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ComparisonThresholds
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandBias
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandFunctions
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ProxyComparisonBounds
import Hilbert16.PackageProofs.HolomorphicProxies.Top.SubtractiveBarrier
/-!
# One common real-scale comparison for the corrected family

The original common angular controls and finite reference comparisons
supply the bound before any member's cut or inward sides are chosen.
Source: 03-separation.tex:321–335,413–433,1376–1379.
-/

noncomputable section

namespace Hilbert16.PackageProofs.HolomorphicProxies

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- A supplied bounded bias on the same original family admits one
permitted threshold and one positive comparison for every corrected scale
and the full barrier on every original ready first-band room. -/
theorem exists_firstBand_proxy_comparison_threshold (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : p.val = 0)
    (base : CoupledFarThreshold G) (bias : ℂ → ℂ) (U : ℝ)
    (hbounded : ∀ z : ℂ, U ≤ z.re → ‖bias z‖ ≤ 1) :
    ∃ (far : CoupledFarThreshold G) (comparison : ℝ), 0 < comparison ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i sign z, z ∈ ((A.test i).geometry.room sign p).domain →
        far.threshold.Ready (A.test i).path z.re →
        (∀ l, ‖firstBandBiasedScale (A.test i) p bias l z‖ ≤
          (Real.exp 1 + 1) * (A.test i).path.scale p z.re) ∧
        16 ≤ (firstBandBiasedLog (A.test i) p bias p z).re ∧
        (firstBandBiasedScale (A.test i) p bias p z).re ≤
          comparison * (A.test i).path.scale p z.re ∧
        (firstBandBiasedBarrier (A.test i) p bias (A.test i).geometry.sideWeight
          (A.test i).geometry.sidePower z).re ≤ comparison * (A.test i).path.scale p z.re := by
  obtain ⟨boundsFar, hbase, hbounds⟩ := exists_coupled_threshold_room_bounds base U 17
    (by norm_num : (0 : ℝ) < 1)
  let far := enlargeCoupledFarThreshold boundsFar 1
  let factor := 2 + |Q.sideWeight| * (m : ℝ)
  let comparison := factor * (Real.exp 1 + 1)
  have hfactor : 1 ≤ factor := by
    dsimp only [factor]
    nlinarith [mul_nonneg (abs_nonneg Q.sideWeight) (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hfactorPos : 0 < factor := zero_lt_one.trans_le hfactor
  refine ⟨far, comparison, by dsimp only [comparison]; positivity,
    fun i u h => hbase i u (raiseComparisonThreshold_ready_base h), ?_⟩
  intro i sign z hz hready
  obtain ⟨hUz, herror, _, hlogs⟩ := hbounds i sign p z hz
    (raiseComparisonThreshold_ready_base hready)
  have hfloor : 17 ≤ (firstBandLog (A.test i) p p z).re := by
    rw [firstBandLog_eqOn (E i) hp p sign hz]
    exact hlogs p le_rfl
  have hbias := hbounded z hUz.le
  have horder (l : Fin m) :
      (A.test i).path.referenceLog l z.re ≤ (A.test i).path.referenceLog p z.re := by
    by_cases hl : l = p
    · rw [hl]
    have hne : p.val ≠ l.val := fun h => hl (Fin.ext h.symm)
    have hpl : p < l := by change p.val < l.val; omega
    obtain ⟨e, he, hexpr⟩ := A.gap_comparisons p l hpl
    have hgap := raiseComparisonThreshold_level hready he
    rw [hexpr] at hgap
    change 1 ≤ (A.test i).path.referenceLog p z.re +
      -1 * (A.test i).path.referenceLog l z.re at hgap
    linarith
  have hscales := norm_firstBandBiasedScale_le_reference (E i) hp hz herror hfloor hbias horder
  have hlift : 16 ≤ (firstBandBiasedLog (A.test i) p bias p z).re := by
    simpa only [firstBandBiasedLog, ite_true] using subtractiveLogLift_re_ge_sixteen hfloor hbias
  let B := (Real.exp 1 + 1) * (A.test i).path.scale p z.re
  have hB : 0 ≤ B := by dsimp only [B, FreePath.scale]; positivity
  have hBC : B ≤ comparison * (A.test i).path.scale p z.re := by
    calc
      B = 1 * B := (one_mul _).symm
      _ ≤ factor * B := mul_le_mul_of_nonneg_right hfactor hB
      _ = _ := by dsimp only [comparison, B]; ring
  refine ⟨hscales, hlift, (Complex.re_le_norm _).trans ((hscales p).trans hBC), ?_⟩
  have hnorm := norm_full_power_barrier_le p
    (fun l => firstBandBiasedScale (A.test i) p bias l z) hB hscales
    (show 1 ≤ (A.test i).geometry.sidePower by linarith [(A.test i).geometry.sidePower_lower]) hlift
    (W := (A.test i).geometry.sideWeight)
  have hweight : |(A.test i).geometry.sideWeight| ≤ |Q.sideWeight| := by
    rw [abs_of_pos (A.test i).geometry.sideWeight_positive]
    exact (Q.side_weight_bound i).trans (le_abs_self _)
  apply (Complex.re_le_norm _).trans (hnorm.trans _)
  calc
    (2 + |(A.test i).geometry.sideWeight| * (m : ℝ)) * B ≤ factor * B :=
      mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hweight (Nat.cast_nonneg _))) hB
    _ = _ := by dsimp only [comparison, B]; ring

end Hilbert16.PackageProofs.HolomorphicProxies
