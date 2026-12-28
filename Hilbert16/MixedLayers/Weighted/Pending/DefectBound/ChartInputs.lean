import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.ClockComparison
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.RoomBudget
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
/-! # Input bounds for neighbouring-bin estimates -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

theorem raw_extractDomain_subset (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν)
    (stage : Bool) (p : ℤ) (j : ℕ) :
    (X.rawPres ν hν stage p).extractDomain j ⊆ (X.pres ν hν stage p).extractDomain j := by
  intro x hx
  exact ⟨hx.1.1, hx.2.1⟩

theorem far_bin_index {t : ℝ} {p p₀ : ℤ} (ht : t ∈ binOpen p)
    (hlarge : (2 : ℝ) ^ (p₀ + 2) ≤ t) : p₀ ≤ p - 1 := by
  by_contra h
  have hp : p + 1 ≤ p₀ + 2 := by omega
  have hpow := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hp
  exact (not_lt_of_ge hlarge) (ht.2.trans_le hpow)

/-- The clock premise is uniform over all cosine-source descriptions of a band. -/
theorem source_clock_inputs (X : MixedWeightedChart word A) (j : Fin m)
    (W : PacketRequest m n k b) (hW : 2 + X.extraWeight ≤ W.minimumSideWeight)
    (M : ℝ) (pw : ℕ) (εm : VanishingModulus) :
    ∃ Kr : ℝ, 0 < Kr ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W,
        ChartControlledTest X.extension X.boxRoom M pw εm T → ChartTestRooms X.extension T →
        ∀ sign z, z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
          ∀ node l, X.sourceMechanism j.val = some (node, some l) →
            (flagScales X.baseExtension (T.input z) l).re ≤
              Kr * (Kr + (flagComplexClock X.baseExtension
                (A.clockExpression (otherMixedClock X.poleDominant))
                (X.baseData.clock (otherMixedClock X.poleDominant)) (T.input z)).re) := by
  classical
  by_cases hc : ∃ node l, X.sourceMechanism j.val = some (node, some l)
  · obtain ⟨node, l, hsrc⟩ := hc
    obtain ⟨Kr, hKr, H, hH, hclock⟩ := source_clock_comparison X j node l hsrc W hW M pw εm
    refine ⟨Kr, hKr, H, hH, ?_⟩
    intro T hcontrol hrooms sign z hz hready node' l' hsrc'
    have hpair : (node', some l') = (node, some l) := Option.some.inj (hsrc'.symm.trans hsrc)
    have hl : l' = l := Option.some.inj (congrArg Prod.snd hpair)
    subst l'
    exact hclock T hcontrol hrooms sign z hz hready
  · refine ⟨1, one_pos, ⟨[]⟩, ?_, ?_⟩
    · intro e he
      simp at he
    · intro T hcontrol hrooms sign z hz hready node l hsrc
      exact (hc ⟨node, l, hsrc⟩).elim

/-- Retained real-scale and logarithmic bounds control both the scales and all
shifted presentation arguments by a common exponential budget. -/
theorem exponential_budget (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ Cb : ℝ, 1 ≤ Cb ∧ ∀ (j : Fin m) (x : ComplexSpace (n + k)) (s : ℝ), 0 ≤ s →
      complexOrdinaryPart x ∈ Metric.ball (complexify b) X.radius →
      (∀ l : Fin m, j ≤ l → |(flagScales X.baseExtension x l).re| +
        logPlusNorm (flagScales X.baseExtension x l) ≤ 2 * s + 1) →
      1 ≤ Real.exp (Cb * (s + 1)) ∧
      (∀ l : Fin m, j ≤ l → ‖flagScales X.baseExtension x l‖ ≤ Real.exp (Cb * (s + 1))) ∧
      ∀ t, ‖(X.basePres ν hν).shifted j.val t x‖ ≤ Real.exp (Cb * (s + 1)) := by
  obtain ⟨C₀, hC₀, hshift⟩ := shifted_budget X ν hν
  let Cb := 2 * C₀
  have hCb : 1 ≤ Cb := by dsimp [Cb]; linarith
  refine ⟨Cb, hCb, ?_⟩
  intro j x s hs hx hret
  have hlog (l : Fin m) : 0 ≤ logPlusNorm (flagScales X.baseExtension x l) :=
    Real.log_nonneg (le_max_left _ _)
  have hreal : ∀ l : Fin m, j ≤ l → |(flagScales X.baseExtension x l).re| ≤ 2 * s + 1 := by
    intro l hl
    linarith [hret l hl, hlog l]
  refine ⟨Real.one_le_exp (by positivity), ?_, ?_⟩
  · intro l hl
    have hnorm : ‖flagScales X.baseExtension x l‖ ≤
        Real.exp (logPlusNorm (flagScales X.baseExtension x l)) := by
      unfold logPlusNorm
      rw [Real.exp_log (by positivity : 0 < max 1 ‖flagScales X.baseExtension x l‖)]
      exact le_max_right _ _
    apply hnorm.trans (Real.exp_le_exp.mpr ?_)
    have hlogUpper : logPlusNorm (flagScales X.baseExtension x l) ≤ 2 * s + 1 := by
      linarith [hret l hl, abs_nonneg (flagScales X.baseExtension x l).re]
    dsimp [Cb]
    nlinarith [mul_nonneg (by linarith : 0 ≤ C₀ - 1) (by linarith : 0 ≤ s + 1)]
  · intro t
    have hbound := hshift j x (2 * s + 1) (by linarith) hx hreal t
    have heq : C₀ * (2 * s + 1 + 1) = Cb * (s + 1) := by dsimp [Cb]; ring
    simpa only [heq] using hbound

end Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux
