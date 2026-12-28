import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CanonicalEvaluation
/-! # Growth and safe columns from bounded ordinary chart jets -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {hm : 0 < m} {E : FlagChartExtension C}
  {V : Set (Space k)} {hV : IsOpen V} {hVsub : V ⊆ C.freeDomain}

/-- A positive logarithmic bound for a bounded jet. -/
def jetGrowthConstant (M : ℝ) : ℝ := max 1 (Real.log (max 1 M))

theorem jetGrowthConstant_positive (M : ℝ) : 0 < jetGrowthConstant M :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem logPlusNorm_le_jetGrowthConstant {z : ℂ} {M : ℝ} (hz : ‖z‖ ≤ M) :
    logPlusNorm z ≤ jetGrowthConstant M := by
  apply (Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
    (max_le_max_left 1 hz)).trans
  exact le_max_right _ _

/-- Canonical background raws have the common ordinary jet bound on any band. -/
theorem canonical_backgroundRaw_bound {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (hchart : R.ordinary.larger ⊆ E.domain)
    (seed : PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) T)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ l, ∀ w ∈ R.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ R.ordinary.larger →
      ‖complexIndependentJet w (fun y => E.background (complexOrdinaryPart y) l) x‖ ≤ M)
    (l : Fin m) (sign : Bool) (α : PacketLabel m) (roomSign : Bool) (j : Fin m)
    (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ R.derivatives)
    {z : ℂ} (hz : z ∈ (T.geometry.room roomSign j).domain) :
    ‖((canonicalEvaluation T hchart seed).backgroundRaw l sign α).jet word z‖ ≤ M := by
  rw [canonicalEvaluation_backgroundRaw]
  split_ifs
  · apply hM l word hw
    have hord : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
      ext i
      simp [complexOrdinaryPart, PacketTest.input]
    rw [hord]
    exact (T.room_ordinary_range hz).2
  · simpa using hM0

/-- Every ready column is safe when the scales on the band and its entering
collar are at least one. -/
theorem canonical_safe_column {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (hchart : R.ordinary.larger ⊆ E.domain)
    (seed : PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) T)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ l, ∀ w ∈ R.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ R.ordinary.larger →
      ‖complexIndependentJet w (fun y => E.background (complexOrdinaryPart y) l) x‖ ≤ M)
    (H : RateThreshold m) (u : ℝ)
    (hscale : ∀ sign j z, z ∈ (T.geometry.room sign j).belowSide → H.Ready T.path z.re →
      1 ≤ ((T.geometry.determination sign j).scale j z).re)
    (henter : ∀ sign (j : Fin m) (h : 0 < j.val) z,
      z ∈ (T.geometry.room sign ⟨j.val - 1, by omega⟩).collar →
      z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
      1 ≤ ((T.geometry.determination sign j).scale j z).re) :
    SafeColumn (canonicalEvaluation T hchart seed) H (jetGrowthConstant M) u := by
  let K := jetGrowthConstant M
  have hK : 0 ≤ K := (jetGrowthConstant_positive M).le
  have rawlog : ∀ sign α word z,
      logPlusNorm (((canonicalEvaluation T hchart seed).raw sign α).jet word z) = 0 :=
    fun sign α word z => logPlusNorm_eq_zero_of_norm_le_one
      (canonicalEvaluation_raw_bound T hchart seed sign α word z)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sign j α word hw z hz hzu hr hdemand
    rw [rawlog]
    exact mul_nonneg hK (zero_lt_one.trans_le (hscale sign j z hz hr.2)).le
  · intro sign j hj α he word hw z hc hd hr hdemand hwin
    rw [rawlog]
    exact mul_nonneg hK (zero_lt_one.trans_le (henter sign j hj z hc hd hr.2)).le
  · intro sign j α l hl word hw z hz hzu hr hdemand
    exact (logPlusNorm_le_jetGrowthConstant
      (canonical_backgroundRaw_bound T hchart seed hM0 hM l sign _ sign j word hw hz.1)).trans
      (le_mul_of_one_le_right hK (hscale sign j z hz hr.2))
  · intro sign j hj α l hl he word hw z hc hd hr hdemand hwin
    exact (logPlusNorm_le_jetGrowthConstant
      (canonical_backgroundRaw_bound T hchart seed hM0 hM l sign _ sign j word hw hd)).trans
      (le_mul_of_one_le_right hK (henter sign j hj z hc hd hr.2))

end Hilbert16.TerminalAtlas.InitialChartData
