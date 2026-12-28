import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedLeafBridge
import Hilbert16.MixedLayers.Pending.MixedSepRooms
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.Base
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.Private
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.Regime
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedFlag
import Hilbert16.MixedLayers.SeparatedPresentation
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers.SeparatedFieldsLeaf

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

private abbrev mlb_nhd_product := @(existing% Hilbert16.MixedLayers.mlb_nhd_product from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev sepBaseMajorant := @(existing% Hilbert16.MixedLayers.sepBaseMajorant from Hilbert16.MixedLayers.Pending.MixedSepRooms)
private abbrev sepBaseMajorant_nonneg := @(existing% Hilbert16.MixedLayers.sepBaseMajorant_nonneg from Hilbert16.MixedLayers.Pending.MixedSepRooms)
private abbrev sepRho := @(existing% Hilbert16.MixedLayers.sepRho from Hilbert16.MixedLayers.Pending.MixedSepRooms)
private abbrev sepRho_pos := @(existing% Hilbert16.MixedLayers.sepRho_pos from Hilbert16.MixedLayers.Pending.MixedSepRooms)
private abbrev sep_analyticAt_term := @(existing% Hilbert16.MixedLayers.sep_analyticAt_term from Hilbert16.MixedLayers.Pending.MixedSepRooms)
private abbrev sep_chargeMajorant_summable := @(existing% Hilbert16.MixedLayers.sep_chargeMajorant_summable from Hilbert16.MixedLayers.Pending.MixedSepRooms)
private abbrev sep_isOpen_slotRoom := @(existing% Hilbert16.MixedLayers.sep_isOpen_slotRoom from Hilbert16.MixedLayers.Pending.MixedSepRooms)
private abbrev sep_term_le := @(existing% Hilbert16.MixedLayers.sep_term_le from Hilbert16.MixedLayers.Pending.MixedSepRooms)

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)}
  {A : PrimitiveFlagMap (.mixed S C) D}

def summand {E : FlagChartExtension D} (Y : MixedChartData A E)
    (R : MixedComplexRecipe S) (c₀ ν : ℝ) (Q : ℕ) (enc : ℚ × ℕ × ℕ → Option (Fin Q))
    (p : ℕ) (y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n) : ℂ := by
  classical
  exact if (R.monomial p).rate 0 + c₀ * (R.monomial p).rate 1 = ν ∧
      (R.monomial p).clockPower 1 = 0 ∧ (R.monomial p).inversePower 1 = 0 then
    R.coefficient p (mixedComplexLayout C (fun j => (Y.bounded j).value y.2)).2
        ((Y.clock 0).value y.2) ((Y.clock 1).value y.2) *
      (if ν = 0 then mixedSepZeroClockPart Y c₀ Q (R.monomial p) y
      else if h : ∃ B : ℚ, (B : ℝ) = (R.monomial p).rate 1 then
        mixedSepClockPart Y c₀ Q enc h.choose (R.monomial p) y else 0)
    else 0

theorem value_eq_sum {E : FlagChartExtension D} (Y : MixedChartData A E)
    (R : MixedComplexRecipe S) (c₀ ν : ℝ) (Q : ℕ) (enc : ℚ × ℕ × ℕ → Option (Fin Q)) :
    mixedSepChargeValue Y R c₀ ν Q enc = fun y => ∑' p, summand Y R c₀ ν Q enc p y := rfl

theorem uniform_data (X : MixedSeparatedChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ r : ℝ, 0 < r ∧ ∃ W : ℕ → ℝ, Summable W ∧ (∀ p, 0 ≤ W p) ∧
      (∀ z ∈ Metric.ball (0 : Fin (X.baseRooms.size ν + 2 * m + 2) → ℂ) r ×ˢ
          Metric.ball (complexify b : ComplexSpace n) r, z.2 ∈ X.baseData.ordinaryDomain) ∧
      ∀ p : ℕ, ∀ z ∈ Metric.ball (0 : Fin (X.baseRooms.size ν + 2 * m + 2) → ℂ) r ×ˢ
          Metric.ball (complexify b : ComplexSpace n) r,
        AnalyticAt ℂ (summand X.baseData
          (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀))
          c₀ ν (X.baseRooms.size ν) (X.baseRooms.enc ν) p) z ∧
        ‖summand X.baseData (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀))
          c₀ ν (X.baseRooms.size ν) (X.baseRooms.enc ν) p z‖ ≤ W p := by
  let ρ := sepRho c₀ X.ratio_pos (rates_pos X) (fast_rates X) ν / 16
  have hρ : 0 < ρ := div_pos (sepRho_pos c₀ X.ratio_pos (rates_pos X) (fast_rates X) ν)
    (by norm_num)
  obtain ⟨Cap, hCap, hterm⟩ := sep_term_le G X.ratio_pos (rates_pos X) (fast_rates X)
    word X.baseData X.detuning_lead hν (X.baseRooms.size ν) (X.baseRooms.enc ν)
  have hWide : IsOpen (mixedSepWideRoom G X.baseData c₀ (X.baseRooms.size ν) ρ) := by
    unfold mixedSepWideRoom
    exact sep_isOpen_slotRoom X.baseData c₀ (X.baseRooms.size ν)
      (2 * (mixedTreeSize G).amplitude) (2 * (mixedTreeSize G).inputRadius)
      (2 * (mixedTreeSize G).parameterRadius) (2 * ρ) (1 / 2) le_rfl
  obtain ⟨r₀, hr₀, hprod⟩ := mlb_nhd_product hWide
    (zero_mem_wide_room X (X.baseRooms.size ν) hρ)
  have hmem : ∀ z ∈ Metric.ball (0 : Fin (X.baseRooms.size ν + 2 * m + 2) → ℂ) (min r₀ 1) ×ˢ
      Metric.ball (complexify b : ComplexSpace n) (min r₀ 1),
      z ∈ mixedSepWideRoom G X.baseData c₀ (X.baseRooms.size ν) ρ := by
    intro z hz
    exact hprod z.1 z.2
      ((mem_ball_zero_iff.mp hz.1).trans_le (min_le_left _ _))
      ((Metric.mem_ball.mp hz.2).trans_le (min_le_left _ _))
  refine ⟨min r₀ 1, lt_min hr₀ one_pos,
    fun p => Cap * 1 * sepBaseMajorant c₀ X.ratio_pos (rates_pos X) ν word.length (p / 11 ^ word.length),
    (sep_chargeMajorant_summable c₀ X.ratio_pos (rates_pos X) ν word.length).mul_left (Cap * 1),
    fun p => mul_nonneg (mul_nonneg hCap zero_le_one)
      (sepBaseMajorant_nonneg c₀ X.ratio_pos (rates_pos X) ν word.length _),
    fun z hz => (hmem z hz).1, ?_⟩
  intro p z hz
  refine ⟨sep_analyticAt_term G X.ratio_pos (rates_pos X) (fast_rates X)
    word X.baseData (X.baseRooms.size ν) (X.baseRooms.enc ν) p z (hmem z hz), ?_⟩
  apply hterm 1 le_rfl p z (hmem z hz)
  intro t _
  have ht := norm_le_pi_norm z.1 t
  have hz0 := mem_ball_zero_iff.mp hz.1
  exact ht.trans (hz0.le.trans (min_le_right _ _))

end Hilbert16.MixedLayers.SeparatedFieldsLeaf
