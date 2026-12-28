import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.PassageExistence
import Hilbert16.MixedLayers.Pending.ComparableFlagFacts
import Hilbert16.MixedLayers.Pending.MixedChartPieces
import Hilbert16.MixedLayers.Pending.MixedSepRooms
import Hilbert16.MixedLayers.Pending.RegimeFacts
import Hilbert16.MixedLayers.Pending.SeparatedChartPiecesMixedRegimeClockLead
import Hilbert16.MixedLayers.Pending.SeparatedChartPiecesMixedRegimeDetuningLead
import Hilbert16.MixedLayers.Pending.SeparatedChartPiecesMixedSepReferenceFree
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedFlag
import Hilbert16.MixedLayers.SeparatedPresentation
import Hilbert16.MixedLayers.SeparatedRooms
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.Pending.FlagChartExtensionExists
/-!
# Existence of separated chart choices

Source: `08-mixed.tex:100–517`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/-- Every comparable substitution without proportional clocks admits a separated chart choice. -/
theorem exists_mixedSeparatedChart {S : MixedSpec} (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (hC : (mixedTreeSize G).Compatible C) (word : List (Fin a)) (reg : MixedRegime)
    (hreg : reg.order = .eq) (hprop : reg.proportional = false)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg) :
    Nonempty (MixedSeparatedChart G reg.ratio word A) := by
  classical
  have hc₀ : 0 < reg.ratio := mixedRegime_ratio_pos hreg hA
  have hrates := mixedRegime_rates_pos hreg hA
  have hfast := mixedRegime_fast_rates hreg hA
  obtain ⟨hlead, hcoeff⟩ := mixedRegime_detuning_lead hreg hprop hA
  obtain ⟨E⟩ := nonempty_flagChartExtension D
  obtain ⟨Y⟩ := nonempty_mixedChartData A E
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_mixedChartData_ordinaryDomain Y) _
    (germ_mem_mixedChartData_ordinaryDomain Y)
  obtain ⟨P⟩ := exists_mixedComparablePassage G Q hc₀ hrates hfast
  obtain ⟨M⟩ := exists_mixedSepChargeRooms G Q C hC word hc₀ hrates hfast A Y hlead
  have hr : 0 < ε / 4 := by positivity
  exact ⟨{
    baseExtension := E
    baseData := Y
    radius := ε / 4
    radius_pos := hr
    ball_inside := by rw [show 4 * (ε / 4) = ε by ring]; exact hball
    passage := P
    baseRooms := M
    reference := mixed_sep_reference_free hC E Y (ε / 4) hr P hlead
    nodes_pos := Fin.pos (mixedLeadNode A)
    ratio_pos := hc₀
    clock_lead := mixedRegime_clock_lead hreg hA
    detuning_lead := hlead
    detuning_coeff := hcoeff
    expansion := mixed_sep_charge_expansion G Q C hC word hc₀ hrates hfast A Y P M }⟩

end Hilbert16.MixedLayers
