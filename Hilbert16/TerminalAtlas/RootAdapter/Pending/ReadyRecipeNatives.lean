import Hilbert16.CleanRoom.Calculus.AdditiveChartLeaf
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PassiveCohortSelection
import Hilbert16.TerminalAtlas.RootAdapter.Leaves
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ChargeUnusedSlots
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedAdditiveFamily
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ChargeReplay
import Hilbert16.TerminalAtlas.RootAdapter.Pending.LayerReplayLeaf
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativeRecipeReplays
import Hilbert16.CleanRoom.Calculus.MixedChargeChartLeaf
import Hilbert16.CleanRoom.Calculus.StableChartLeaf
/-! # The stable, additive and comparable native recipe replays

The indicated constructions supply ready columns on their own plans.
On the common refined chart the same native array is the carried
library entry, and the unused nodes have identity transitions.
Source: `04-calculus.tex:95–127,1107–1137`, `06-additive.tex:1209–1748`,
`07-regular.tex:433–679`, `08-mixed.tex:209–517,1366–1423`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.OneRateLayers Hilbert16.MixedLayers Hilbert16.RawPackets Hilbert16.AdditiveA
open Hilbert16.LocalElimination Hilbert16.TerminalAtlas.RootAdapter Joint JointGrowth

variable {a m n k : ℕ} {kernel : ScalarKernel a} {model : PrimitiveCertificate kernel}
  {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {input : PrimitiveFlagMap model C} {word : List (Fin a)}

/-- A layer replays the original charge construction with native
ready bounds. -/
theorem NativeDispersalReplay.layer {spec : LayerSpec} {rect : LayerRectification spec}
    {norm : LayerFormalNormalization rect} {size : LayerLibrarySize norm} {Φ : LayerComplexPassage size}
    {cert : LayerCertificate kernel spec} {input : PrimitiveFlagMap (.layer spec cert) C}
    (X : LayerChargeDescription Φ) (fit : size.Compatible cert) : NativeDispersalReplay input word := by
  intro P B S free eligible D maps scales sub strict references replay arguments
  let Y := layerChartDispersal X cert fit replay word (layer_chartColumnStructure X cert fit replay word)
  obtain ⟨rooms, seams, raw, bounds, pruned⟩ :=
    layerReplay_withLeaf X fit word eligible maps scales sub strict references arguments
  exact ⟨_, _, Y, rooms, seams, raw, SweptReplayBounds.of_ready bounds pruned⟩

/-- The stable normal form supplies this occurrence at its carried
array, with the original normalization and charge. -/
theorem NativeDispersalReplay.stable {spec : StableSpec} {norm : StableFormalNormalization spec}
    {size : StableLibrarySize norm} {Φ : StableComplexPassage size} {cert : StableCertificate kernel spec}
    {input : PrimitiveFlagMap (.stable spec cert) C} (X : StableChargeDescription Φ) (fit : size.Compatible cert) : NativeDispersalReplay input word := by
  intro P B S free eligible D maps scales sub strict references replay arguments
  obtain ⟨R, node, _, _, projection, zero⟩ := exists_passiveRetest_on_chart eligible maps scales sub strict references arguments
  let Y := stableChartDispersal X cert fit replay word (stable_chartColumnStructure X cert fit replay word)
  have terminal := stable_terminal_retest X fit R node projection zero word
  have base := (retest_chart_projection S free eligible).1
  refine ⟨_, _, Y, ?_, ?_, ?_, SweptReplayBounds.of_ready (stable_dispersalLeaf X cert fit replay word)
    (zeroPrefixPruned_of_supportPacketTree Y.core (stableExponentMonoid_prefixLeftFinite replay) rfl)⟩
  · exact ⟨.stable X cert fit replay word, fun h => h, fun h => h,
      stable_chartFramed_with_cohortPlanTrace X cert fit replay word⟩
  · exact fun W _ Ev => stable_unused_on_retested_plan X fit R node word terminal base W Ev
  · exact ⟨_, isOpen_stableBoxRoom size (stableChartData replay),
      germ_mem_stableBoxRoom size fit (stableChartData replay),
      fun j inserted => stable_unusedFamily X fit R node word terminal base j inserted⟩

/-- The additive constructors preserve both kinds of prefix rows, for
either of the two additive passage models. -/
theorem NativeDispersalReplay.additive (additive : IsAdditiveModel model) (X : AdditiveChargeData kernel model) : NativeDispersalReplay input word := by
  intro P B S free eligible D maps scales sub strict references replay arguments
  obtain ⟨R, node, _⟩ := exists_passiveRetest_on_chart eligible maps scales sub strict references arguments
  have rows : AdditiveRows additive input replay R.oldNode :=
    AdditiveRows.of_retest additive R fun i dependent => by
      rw [node]
      exact S.old_dependent i dependent
  let Y := canonicalAdditiveChartDispersal additive X replay word
  let pd := additivePrefixData_mk additive X replay word
  refine ⟨_, _, Y, ?_, ?_, ?_, SweptReplayBounds.of_ready (canonicalAdditive_dispersalLeaf additive X replay word)
    (zeroPrefixPruned_of_supportPacketTree Y.core pd.shifts_prefixLeftFinite rfl)⟩
  · exact ⟨.additive additive X replay word, fun h => h, fun h => h,
      canonicalAdditive_chartFramed_with_cohortPlanTrace additive X replay word⟩
  · intro W T Ev
    rw [← node]
    exact additive_unused_on_plan rows X word W Ev
  · exact ⟨_, Metric.isOpen_ball, Metric.mem_ball_self (additiveOrdRadius_pos X replay),
      fun j inserted => additive_unusedFamily rows X word (node.symm ▸ inserted)⟩

/-- The comparable-clock replay supplies ready columns for both of
its charge constructions on the retained input slice. -/
theorem NativeDispersalReplay.mixedCharge {spec : MixedSpec} {cert : MixedCertificate kernel spec}
    {input : PrimitiveFlagMap (.mixed spec cert) C} (G : MixedTreeCoefficients spec) (Q : MixedClusterCalculus)
    (fit : (mixedTreeSize G).Compatible cert) (order : (mixedRegime input).order = .eq) : NativeDispersalReplay input word := by
  intro P B S free eligible D maps scales sub strict references replay arguments
  obtain ⟨R, node, _⟩ := exists_passiveRetest_on_chart eligible maps scales sub strict references arguments
  have order' : (mixedRegime replay).order = .eq :=
    (congrArg MixedRegime.order (retest_mixedRegime R (mixed_clock_primary input) (mixed_clock_primary replay))).trans order
  obtain ⟨X, source⟩ := exists_charge_source G Q fit word replay order'
  have unused (j : Fin S.scaleCount) (inserted : j ∉ range S.oldNode) : MixedClocksUnusedAt replay j :=
    retest_clocks_unused R j (node.symm ▸ inserted)
  let Y := X.dispersal X.array rfl
  refine ⟨_, _, Y, ?_, ?_, ?_, SweptReplayBounds.of_ready (charge_dispersalLeaf X X.array rfl)
    (zeroPrefixPruned_of_supportPacketTree Y.core X.monoid_finite rfl)⟩
  · exact ⟨.charge X fit, chargeMixed_forwardFreeSet X,
      PrimitiveRooms.comparable_slice X.passage (X.baseData.restrict X.radius X.radius_pos)
        (passive_of_projected arguments) X.reference, charge_chartFramed_with_cohortPlanTrace X⟩
  · exact fun W _ Ev => X.unused_on_plan S.oldNode
      (by_contra fun outside => (unused _ outside).ne_lead rfl)
      (fun j inserted => source.value_unused (unused j inserted)) W Ev
      ⟨rfl, X.extension, flagChartRegular X.extension, HEq.rfl, HEq.rfl, fun _ _ => HEq.rfl⟩
  · exact ⟨X.boxRoom, X.boxRoom_open, X.germ_mem_boxRoom, fun j inserted =>
      X.unusedFamily (unused j inserted).ne_lead (source.value_unused (unused j inserted))⟩

end Hilbert16.CleanRoom.Refinement
