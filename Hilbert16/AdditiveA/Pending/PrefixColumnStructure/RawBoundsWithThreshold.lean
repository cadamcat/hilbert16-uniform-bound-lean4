import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.ChargeAbsentRoomGrowth
import Hilbert16.AdditiveA.Pending.ChargeRootRoomGrowth
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.SourcesAtPlan
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.TransitionsAtPlan
import Hilbert16.AdditiveA.Pending.PrefixRoomGrowth
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.Pending.ChartSeedWindow
import Hilbert16.OneRateLayers.Pending.EventualGrowthOfRoom
import Hilbert16.OneRateLayers.Pending.EventuallyAnd
import Hilbert16.OneRateLayers.Pending.EventuallyMap
import Hilbert16.OneRateLayers.Pending.RawBoundsPlanned
import Hilbert16.OneRateLayers.Pending.RawSafeEveryWindow
import Hilbert16.OneRateLayers.Pending.RoomGrowthCover
import Hilbert16.OneRateLayers.Pending.ScaleLargeEventually
import Hilbert16.OneRateLayers.RawPlanning
/-! # Planned raw bounds retaining an additional threshold -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The root, present and absent labels of the prefix data cover every label. -/
private theorem additivePrefix_rootCover_withThreshold (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (pd : AdditivePrefixData F n b)
    (sign : Bool) (j : Fin m) (α : Space j.val) :
    j.val = 0 ∨ additiveLabelPresent X G word pd sign j α ∨
      additiveLabelAbsent X G word pd sign j α := by
  by_cases h0 : j.val = 0
  · exact Or.inl h0
  by_cases ha : labelAbsent_local (additiveTree X G word pd) sign ⟨j.castSucc, α⟩
  · exact Or.inr (Or.inr ⟨h0, ha⟩)
  · exact Or.inr (Or.inl ⟨h0, ha⟩)

/-- Whole-band growth of the present labels of the prefix data at the plan's request: the
central labels below the outer lead and the prefix labels after it cover the present labels. -/
private theorem additivePrefix_presentRoomGrowth_withThreshold (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (seed E' : ∀ i, PacketEvaluation
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G)) (T.test i))
    (hT : T.Covers
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (hE : ∀ i, ChartReevaluation
      (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word))
      (additiveMap_nodes_pos hmodel G) (T.test i) (seed i) (E' i)) :
    RawRoomGrowthOn T E' (additiveLabelPresent X G word (additivePrefixData_mk hmodel X G word)) := by
  refine rawRoomGrowthOn_of_cover_local T E'
    (P₁ := additiveLabelCentral hmodel X G word (additivePrefixData_mk hmodel X G word))
    (P₂ := additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word)) ?_
    (additiveCentral_roomGrowth hmodel X G word R' T E')
    (additivePrefix_afterLead_roomGrowth hmodel X G word R' T seed E' hT hrooms hE)
  intro sign j α ⟨hj0, hpres⟩
  by_cases hle : j.val ≤ (additiveOuterLeadNode hmodel G).val
  · exact Or.inl (Or.inr ⟨hpres, hle⟩)
  · exact Or.inr ⟨hj0, hpres, Nat.lt_of_not_ge hle⟩

/-- Substitute `S` using `hS` and repeat the planned raw-bound assembly in
`additivePrefix_columnRawBounds`: `eventually_scale_large`, the root/present/absent
room-growth cover followed by `eventualGrowth_of_roomGrowth`,
`additivePrefix_columnTransitions`, and `additivePrefix_columnSources`.
Use `exists_rawPacketBounds_planned` with `Q K H` equal to the every-column
clause at `(K,H)` paired with retention of `Hextra`. The latter is eventual
with witness `(0, Hextra, hHextra)` and conclusion given by threshold inclusion.
Combine it with the every-column growth conclusion using
`eventuallyInThreshold_and`; retain both outputs. No change to the prescribed
plan truncations or normalization formulas is needed.
Source: `06-additive.tex:1209–1587`; `07-regular.tex:528–557`;
`04-calculus.tex:64–71`. -/
theorem additivePrefix_columnRawBounds_withThreshold (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (R S : PacketRequest m n k b)
    (hS : (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R).working = S)
    {ι : Type} (T : ControlledPacketTests F b S ι)
    (seed E' : ∀ i, PacketEvaluation
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G)) (T.test i))
    (hT : T.Covers
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R).comparisons)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (hE : ∀ i, ChartReevaluation
      (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word))
      (additiveMap_nodes_pos hmodel G) (T.test i) (seed i) (E' i))
    (window : PacketFamilyCoverage T seed)
    (Hextra : RateThreshold m)
    (hHextra : ∀ e ∈ Hextra.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) :
    ∃ B : RawPacketBounds T E', B.EveryColumn ∧
      (∀ e ∈ Hextra.comparisons, e ∈ B.threshold.comparisons) ∧
      ∀ i (z : ℂ), (T.test i).InWindow B.threshold z.re →
        (T.test i).CoverAt (seed i).domain (seed i).backgroundRawDomain z := by
  subst hS
  have hgrowth := eventualGrowth_of_roomGrowth T E'
    (rawRoomGrowth_of_cover T E'
      (additive_rootRoomGrowth hmodel X G word (additivePrefixData_mk hmodel X G word) R T seed E' hE)
      (additivePrefix_presentRoomGrowth_withThreshold hmodel X G word R T seed E' hT hrooms hE)
      (additive_absentRoomGrowth hmodel X G word (additivePrefixData_mk hmodel X G word) R T seed E' hE)
      (additivePrefix_rootCover_withThreshold X G word (additivePrefixData_mk hmodel X G word)))
  have hEvery : EventuallyInThreshold T fun K H =>
      ∀ i u, (T.test i).path.start < u → H.Ready (T.test i).path u →
        RawSafeColumn (E' i) H K u :=
    eventuallyInThreshold_mono hgrowth fun _ _ h => h.2.2
  have hextra : EventuallyInThreshold T fun _ H => ∀ e ∈ Hextra.comparisons, e ∈ H.comparisons :=
    ⟨0, Hextra, hHextra, fun _ _ _ hH => hH⟩
  obtain ⟨B, -, hEv, hEx⟩ := exists_rawPacketBounds_planned T E'
    (fun i sign r _ => chartNormalization (E' i) sign r)
    (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R).truncation
    (eventually_scale_large T)
    (eventuallyInThreshold_mono hgrowth fun _ _ h => ⟨h.1, h.2.1, rawSafe_exists_of_every h.2.2⟩)
    (additivePrefix_columnTransitions hmodel X G word R T seed E' hT hrooms hE window)
    (additivePrefix_columnSources hmodel X G word R T seed E' hT hrooms hE window)
    _ (eventuallyInThreshold_and T hEvery (eventuallyInThreshold_and T hextra window.event))
  exact ⟨B, hEv, hEx⟩

end Hilbert16.AdditiveA
