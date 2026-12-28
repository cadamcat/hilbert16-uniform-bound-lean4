import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.FamilyStarts
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ActualJetBounds
import Hilbert16.TerminalAtlas.Pending.InitialChartData.Availability
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ChartPlanning
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CommonGeometryData
import Hilbert16.TerminalAtlas.Pending.InitialChartData.RequestGrowth
/-! # Provenance and growth of families of fitted selected histories -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

open private suppliedTest_of_heq
  from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C)
  {V : Set (Space k)} (hV : IsOpen V) (hVsub : V ⊆ C.freeDomain)
  {rate : ℝ} {R : PacketRequest m n k b}

/-- The actual histories retain the supplied chart test and its chart rooms. -/
theorem fittedFamily_members
    (S : SelectedHistoryFamily (fittedAvailability C hm E hV hVsub) rate R) (q : ℕ) :
    SuppliedTest E (S.family.test q) (S.evaluation q).lift ∧ ChartTestRooms E (S.family.test q) := by
  have hs := fittedAvailability_selected C hm E hV hVsub (S.history q)
  have hsup := hs.1
  rw [S.lifts q] at hsup
  exact suppliedTest_of_heq (S.request q) (S.tests q) ⟨hsup, hs.2.1⟩

/-- All actual selected families have the common smaller-request growth
constant, regardless of which evaluations their histories selected. -/
theorem fittedFamily_growth
    (S : SelectedHistoryFamily (fittedAvailability C hm E hV hVsub) rate R)
    (L : PacketRequest m n k b) (hL : L.Refines R) :
    PacketLabelGrowth S.family S.evaluation L (requestGrowthBound E L) := by
  obtain ⟨R₀, hR₀⟩ :=
    (fittedAvailability_selected C hm E hV hVsub (S.history 0)).2.2
  have hR : R = (initialChartFittedPlan C E hm hV hVsub R₀).working :=
    (S.request 0).symm.trans hR₀
  subst R
  exact fittedRequestGrowth C hm E hV hVsub R₀ S.family S.evaluation L hL
    (PacketFamilyCoverage.of_bounds S.bounds.toUniformPacketBounds)

/-- The same bound holds on the family and on each of its histories at the
extensions of any request refined by its current request. -/
theorem fittedFamily_growthAt
    (S : SelectedHistoryFamily (fittedAvailability C hm E hV hVsub) rate R)
    (R₀ : PacketRequest m n k b) (hr : R₀.Refines R) :
    S.GrowthAt R₀ (requestGrowthBound E) := by
  intro L hL
  have h := hL.refines.trans hr
  refine ⟨fittedFamily_growth C hm E hV hVsub S L h, fun q => ?_⟩
  apply fittedAvailability_growth C hm E hV hVsub (S.history q) L
  rw [S.request q]
  exact h

/-- A certified family carries common growth and genuine later-order chart
controls from common starts. -/
def fittedFamilyCertified (R : PacketRequest m n k b)
    (S : SelectedHistoryFamily (fittedAvailability C hm E hV hVsub) 2 R) : Prop :=
  S.LabelGrowth (requestGrowthBound E) ∧ ChartFamilyStarts E S.family.test

/-- Every selected family with the required common chart starts is certified. -/
theorem fittedFamily_certified
    (S : SelectedHistoryFamily (fittedAvailability C hm E hV hVsub) 2 R)
    (hstarts : ChartFamilyStarts E S.family.test) :
    fittedFamilyCertified C hm E hV hVsub R S :=
  ⟨fun L hL => fittedFamily_growth C hm E hV hVsub S L hL.refines, hstarts⟩

end Hilbert16.TerminalAtlas.InitialChartData
