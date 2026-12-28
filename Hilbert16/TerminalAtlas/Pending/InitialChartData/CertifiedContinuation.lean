import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.FamilyStarts
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ActualJetBounds
import Hilbert16.TerminalAtlas.Pending.InitialChartData.Availability
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ChartPlanning
import Hilbert16.TerminalAtlas.Pending.InitialChartData.PlanContinuation
import Hilbert16.TerminalAtlas.Pending.InitialChartData.PlanFits
import Hilbert16.TerminalAtlas.Pending.InitialChartData.SelectedFamilyFacts
import Hilbert16.TerminalAtlas.Pending.InitialChartData.UniformContinuation
/-! # Certified successor and same-path rebase families -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C)
  {V : Set (Space k)} (hV : IsOpen V) (hVsub : V ⊆ C.freeDomain)

/-- The actual certified successor on fixed ordinary inputs retains
the side power of every original member.
Source: 02-flags.tex:602 to 634; 03-separation.tex:91 to 112 and 1211–1299. -/
theorem fittedFamily_successors_sidePower
    (R : PacketRequest m n k b)
    (S : SelectedHistoryFamily (fittedAvailability C hm E hV hVsub) 2 R)
    (hS : fittedFamilyCertified C hm E hV hVsub R S)
    (R' : PacketRequest m n k b) (hext : LaterRequestExtension R R')
    (hord : R'.ordinary = R.ordinary)
    (hfits : OrdinaryRoomFits (initialChartCore C hm E V hV hVsub) R R') :
    ∃ W : PacketRequest m n k b,
      R'.Refines W ∧ LaterRequestExtension R W ∧
      OrdinaryRoomFits (initialChartCore C hm E V hV hVsub) R W ∧
      W.retainedJoins = R'.retainedJoins ∧ R'.collarWindowConstant ≤ W.collarWindowConstant ∧
      ∃ minShift : ℝ, 0 ≤ minShift ∧ W.backstep ≤ R.backstep + minShift ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ T : SelectedHistoryFamily (fittedAvailability C hm E hV hVsub) 2 W,
        T.Exact ∧ T.StartFloor ∧ S.Successor shift T ∧ ExpressionsKept S.family T.family ∧
        (∃ t ∈ T.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase T.family ∧ fittedFamilyCertified C hm E hV hVsub W T ∧
        T.GrowthAt R' (requestGrowthBound E) ∧
        (∀ q, (T.family.test q).geometry.sidePower = (S.family.test q).geometry.sidePower) := by
  obtain ⟨R₀, hR₀⟩ :=
    (fittedAvailability_selected C hm E hV hVsub (S.history 0)).2.2
  have hR : R = (initialChartFittedPlan C E hm hV hVsub R₀).working :=
    (S.request 0).symm.trans hR₀
  have hsub : R'.ordinary.larger ⊆
      (initialChartFittedPlan C E hm hV hVsub R₀).working.ordinary.larger := by
    rw [← hR, hord]
  have hkeep := initialChartFittedPlan_keeps C E hm hV hVsub R₀ R' hsub
  obtain ⟨ms, hms0, hmsb, hfam⟩ := fittedFamily_continue_sidePower C hm E hV hVsub S R' hext
    (fun q sign j z hz => by
      rw [hord]
      exact ((S.family.test q).room_ordinary_range hz).2) hkeep hS.2
  refine ⟨(initialChartFittedPlan C E hm hV hVsub R').working,
    (initialChartFittedPlan C E hm hV hVsub R').refines,
    fittedPlan_later C hm E hV hVsub hext,
    fittedPlan_fits C hm E hV hVsub R R' hfits,
    fittedPlan_joins C hm E hV hVsub R',
    (initialChartFittedPlan C E hm hV hVsub R').collar_window,
    ms, hms0, hmsb, fun shift hs => ?_⟩
  obtain ⟨S', hex, hfl, hsucc, hkept, hclock, hphase, hstarts, hpower⟩ := hfam shift hs
  exact ⟨S', hex, hfl, hsucc, hkept, hclock, hphase,
    fittedFamily_certified C hm E hV hVsub S' hstarts,
    fittedFamily_growthAt C hm E hV hVsub S' R'
      (initialChartFittedPlan C E hm hV hVsub R').refines, hpower⟩

/-- Certified families continue uniformly when a later request keeps their
ordinary room, with the same request-level growth on the family and histories.
Source: 03-separation.tex:1211 to 1299. -/
theorem fittedFamily_successors :
    CertifiedSuccessorGrowthClause (fittedAvailability C hm E hV hVsub) 2
      (requestGrowthBound E) (fittedFamilyCertified C hm E hV hVsub) := by
  intro R S hS R' hext _ hord hfits _
  obtain ⟨W, paid, later, fits, joins, window, ms, nonnegative, backstep, family⟩ :=
    fittedFamily_successors_sidePower C hm E hV hVsub R S hS R' hext hord hfits
  refine ⟨W, paid, later, fits, joins, window, ms, nonnegative, backstep, fun shift sufficient => ?_⟩
  obtain ⟨T, exactHistory, floor, next, kept, clock, phase, certified, growth, _⟩ := family shift sufficient
  exact ⟨T, exactHistory, floor, next, kept, clock, phase, certified, growth⟩

/-- The certified rebase to a smaller ordinary room retains the same
side powers on the actual original paths.
Source: 02-flags.tex:602 to 634; 03-separation.tex:91 to 112 and 1211–1299. -/
theorem fittedFamily_rebase_sidePower
    (R : PacketRequest m n k b)
    (S : SelectedHistoryFamily (fittedAvailability C hm E hV hVsub) 2 R)
    (hS : fittedFamilyCertified C hm E hV hVsub R S)
    (R' : PacketRequest m n k b) (hext : LaterRequestExtension R R')
    (hval : ∀ q sign j z, z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ R'.ordinary.larger)
    (hfit : OrdinaryRoomFits (initialChartCore C hm E V hV hVsub) (R.withRoom R'.ordinary) R') :
    ∃ W : PacketRequest m n k b,
      R'.Refines W ∧ LaterRequestExtension R W ∧
      OrdinaryRoomFits (initialChartCore C hm E V hV hVsub) (R.withRoom R'.ordinary) W ∧
      W.retainedJoins = R'.retainedJoins ∧ R'.collarWindowConstant ≤ W.collarWindowConstant ∧
      ∃ minShift : ℝ, 0 ≤ minShift ∧ W.backstep ≤ R.backstep + minShift ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ T : SelectedHistoryFamily (fittedAvailability C hm E hV hVsub) 2 W,
        T.Exact ∧ T.StartFloor ∧ S.Successor shift T ∧ ExpressionsKept S.family T.family ∧
        (∃ t ∈ T.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase T.family ∧ fittedFamilyCertified C hm E hV hVsub W T ∧
        T.GrowthAt R' (requestGrowthBound E) ∧
        (∀ q, (T.family.test q).geometry.sidePower = (S.family.test q).geometry.sidePower) := by
  obtain ⟨R₀, hR₀⟩ :=
    (fittedAvailability_selected C hm E hV hVsub (S.history 0)).2.2
  have hR : R = (initialChartFittedPlan C E hm hV hVsub R₀).working :=
    (S.request 0).symm.trans hR₀
  have hsub : R'.ordinary.larger ⊆ R.ordinary.larger := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsub, -⟩ := hext.1
    exact hsub
  have hkeep := initialChartFittedPlan_keeps C E hm hV hVsub R₀ R'
    (by rw [← hR]; exact hsub)
  obtain ⟨ms, hms0, hmsb, hfam⟩ := fittedFamily_continue_sidePower C hm E hV hVsub S R' hext
    hval hkeep hS.2
  refine ⟨(initialChartFittedPlan C E hm hV hVsub R').working,
    (initialChartFittedPlan C E hm hV hVsub R').refines,
    fittedPlan_later C hm E hV hVsub hext,
    fittedPlan_fits C hm E hV hVsub (R.withRoom R'.ordinary) R' hfit,
    fittedPlan_joins C hm E hV hVsub R',
    (initialChartFittedPlan C E hm hV hVsub R').collar_window,
    ms, hms0, hmsb, fun shift hs => ?_⟩
  obtain ⟨S', hex, hfl, hsucc, hkept, hclock, hphase, hstarts, hpower⟩ := hfam shift hs
  exact ⟨S', hex, hfl, hsucc, hkept, hclock, hphase,
    fittedFamily_certified C hm E hV hVsub S' hstarts,
    fittedFamily_growthAt C hm E hV hVsub S' R'
      (initialChartFittedPlan C E hm hV hVsub R').refines, hpower⟩

/-- A certified family can also be rebased to a smaller ordinary room that
contains its old test values and fits the later request.
Source: 03-separation.tex:91 to 112 and 1211–1299. -/
theorem fittedFamily_rebase :
    CertifiedRebaseClause (fittedAvailability C hm E hV hVsub) 2
      (requestGrowthBound E) (fittedFamilyCertified C hm E hV hVsub) := by
  intro R S hS R' hext _ hval hfit _
  obtain ⟨W, paid, later, fits, joins, window, ms, nonnegative, backstep, family⟩ :=
    fittedFamily_rebase_sidePower C hm E hV hVsub R S hS R' hext hval hfit
  refine ⟨W, paid, later, fits, joins, window, ms, nonnegative, backstep, fun shift sufficient => ?_⟩
  obtain ⟨T, exactHistory, floor, next, kept, clock, phase, certified, growth, _⟩ := family shift sufficient
  exact ⟨T, exactHistory, floor, next, kept, clock, phase, certified, growth⟩

#print axioms fittedFamily_successors_sidePower
#print axioms fittedFamily_rebase_sidePower

end Hilbert16.TerminalAtlas.InitialChartData
