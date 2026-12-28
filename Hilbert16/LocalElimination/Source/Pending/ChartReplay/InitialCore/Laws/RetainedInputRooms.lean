import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.RetainedInputFamily
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.InitialChartDataOf
import Hilbert16.TerminalAtlas.Pending.InitialChartData.Availability
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ChartPlanning
import Hilbert16.TerminalAtlas.Pending.InitialChartData.SelectedFamilyFacts
/-! # Rooms on retained initial chart paths -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.LocalElimination

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.TerminalAtlas
open Hilbert16.OneRateLayers.PathSupply Hilbert16.TerminalAtlas.InitialChartData

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}

theorem initialChartRetainedTestRoom.of_supplied {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {lifts : Bool → Fin m → FlagLift F}
    (supplied : SuppliedTest E T lifts) (rooms : ChartTestRooms E T) :
    initialChartRetainedTestRoom E T := ⟨rooms, supplied.2.2⟩

theorem initialChartRetainedTestRoom.retain {R Q : PacketRequest m n k b}
    {T : PacketTest F n b Q} (room : initialChartRetainedTestRoom E T) (h : R.Refines Q) :
    initialChartRetainedTestRoom E (retainedInputTest T h) := by
  have starts (sign : Bool) (j : Fin m) (u : ℝ)
      (hu : ((T.weaken h).geometry.room sign j).start < u) :
      (T.geometry.room sign j).start < u := by
    rw [T.geometry.common_start]
    exact (T.commonStart_le_weakenCut h).trans_lt hu
  exact ⟨⟨fun s j z hz l => room.1.1 s j z (T.weaken_domain_subset h hz) l,
    fun s j u hu => room.1.2.1 s j u (starts s j u hu), room.1.2.2.1,
    fun s j hj u hu => room.1.2.2.2 s j hj u (starts s j u hu)⟩, room.2⟩

/-- At the initial chart the requested response is available throughout
the chart rooms. A history still carries its own chart-path context.
Source: `03-separation.tex:91–112`, `04-calculus.tex:46–77,108–133,663–673`. -/
def initialChartRetainedData (C : RealFlagCoordinates F n b) (hm : 0 < m)
    (E : FlagChartExtension C) :
    PacketData (initialChartCore C hm E C.freeDomain C.free_open subset_rfl) :=
  initialChartRoomData C hm E

/-- The certified fitted families carry the selected room at each of their
members, including the rebased families furnished by the forward production.
Source: 03-separation.tex:91–112,413–433; 04-calculus.tex:34–77. -/
theorem initialChartRetainedRoom_of_selectedFamily (C : RealFlagCoordinates F n b)
    (hm : 0 < m) (E : FlagChartExtension C) {rate : ℝ} {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily (initialChartRetainedData C hm E).availability rate R)
    (q : ℕ) : initialChartRetainedTestRoom E (S.family.test q) := by
  obtain ⟨supplied, rooms⟩ := fittedFamily_members C hm E C.free_open subset_rfl S q
  exact initialChartRetainedTestRoom.of_supplied supplied rooms

/-- At its actual availability, the fitted datum produces independent
anchor tests in the selected room and retains their histories.
Source: 03-separation.tex:91–112; 04-calculus.tex:34–77,663–694. -/
theorem initialChartRetainedData_anchorRooms (C : RealFlagCoordinates F n b)
    (hm : 0 < m) (E : FlagChartExtension C) (R : PacketRequest m n k b)
    (targets : PacketTargets (initialChartCore C hm E C.freeDomain C.free_open subset_rfl)
      ((initialChartRetainedData C hm E).plan R).working) :
    let D := initialChartRetainedData C hm E
    ∃ I : IndependentAnchorTests targets (D.plan R).comparisons,
      D.familyRooms R ℕ I.family ∧ ∃ history : ℕ → D.availability.History, ∀ q,
        (D.availability.state (history q)).request = (D.plan R).working ∧
        HEq ((D.availability.state (history q)).family.test ()) (I.family.test q) ∧
        ((D.availability.state (history q)).evaluation ()).lift = (I.evaluation q).lift := by
  let D := initialChartRetainedData C hm E
  obtain ⟨I, history, agrees⟩ := D.availability.through_anchors R targets
  refine ⟨I, ?_, history, agrees⟩
  intro q
  have selected := fittedAvailability_selected C hm E C.free_open subset_rfl (history q)
  have room := initialChartRetainedTestRoom.of_supplied selected.1 selected.2.1
  obtain ⟨request, test, _⟩ := agrees q
  have transport {R₁ R₂ : PacketRequest m n k b} {T₁ : PacketTest F n b R₁}
      {T₂ : PacketTest F n b R₂} (h : R₁ = R₂) (hT : HEq T₁ T₂)
      (hr : initialChartRetainedTestRoom E T₁) : initialChartRetainedTestRoom E T₂ := by
    subst h
    cases eq_of_heq hT
    exact hr
  exact (transport request test room).1

#print axioms initialChartRetainedData
#print axioms initialChartRetainedRoom_of_selectedFamily
#print axioms initialChartRetainedData_anchorRooms

end Hilbert16.LocalElimination
