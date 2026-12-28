import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularFiniteWindowFit
import Hilbert16.CleanRoom.Calculus.AngularFramedNestedChild
import Hilbert16.CleanRoom.Calculus.AngularScheduledRoomTransport
import Hilbert16.CleanRoom.Calculus.FinitePreparedLeavesCut
import Hilbert16.CleanRoom.Calculus.PreparedChartWindowService
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledLabelWindow
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalEdge
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalInventory
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalMember
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalPhase
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalPlacement
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalWindow
import Hilbert16.CleanRoom.Calculus.ScheduledWindowContinuation
import Hilbert16.CleanRoom.Calculus.ScheduledWindowRecording
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawLocalWindowLift
import Hilbert16.Separation.Pending.UniformTerminalFamily
import Hilbert16.Separation.SuccessorFamilies
/-! # Fitting all terminal visits of one occurrence

The ordinary box and cap may be decreased to meet those of the
other occurrences. All selected replies keep their reserve. At
the new common angles the earlier source records both the seed
and each subsequent terminal step on one datum.
Source: `03-separation.tex:91–112,142–172,1065–1166,1335–1354`,
`04-calculus.tex:34–77,223–241,356–402,505–537,561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K}
  {W : PacketRequest m n k b} {reserve : ℝ} {leaves : Set (Space m)}

structure FittedTerminalMember (V : ServedChart K) (C : PacketCore Tag F n b)
    (W : PacketRequest m n k b) (reserve : ℝ) (leaves : Set (Space m))
    (area : Set (ComplexSpace n)) where
  chart : ServedChart C
  frame : chart.chart = V.chart
  marks : chart.mark = V.mark
  order : chart.order = V.order
  power : chart.power = V.power
  growth : PacketRequest m n k b → ℝ
  scalar : ScheduledScalarData chart.carrier C growth
  seed : scalar.Answer
  common : scalar.working seed = W
  distance : scalar.reserve seed = reserve
  datum : PacketData C
  carrier : datum.carrier = chart.carrier
  rate : datum.uniform_forward_anchors.rateConstant = 2
  register : ScheduledWindowRecording scalar area seed (datum.uniform_forward_anchors.certified (scalar.working seed))
  window : ∃ (depth : RayDepth chart.chart) (jets : ℕ),
    WindowServesRoomsWith chart.chart chart.mark chart.order chart.power area depth jets (scalar.admission seed)
  lag : ℝ
  nonnegative : 0 ≤ lag
  placed : ∀ S : ControlledHistoryFamily datum (scalar.working seed), TerminalStripAt chart area growth S →
    ∀ ell ∈ leaves, TerminalLeafPlacementAtWorkingCut S ell lag

set_option maxHeartbeats 6500000 in
theorem ScheduledTerminalLeaves.fit
    (M : ScheduledTerminalLeaves V C W reserve leaves)
    (finite : leaves.Finite) (joins : W.retainedJoins = ∅)
    (zero : ∀ ell ∈ leaves, ∀ j c, c < ell j → ZeroSubtree C.tree (PacketLabel.child j (prefixCoefficients ell j) c))
    (service : ChartWindowService V) :
    ∃ (U : Set (ComplexSpace n)) (B : OrdinaryRoom n b) (maxAngle : Fin m → ℝ),
      RealNeighbourhood V.chart U ∧ B.larger ⊆ U ∧ (∀ j, 0 < maxAngle j) ∧ WindowBackgroundsIn V.chart U V.order ∧
      ∀ area ⊆ U, RealNeighbourhood V.chart area →
      ∀ (O : OrdinaryRoom n b), O.smaller ⊆ B.smaller → O.larger ⊆ B.larger → O.larger ⊆ area →
      ∀ (cap : Fin m → ℝ) (pos : ∀ j, 0 < cap j), (∀ j, cap j ≤ maxAngle j) →
        Nonempty (FittedTerminalMember V C (scheduledWindowRequest O cap pos W) reserve leaves area) := by
  classical
  letI : Fintype leaves := finite.fintype
  let A := M.scalar
  let used : Finset A.Answer :=
    insert M.seed (Finset.univ.biUnion fun e : leaves => (M.visit e.val e.property).answers)
  have seedUsed : M.seed ∈ used := Finset.mem_insert_self _ _
  obtain ⟨backgrounds, ray, ceilings, positive, rooms⟩ := service
  have serve : ∀ d : ℕ, ∃ (U : Set (ComplexSpace n)) (ceiling : Fin m → ℝ) (jets : ℕ),
      RealNeighbourhood V.chart U ∧ (∀ j, 0 < ceiling j) ∧
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ d → Q.taylorOrder ≤ d →
        (∀ j, Q.maximumJoinEpsilon j ≤ ceiling j) →
        WindowServesRoomsWith V.chart V.mark V.order V.power U ray jets Q := by
    intro d
    obtain ⟨U, jets, real, fits⟩ := rooms d
    exact ⟨U, ceilings d, jets, real, positive d, fits V.power V.room le_rfl⟩
  obtain ⟨U, B, maxAngle, jets, sub, low, real, within, positive, bg, fitted⟩ :=
    A.windowFit M.seed used M.source (backgrounds V.order) serve
  refine ⟨U, B, maxAngle, real, within, positive, bg, ?_⟩
  intro area small realArea O smallO largeO inArea cap pos below
  let P := A.withAngularCap M.shape cap pos
  have contained (h) (mem : h ∈ used) : O.larger ⊆ (A.working h).ordinary.larger :=
    largeO.trans (fitted h mem).2.1
  have rebox (h) (mem : h ∈ used) :
      ∃ x, A.working x = (A.working h).withRoom O ∧ A.reserve x = A.reserve h :=
    M.rebox h O (smallO.trans (fitted h mem).1) (contained h mem)
  let map (h : A.Answer) : P.Answer := if mem : h ∈ used then (rebox h mem).choose else h
  have work (h) (mem : h ∈ used) :
      P.working (map h) = scheduledWindowRequest O cap pos (A.working h) := by
    change (A.working (map h)).lowerAngles cap pos = _
    rw [show map h = (rebox h mem).choose from dite_eq_left mem, (rebox h mem).choose_spec.1]
    rfl
  have distance : P.reserve (map M.seed) = reserve := by
    change A.reserve (map M.seed) = reserve
    rw [show map M.seed = (rebox M.seed seedUsed).choose from dite_eq_left seedUsed]
    exact (rebox M.seed seedUsed).choose_spec.2.trans M.distance
  have common : P.working (map M.seed) = scheduledWindowRequest O cap pos W := by
    rw [work _ seedUsed, show A.working M.seed = W from M.common]
  have areaM : RealNeighbourhood M.chart.chart area := M.frame.symm ▸ realArea
  have bgM : WindowBackgroundsIn M.chart.chart area M.chart.order := by
    rw [M.frame, M.order]
    exact bg.on_subset small
  obtain ⟨D, carrier, rate, tails, records⟩ :=
    M.produce cap pos (fun j => (below j).trans (low j)) area (small.trans sub) areaM
  have fits (h) (mem : h ∈ used) : (P.working (map h)).ordinary.larger ⊆ area := by
    rw [work h mem]
    exact inArea
  have windows (h) (mem : h ∈ used) :
      ∃ (depth : RayDepth M.chart.chart) (j : ℕ),
        WindowServesRoomsWith M.chart.chart M.chart.mark M.chart.order M.chart.power area depth j
          (P.admission (map h)) := by
    rw [M.frame, M.marks, M.order, M.power]
    refine ⟨ray, jets, ((fitted h mem).2.2 (P.admission (map h)) ?_ ?_ ?_).monoRoom small⟩
    · change (P.working (map h)).jetOrder = (A.working h).jetOrder
      rw [work _ mem]
      rfl
    · change (P.working (map h)).taylorOrder = (A.working h).taylorOrder
      rw [work _ mem]
      rfl
    · intro j
      exact (min_le_right _ _).trans (below j)
  have fixed (h) (mem : h ∈ used) (phase : [] ∈ (P.working (map h)).derivatives) :
      FixedWindowAdvance M.chart area D P (map h) := by
    obtain ⟨depth, j, service⟩ := windows h mem
    exact ScheduledWindowRecording.fixedAdvance M.chart area D P (map h) phase areaM D.regime bgM service
      (records (map h) (fits h mem))
  have read (e : leaves) : ∃ lag : ℝ, 0 ≤ lag ∧
      ∀ S : ControlledHistoryFamily D (P.working (map M.seed)), TerminalStripAt M.chart area M.growth S →
        TerminalLeafPlacementAtWorkingCut S e.val lag := by
    let original := M.visit e.val e.property
    have mem (h) (found : h ∈ original.answers) : h ∈ used :=
      Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, found⟩)
    let moved := original.onWindow map O cap pos (fun h f => work h (mem h f)) (fun h f => contained h (mem h f))
    obtain ⟨K', compact, atK, last⟩ := M.rooms _ e.property
    refine moved.val.placed (by rw [common]; exact joins) (zero _ e.property) tails ?_ K' compact ?_ last
    · intro x found
      obtain ⟨h, old, rfl⟩ := moved.property x found
      exact fixed h (mem h old)
    · rw [common]
      have r : O.larger ⊆ (A.working M.seed).ordinary.larger := contained _ seedUsed
      rw [show A.working M.seed = W from M.common] at r
      exact r.trans atK
  choose lag nonnegative place using read
  obtain ⟨bound, above⟩ := (Set.finite_range lag).bddAbove
  refine ⟨⟨M.chart, M.frame, M.marks, M.order, M.power, M.growth, P, map M.seed, common, distance,
    D, carrier, rate, records _ (fits _ seedUsed), windows _ seedUsed, max 0 bound, le_max_left _ _, ?_⟩⟩
  intro S state ell he
  exact (place ⟨ell, he⟩ S state).mono ((above (Set.mem_range_self _)).trans (le_max_right _ _))

#print axioms ScheduledTerminalLeaves.fit

end Hilbert16.CleanRoom.Route
