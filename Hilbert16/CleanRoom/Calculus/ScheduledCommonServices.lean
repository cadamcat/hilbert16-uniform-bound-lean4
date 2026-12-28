import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ChartBarrier
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.PreparedWindowBandSeams
import Hilbert16.CleanRoom.Calculus.PreparedWindowComparisonAtCut
import Hilbert16.CleanRoom.Calculus.PreparedWindowSchedules
import Hilbert16.CleanRoom.Calculus.PreparedWindowSelectedEquationReads
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ReservedWindowFrameLead
import Hilbert16.CleanRoom.Calculus.ScheduledCommonBranches
import Hilbert16.CleanRoom.Calculus.ScheduledCommonEquations
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.TrialBandReads
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowServiceStarts
import Hilbert16.CleanRoom.Calculus.WindowServiceTrialOrder
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.ExactZeroCharts.PacketRequestWitness
import Hilbert16.OrdinaryPacketPackages.Affine.Words
/-! # The common geometry for the two branch readings

Use the old frame at its identifying order. For each word order take
a common lead through the equation and side requests and read them on
the fixed ordinary room. Their working backsteps are chosen last.
Source: `03-separation.tex:91–147,191–205`, `04-calculus.tex:46–77,795–939`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SheetGraph

open Set Hilbert16.Blueprint JointGrowth

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {X : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P}
  {weight w p outer : ℝ} {near : Set (ComplexSpace (n + q))}

set_option maxHeartbeats 3700000 in
theorem commonBranchServices (G : SheetGraph X L weight)
    (fixed : CommonFrameRooms V near) (equations : CommonEquationSelections S V)
    (marks : G.old = V.mark) (wide : G.power = V.power) (order : V.order ≤ G.order)
    (weight0 : 0 ≤ w) (strict : outer < p) (top : p ≤ 4) (low : 2 ≤ p) :
    G.CommonBranchServices w p outer := by
  classical
  obtain ⟨real, _, ray, upper, upper0, through⟩ := fixed
  obtain ⟨cap, pos, U, below, opened, centre, plans⟩ := equations upper upper0
  let base := (ExactZeroCharts.packet_request_nonempty m (n + q) k (Fin.append b u)).some.ordinary
  have inside : Blueprint.complexify (Fin.append b u) ∈ base.larger :=
    base.closure_inside (subset_closure base.contains_germ)
  let common := (U ∩ near) ∩ base.larger
  refine ⟨cap, common, pos, (opened.inter real.opened).inter base.larger_open,
    ⟨⟨centre, real.contains⟩, inside⟩, fun words => ?_⟩
  obtain ⟨paid, model, leads, leads0, selected⟩ := plans words
  let rep (c : Fin q) := { model c with maximumJoinEpsilon := cap, maximumJoinEpsilon_positive := pos }
  let seed := windowWordRequest m k (Fin.append b u) words paid 0 Finset.univ pos
  let keys : Fin q ⊕ Fin 2 → PacketRequest m (n + q) k (Fin.append b u) :=
    Sum.elim rep (Fin.cases (jointReadRequest seed) (fun _ => sideRequest 0 pos))
  have caps (key : Fin q ⊕ Fin 2) (j : Fin m) : (keys key).maximumJoinEpsilon j = cap j := by
    cases key with
    | inl c => rfl
    | inr i => fin_cases i <;> rfl
  have read (key : Fin q ⊕ Fin 2) :
      ∃ jets, WindowServesRoomsWith V.chart V.mark G.order V.power near ray jets (keys key) := by
    obtain ⟨jets, serve⟩ := through (max (keys key).jetOrder (keys key).taylorOrder)
    exact ⟨jets, (serve V.power V.room le_rfl _ (le_max_left _ _) (le_max_right _ _)
      (fun j => (caps key j).trans_le (below j))).raiseTrialOrder order⟩
  choose jets serviced using read
  obtain ⟨back, back0, atFrame⟩ :=
    exists_reservedWindowFrameLead Finset.univ keys (fun _ => near) jets (fun key _ => serviced key)
  let span := max (∑ c, leads c) back + 1
  let step := max ((∑ _ : Fin q, back) + back) back
  have span0 : 0 < span := by
    dsimp [span]
    linarith [le_max_right (∑ c, leads c) back]
  refine ⟨span, step, jets (.inr 0) + ∑ c, jets (.inl c), max (jets (.inr 1)) 7,
    span0, back0.trans (le_max_right _ _), fun β => ?_⟩
  let Q := windowWordRequest m k (Fin.append b u) words paid β Finset.univ pos
  refine ⟨Q, (lt_add_one β).trans_le (le_max_right _ _), fun j => ⟨Finset.mem_univ _, le_rfl⟩,
    fun _ short => Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mpr short, ?_⟩
  obtain ⟨request, into, classOf, exactAngles, fit, reserved⟩ := selected β
  choose reserve reserve0 paidLead angular using reserved
  let reference (c : Fin q) := (request c).familyAdmission (reserve c) (reserve0 c)
  have same (c : Fin q) : (keys (.inl c)).SameBeforeCeiling (reference c) := by
    have first : (keys (.inl c)).SameBeforeCeiling (model c) :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact first.trans ((classOf c).trans (sameBeforeCeiling_withBackstep _ _ _))
  choose sides _ frames using fun c => atFrame (.inl c) (Finset.mem_univ _) (reference c)
    (same c) (fun j => (exactAngles c j).le)
  have firstSame : (keys (.inr 0)).SameBeforeCeiling (jointReadRequest Q) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨side₀, _, first⟩ := atFrame (.inr 0) (Finset.mem_univ _) (jointReadRequest Q) firstSame
    (fun _ => le_rfl)
  let QSide := sideRequest (k := k) (b := Fin.append b u) Q.backstep pos
  have sideSame : (keys (.inr 1)).SameBeforeCeiling QSide :=
    sideRequest_sameBeforeCeiling 0 Q.backstep pos pos
  obtain ⟨sideI, _, served⟩ := atFrame (.inr 1) (Finset.mem_univ _) QSide sideSame (fun _ => le_rfl)
  have backI : Q.backstep ≤ QSide.backstep := (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
  have depthI : 7 ≤ QSide.taylorOrder := le_max_right _ _
  let shape := LeftSlack.blockShape_of_saturated S.contextData.regime.flag_saturated
  obtain ⟨service, eqRoom, eqJets, sideRoom, sideJets⟩ :=
    preparedWindowBranchServices_of_selectedReads (S := S) (W := V.toWideChart) Q shape weight0 strict top low
      G.sharp request into (fun c j _ => exactAngles c j) (fun _ => near) (fun c => jets (.inl c)) sides
      (fun _ => back) leads (fun _ => real.opened) (fun _ => real.contains) (fun _ => back0) leads0
      reserve reserve0 paidLead angular frames real.opened real.contains back0 (WindowServesStartsAt.requestAt first)
      backI depthI (fun _ => le_rfl) real.opened real.contains (WindowServesStartsAt.requestAt served)
  rw [marks, wide]
  refine ⟨service, ?_, eqJets.le, ?_, sideJets.le⟩
  · rw [eqRoom]
    exact fun x hx => ⟨⟨hx.2, hx.1.2⟩, mem_iInter.mpr fun c => ⟨fit c hx.1.1, hx.1.2⟩⟩
  · rw [sideRoom]
    exact fun x hx => ⟨hx.2, hx.1.2⟩

#print axioms commonBranchServices

end Hilbert16.CleanRoom.SheetGraph
