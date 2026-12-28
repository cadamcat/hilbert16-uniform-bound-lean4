import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ChartBarrier
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.PreparedWindowBandSeams
import Hilbert16.CleanRoom.Calculus.PreparedWindowComparisonAtCut
import Hilbert16.CleanRoom.Calculus.PreparedWindowSchedules
import Hilbert16.CleanRoom.Calculus.PreparedWindowSelectedEquationReads
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ReservedWindowFrameRoom
import Hilbert16.CleanRoom.Calculus.TrialBandReads
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowServiceStarts
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.ExactZeroCharts.PacketRequestWitness
/-! # The finite frame reservation of a window branch schedule
Source: 03-separation.tex:91–147,191–205; 04-calculus.tex:34–77,95–122,795–855.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}

/-- Each selected class fixes its ordinary room and jet budget before
the actual equation, first-band and side requests choose their backsteps. -/
theorem exists_reservedWindowEquationServices
    {S : RealSquarePacketSystem P} {W : WideChart S.context}
    (anchors : PacketRegimeWitness C₀)
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} (order7 : 7 ≤ order)
    {power weight₀ power₀ outer : ℝ} (weight0 : 0 ≤ weight₀) (strict : outer < power₀)
    (top : power₀ ≤ 4) (low : 2 ≤ power₀) {depth : RayDepth W.chart}
    (words paidOrder : ℕ) (angleCap : Fin m → ℝ) (angleCap0 : ∀ j, 0 < angleCap j)
    (representative : Fin q ⊕ Fin 2 → PacketRequest m (n + q) k (Fin.append b u))
    (rooms : Fin q ⊕ Fin 2 → Set (ComplexSpace (n + q))) (jets : Fin q ⊕ Fin 2 → ℕ)
    (opened : ∀ key, IsOpen (rooms key)) (germ : ∀ key, complexify (Fin.append b u) ∈ rooms key)
    (served : ∀ key, WindowServesRoomsWith W.chart mark order power (rooms key) depth (jets key) (representative key))
    (firstClass : (representative (.inr 0)).SameBeforeCeiling
      (jointReadRequest (windowWordRequest m k (Fin.append b u) words paidOrder 0 Finset.univ angleCap0)))
    (sideClass : (representative (.inr 1)).SameBeforeCeiling (sideRequest (b := Fin.append b u) 0 angleCap0))
    (leads : Fin q → ℝ) (leads0 : ∀ c, 0 ≤ leads c)
    (selected : ∀ (β : ℝ) {angles : Fin m → ℝ} (positive : ∀ j, 0 < angles j), (∀ j, angles j ≤ angleCap j) →
      let Q := windowWordRequest m k (Fin.append b u) words paidOrder β Finset.univ positive
      ∃ (request : Fin q → PacketRequest m (n + q) k (Fin.append b u)),
        (∀ c, Q.Refines (request c)) ∧ (∀ c, (representative (.inl c)).SameBeforeCeiling (request c)) ∧
        (∀ c j, (request c).maximumJoinEpsilon j = angles j) ∧
        ∀ c, AngularWindowReadWithReserve (S.tuple.core c) W.chart power mark Q (request c) (leads c)) :
    ∃ (cap : Fin m → ℝ), (∀ j, 0 < cap j) ∧ ∃ (span step : ℝ), 0 < span ∧ 0 ≤ step ∧
      ∃ (equationRoom sideRoom : Set (ComplexSpace (n + q))) (equationJets sideJets : ℕ),
        ∀ (β : ℝ) {angles : Fin m → ℝ} (positive : ∀ j, 0 < angles j), (∀ j, angles j ≤ cap j) →
          let Q := windowWordRequest m k (Fin.append b u) words paidOrder β Finset.univ positive
          ∃ service : PreparedWindowBranchServices (S := S) (W := W) mark order power weight₀ power₀ outer span step Q,
            service.equationRoom = equationRoom ∧ service.equationJets = equationJets ∧
              service.sideRoom = sideRoom ∧ service.sideJets = sideJets := by
  obtain ⟨back, near, frameCap, back0, openNear, baseNear, frameCap0, atFrame⟩ :=
    exists_reservedWindowFrameStarts (Finset.univ : Finset (Fin q ⊕ Fin 2)) representative rooms jets
      (fun key _ => opened key) (fun key _ => germ key) (fun key _ => served key)
  let span := max (∑ c, leads c) back + 1
  let step := max ((∑ _ : Fin q, back) + back) back
  have span0 : 0 < span := by
    dsimp [span]
    have := le_max_right (∑ c, leads c) back
    linarith
  have step0 : 0 ≤ step := back0.trans (le_max_right _ _)
  let cap (j : Fin m) := min (angleCap j) (frameCap j)
  let equations := ((representative (.inr 0)).ordinary.larger ∩ near) ∩
    (⋂ c : Fin q, (representative (.inl c)).ordinary.larger ∩ near)
  let sides := (representative (.inr 1)).ordinary.larger ∩ near
  refine ⟨cap, fun j => lt_min (angleCap0 j) (frameCap0 j), span, step, span0, step0,
    equations, sides, jets (.inr 0) + ∑ c, jets (.inl c), max (jets (.inr 1)) 7, ?_⟩
  intro β angles positive below
  let Q := windowWordRequest m k (Fin.append b u) words paidOrder β Finset.univ positive
  obtain ⟨request, into, workingClass, exactAngles, reserved⟩ := selected β positive (fun j => (below j).trans (min_le_left _ _))
  have frameAngles (j : Fin m) : angles j ≤ frameCap j := (below j).trans (min_le_right _ _)
  choose reserve reserve0 paid angular using reserved
  let reference (c : Fin q) := (request c).familyAdmission (reserve c) (reserve0 c)
  have referenceClass (c : Fin q) : (representative (.inl c)).SameBeforeCeiling (reference c) :=
    (workingClass c).trans (sameBeforeCeiling_withBackstep _ _ _)
  have referenceAngles (c : Fin q) (j : Fin m) : (reference c).maximumJoinEpsilon j ≤ frameCap j :=
    (exactAngles c j).le.trans (frameAngles j)
  choose side frames using fun c => atFrame (.inl c) (Finset.mem_univ _) (reference c) (referenceClass c)
    (referenceAngles c)
  have firstSame : (representative (.inr 0)).SameBeforeCeiling (jointReadRequest Q) :=
    firstClass.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨side₀, first⟩ := atFrame (.inr 0) (Finset.mem_univ _) (jointReadRequest Q) firstSame frameAngles
  let QSide := sideRequest (k := k) (b := Fin.append b u) Q.backstep positive
  have sideSame : (representative (.inr 1)).SameBeforeCeiling QSide :=
    sideClass.trans (sideRequest_sameBeforeCeiling 0 Q.backstep angleCap0 positive)
  obtain ⟨sideI, inside⟩ := atFrame (.inr 1) (Finset.mem_univ _) QSide sideSame frameAngles
  have backI : Q.backstep ≤ QSide.backstep := (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
  have depthI : 7 ≤ QSide.taylorOrder := le_max_right _ _
  let shape := LeftSlack.blockShape_of_saturated anchors.flag_saturated
  obtain ⟨service, eqRoom, eqJets, sideRoom, sideJets⟩ :=
    preparedWindowBranchServices_of_selectedReads Q shape weight0 strict top low order7 request into
      (fun c j _ => exactAngles c j) (fun _ => near) (fun c => jets (.inl c)) side (fun _ => back) leads
      (fun _ => openNear) (fun _ => baseNear) (fun _ => back0) leads0 reserve reserve0 paid angular frames openNear baseNear back0
      (WindowServesStartsAt.requestAt first) backI depthI (fun _ => le_rfl) openNear baseNear
      (WindowServesStartsAt.requestAt inside)
  refine ⟨service, ?_, eqJets, ?_, sideJets⟩
  · have sameRoom (c : Fin q) := (workingClass c).ordinary
    simp only [eqRoom, equations, firstSame.ordinary, sameRoom]
  · simp only [sideRoom, sides, sideSame.ordinary]

/-- Reserve the equation, first-band and side frame classes before
choosing their final backsteps. The exact selected working class of each
native equation supplies its own frame service. -/
theorem preparedWindowBranchSchedule_of_reservedFrame
    {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order J : ℕ} (orders : order ≤ J) (order7 : 7 ≤ order)
    {power weight₀ power₀ outer : ℝ} (weight0 : 0 ≤ weight₀) (strict : outer < power₀)
    (top : power₀ ≤ 4) (low : 2 ≤ power₀) {depth : RayDepth W.chart}
    (words paidOrder : ℕ) (angleCap : Fin m → ℝ) (angleCap0 : ∀ j, 0 < angleCap j)
    (representative : Fin q ⊕ Fin 2 → PacketRequest m (n + q) k (Fin.append b u))
    (rooms : Fin q ⊕ Fin 2 → Set (ComplexSpace (n + q))) (jets : Fin q ⊕ Fin 2 → ℕ)
    (opened : ∀ key, IsOpen (rooms key)) (germ : ∀ key, complexify (Fin.append b u) ∈ rooms key)
    (served : ∀ key, WindowServesRoomsWith W.chart mark order power (rooms key) depth (jets key) (representative key))
    (firstClass : (representative (.inr 0)).SameBeforeCeiling
      (jointReadRequest (windowWordRequest m k (Fin.append b u) words paidOrder 0 Finset.univ angleCap0)))
    (sideClass : (representative (.inr 1)).SameBeforeCeiling (sideRequest (b := Fin.append b u) 0 angleCap0))
    (leads : Fin q → ℝ) (leads0 : ∀ c, 0 ≤ leads c)
    (selected : ∀ (β : ℝ) {angles : Fin m → ℝ} (positive : ∀ j, 0 < angles j), (∀ j, angles j ≤ angleCap j) →
      let Q := windowWordRequest m k (Fin.append b u) words paidOrder β Finset.univ positive
      ∃ (request : Fin q → PacketRequest m (n + q) k (Fin.append b u)),
        (∀ c, Q.Refines (request c)) ∧ (∀ c, (representative (.inl c)).SameBeforeCeiling (request c)) ∧
        (∀ c j, (request c).maximumJoinEpsilon j = angles j) ∧
        ∀ c, AngularWindowReadWithReserve (S.tuple.core c) W.chart power mark Q (request c) (leads c)) :
    PreparedWindowBranchSchedule X room B mark J power weight₀ power₀ outer words Finset.univ := by
  obtain ⟨cap, cap0, span, step, span0, step0, _, _, _, _, selectedAt⟩ :=
    exists_reservedWindowEquationServices anchors order7 weight0 strict top low words paidOrder angleCap angleCap0
      representative rooms jets opened germ served firstClass sideClass leads leads0 selected
  refine preparedWindowBranchSchedule_of_selectedServices X anchors room B orders span0 step0 words paidOrder
    Finset.univ cap cap0 ?_
  intro β angles positive below
  obtain ⟨service, _, _, _, _⟩ := selectedAt β positive below
  exact ⟨service⟩

#print axioms exists_reservedWindowEquationServices
#print axioms preparedWindowBranchSchedule_of_reservedFrame

end Hilbert16.CleanRoom
