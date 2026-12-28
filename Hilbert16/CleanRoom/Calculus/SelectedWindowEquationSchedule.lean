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
import Hilbert16.CleanRoom.Calculus.PreparedWindowBandSeams
import Hilbert16.CleanRoom.Calculus.PreparedWindowComparisonAtCut
import Hilbert16.CleanRoom.Calculus.PreparedWindowSchedules
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ReservedWindowEquationSchedule
import Hilbert16.CleanRoom.Calculus.TrialBandReads
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # A common window schedule for the selected scalar replies
Source: `03-separation.tex:91–147,191–205`; `04-calculus.tex:34–77,95–122,795–855`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}

/-- Each scalar selects its working class and physical lead for the finite
word set. A later request reads that class at precisely its retained angles. -/
def NativeWindowEquationSelections (S : RealSquarePacketSystem P) (W : WideChart S.context)
    (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (power : ℝ) (words : ℕ) : Prop :=
  ∀ c : Fin q, ∃ needed : ℕ, ∀ paid : ℕ, needed ≤ paid →
      ∃ (representative : PacketRequest m (n + q) k (Fin.append b u)) (cap : Fin m → ℝ) (lead : ℝ),
        (∀ j, 0 < cap j) ∧ 0 ≤ lead ∧
        ∀ (β : ℝ) {angles : Fin m → ℝ} (positive : ∀ j, 0 < angles j), (∀ j, angles j ≤ cap j) →
          let Q := windowWordRequest m k (Fin.append b u) words paid β Finset.univ positive
          ∃ request : PacketRequest m (n + q) k (Fin.append b u), Q.Refines request ∧
            representative.SameBeforeCeiling request ∧ (∀ j, request.maximumJoinEpsilon j = angles j) ∧
              AngularWindowReadWithReserve (S.tuple.core c) W.chart power mark Q request lead

/-- Reserve the equation and side frames at their exact selected classes,
with fixed rooms and jet budgets before the final old requests. -/
theorem exists_nativeWindowEquationServices
    {S : RealSquarePacketSystem P} {W : WideChart S.context}
    (anchors : PacketRegimeWitness C₀)
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} (order7 : 7 ≤ order)
    {power weight₀ power₀ outer : ℝ} (weight0 : 0 ≤ weight₀) (strict : outer < power₀)
    (top : power₀ ≤ 4) (low : 2 ≤ power₀) {depth : RayDepth W.chart}
    (words : ℕ) (frameCap : Fin m → ℝ) (frameCap0 : ∀ j, 0 < frameCap j)
    (frame : ∀ R : PacketRequest m (n + q) k (Fin.append b u), (∀ j, R.maximumJoinEpsilon j ≤ frameCap j) →
      ∃ (near : Set (ComplexSpace (n + q))) (jets : ℕ), IsOpen near ∧ complexify (Fin.append b u) ∈ near ∧
        WindowServesRoomsWith W.chart mark order power near depth jets R)
    (native : NativeWindowEquationSelections S W mark power words) :
    ∃ (paidOrder : ℕ) (cap : Fin m → ℝ), (∀ j, 0 < cap j) ∧ ∃ (span step : ℝ), 0 < span ∧ 0 ≤ step ∧
      ∃ (equationRoom sideRoom : Set (ComplexSpace (n + q))) (equationJets sideJets : ℕ),
        ∀ (β : ℝ) {angles : Fin m → ℝ} (positive : ∀ j, 0 < angles j), (∀ j, angles j ≤ cap j) →
          let Q := windowWordRequest m k (Fin.append b u) words paidOrder β Finset.univ positive
          ∃ service : PreparedWindowBranchServices (S := S) (W := W) mark order power weight₀ power₀ outer span step Q,
            service.equationRoom = equationRoom ∧ service.equationJets = equationJets ∧
              service.sideRoom = sideRoom ∧ service.sideJets = sideJets := by
  classical
  choose needed nativeAt using native
  let paid := ∑ c, needed c
  have large (c : Fin q) : needed c ≤ paid :=
    Finset.single_le_sum (fun a _ => Nat.zero_le (needed a)) (Finset.mem_univ c)
  choose representative cap lead cap0 lead0 selected using fun c => nativeAt c paid (large c)
  let normal (j : Fin m) := (∑ c, 1 / cap c j) + 1
  have nonneg (j : Fin m) (c : Fin q) (_ : c ∈ Finset.univ) : 0 ≤ 1 / cap c j :=
    (one_div_pos.mpr (cap0 c j)).le
  have normal0 (j : Fin m) : 0 < normal j :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg (nonneg j)) one_pos
  let ceiling (j : Fin m) := min (frameCap j) (1 / normal j)
  have ceiling0 (j : Fin m) : 0 < ceiling j := lt_min (frameCap0 j) (one_div_pos.mpr (normal0 j))
  have belowNative (c : Fin q) (j : Fin m) : ceiling j ≤ cap c j := by
    have le : 1 / cap c j ≤ normal j :=
      (Finset.single_le_sum (nonneg j) (Finset.mem_univ c)).trans (le_add_of_nonneg_right zero_le_one)
    have inv : 1 / normal j ≤ cap c j := by
      simpa only [one_div_one_div] using one_div_le_one_div_of_le (one_div_pos.mpr (cap0 c j)) le
    exact (min_le_right _ _).trans inv
  let equation (c : Fin q) : PacketRequest m (n + q) k (Fin.append b u) :=
    { representative c with maximumJoinEpsilon := ceiling, maximumJoinEpsilon_positive := ceiling0 }
  let Q := windowWordRequest m k (Fin.append b u) words paid 0 Finset.univ ceiling0
  let requests : Fin q ⊕ Fin 2 → PacketRequest m (n + q) k (Fin.append b u) :=
    Sum.elim equation (Fin.cases (jointReadRequest Q) (fun _ => sideRequest 0 ceiling0))
  have fit (key : Fin q ⊕ Fin 2) (j : Fin m) : (requests key).maximumJoinEpsilon j ≤ frameCap j := by
    cases key with
    | inl c => exact min_le_left _ _
    | inr which => fin_cases which <;> exact min_le_left _ _
  choose rooms jets opened germ served using fun key => frame (requests key) (fit key)
  refine ⟨paid, exists_reservedWindowEquationServices anchors order7 weight0 strict top low
    words paid ceiling ceiling0 requests rooms jets opened germ served
    (PacketRequest.SameBeforeCeiling.refl _) (PacketRequest.SameBeforeCeiling.refl _) lead lead0 ?_⟩
  intro β angles positive below
  choose answer into same retained read using fun c => selected c β positive (fun j => (below j).trans (belowNative c j))
  have kept (c : Fin q) : (requests (.inl c)).SameBeforeCeiling (representative c) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨answer, into, fun c => (kept c).trans (same c), retained, read⟩

/-- Choose the common jet orders before selecting the scalar classes.
Their retained-angle ceilings and the frame ceiling bound the final
request, and the reserved first-band and side frames use the same cuts. -/
theorem preparedWindowBranchSchedule_of_nativeSelections
    {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order J : ℕ} (orders : order ≤ J) (order7 : 7 ≤ order)
    {power weight₀ power₀ outer : ℝ} (weight0 : 0 ≤ weight₀) (strict : outer < power₀)
    (top : power₀ ≤ 4) (low : 2 ≤ power₀) {depth : RayDepth W.chart}
    (words : ℕ) (frameCap : Fin m → ℝ) (frameCap0 : ∀ j, 0 < frameCap j)
    (frame : ∀ R : PacketRequest m (n + q) k (Fin.append b u), (∀ j, R.maximumJoinEpsilon j ≤ frameCap j) →
      ∃ (near : Set (ComplexSpace (n + q))) (jets : ℕ), IsOpen near ∧ complexify (Fin.append b u) ∈ near ∧
        WindowServesRoomsWith W.chart mark order power near depth jets R)
    (native : NativeWindowEquationSelections S W mark power words) :
    PreparedWindowBranchSchedule X room B mark J power weight₀ power₀ outer words Finset.univ := by
  obtain ⟨paidOrder, cap, cap0, span, step, span0, step0, _, _, _, _, selected⟩ :=
    exists_nativeWindowEquationServices anchors order7 weight0 strict top low words frameCap frameCap0 frame native
  refine preparedWindowBranchSchedule_of_selectedServices X anchors room B orders span0 step0 words paidOrder
    Finset.univ cap cap0 ?_
  intro β angles positive below
  obtain ⟨service, _, _, _, _⟩ := selected β positive below
  exact ⟨service⟩

#print axioms exists_nativeWindowEquationServices
#print axioms preparedWindowBranchSchedule_of_nativeSelections

end Hilbert16.CleanRoom
