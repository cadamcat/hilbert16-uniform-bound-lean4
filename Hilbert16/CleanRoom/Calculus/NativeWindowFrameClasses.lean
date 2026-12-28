import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ChartBarrier
import Hilbert16.CleanRoom.Calculus.NativeWindowFrameClassDefs
import Hilbert16.CleanRoom.Calculus.PreparedWindowBandSeams
import Hilbert16.CleanRoom.Calculus.PreparedWindowComparisonAtCut
import Hilbert16.CleanRoom.Calculus.PreparedWindowSchedules
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ReservedWindowEquationSchedule
import Hilbert16.CleanRoom.Calculus.SelectedWindowEquationSchedule
import Hilbert16.CleanRoom.Calculus.TrialBandReads
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # Window service for the selected finite frame classes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint JointGrowth

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}
  {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ} {depth : RayDepth W.chart}

/-- Choose the common angle ceiling after the finitely many equation,
first-band and side classes have supplied their own ceilings. The ordinary
rooms and jet budgets are fixed before the backstep and final angles.
Source: `03-separation.tex:91–147,191–205`; `04-calculus.tex:34–77,95–122,795–855`. -/
theorem exists_nativeWindowEquationServices_of_frameClasses (anchors : PacketRegimeWitness C₀)
    (order7 : 7 ≤ order) {weight₀ power₀ outer : ℝ} (weight0 : 0 ≤ weight₀) (strict : outer < power₀)
    (top : power₀ ≤ 4) (low : 2 ≤ power₀) (words : ℕ)
    (frame : NativeWindowFrameClasses W mark order power depth)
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
  let ceiling (j : Fin m) := 1 / normal j
  have ceiling0 (j : Fin m) : 0 < ceiling j := one_div_pos.mpr (normal0 j)
  have belowNative (c : Fin q) (j : Fin m) : ceiling j ≤ cap c j := by
    have le : 1 / cap c j ≤ normal j :=
      (Finset.single_le_sum (nonneg j) (Finset.mem_univ c)).trans (le_add_of_nonneg_right zero_le_one)
    simpa only [ceiling, one_div_one_div] using one_div_le_one_div_of_le (one_div_pos.mpr (cap0 c j)) le
  let Q := windowWordRequest m k (Fin.append b u) words paid 0 Finset.univ ceiling0
  let requests : Fin q ⊕ Fin 2 → PacketRequest m (n + q) k (Fin.append b u) :=
    Sum.elim representative (Fin.cases (jointReadRequest Q) (fun _ => sideRequest 0 ceiling0))
  choose frameBase rooms jets frameSame opened germ served using fun key => frame (requests key)
  refine ⟨paid, exists_reservedWindowEquationServices anchors order7 weight0 strict top low
    words paid ceiling ceiling0 frameBase rooms jets opened germ served
    (frameSame (.inr 0)).symm (frameSame (.inr 1)).symm lead lead0 ?_⟩
  intro β angles positive below
  choose answer into same retained read using fun c => selected c β positive (fun j => (below j).trans (belowNative c j))
  exact ⟨answer, into, fun c => (frameSame (.inl c)).symm.trans (same c), retained, read⟩

#print axioms exists_nativeWindowEquationServices_of_frameClasses

end Hilbert16.CleanRoom
