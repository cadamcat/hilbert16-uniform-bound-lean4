import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchPointReads
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.NativeWindowFrameClassDefs
import Hilbert16.CleanRoom.Calculus.NativeWindowFrameClasses
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedBeforeFringe
import Hilbert16.CleanRoom.Calculus.PreparedSheetReference
import Hilbert16.CleanRoom.Calculus.PreparedWindowBranchReadPlan
import Hilbert16.CleanRoom.Calculus.PreparedWindowComparisonAtCut
import Hilbert16.CleanRoom.Calculus.PreparedWindowSchedules
import Hilbert16.CleanRoom.Calculus.SelectedWindowEquationSchedule
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowBandReads
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowSideReads
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # Branch point reads using the fixed rooms of the selected equations
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,795–855`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}

/-- Point reads at the later cut of one actual finite old request. -/
def WindowBranchReadsOnRequest {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (J : ℕ) (power weight₀ power₀ outer : ℝ)
    (Q : PacketRequest m (n + q) k (Fin.append b u)) (V : Set (Space n)) (jets : ℕ) (reserve : ℝ) : Prop :=
  ∃ (side : ℝ) (join : Fin m → ℝ),
    (∀ j, 0 < join j ∧ (j ∈ Q.retainedJoins → Q.maximumJoinEpsilon j ≤ 16 * join j)) ∧
    ∀ (R : PacketRequest m n k b), R.backstep + reserve < Q.backstep →
      side ≤ R.minimumSideWeight → (∀ j, R.maximumJoinEpsilon j ≤ join j) →
      ∀ {ι : Type} (A : ControlledPacketTests F b R ι) {nonnegative : 0 ≤ reserve}
        (prepared : PreparedBeforeData A reserve nonnegative),
        jets ≤ R.jetOrder → jets ≤ R.taylorOrder → (∀ i, TunedFreeRules (A.test i).path) →
        Nonempty (OrdinaryTaylorControl A R.taylorOrder) →
        ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) → prepared.RetainsFringe →
          BranchPointReads X room B mark Q J weight₀ power₀ outer V 0 A

/-- One point-reading request with a specified type of earlier reference. -/
def WindowBranchReadsUsing {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (J : ℕ) (power weight₀ power₀ outer : ℝ)
    (Reference : {R : PacketRequest m n k b} → {ι : Type} → ControlledPacketTests F b R ι →
      (r : ℝ) → 0 ≤ r → Type)
    (Q : PacketRequest m (n + q) k (Fin.append b u)) (V : Set (Space n)) (jets : ℕ) (reserve : ℝ) : Prop :=
  ∃ (side : ℝ) (join : Fin m → ℝ),
    (∀ j, 0 < join j ∧ (j ∈ Q.retainedJoins → Q.maximumJoinEpsilon j ≤ 16 * join j)) ∧
    ∀ (R : PacketRequest m n k b), R.backstep + reserve < Q.backstep →
      side ≤ R.minimumSideWeight → (∀ j, R.maximumJoinEpsilon j ≤ join j) →
      ∀ {ι : Type} (A : ControlledPacketTests F b R ι) {nonnegative : 0 ≤ reserve}
        (prepared : Reference A reserve nonnegative),
        jets ≤ R.jetOrder → jets ≤ R.taylorOrder → (∀ i, TunedFreeRules (A.test i).path) →
        Nonempty (OrdinaryTaylorControl A R.taylorOrder) →
        ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
          BranchPointReads X room B mark Q J weight₀ power₀ outer V 0 A


/-- Point reads at the later cut of one actual finite old request. -/
def WindowBranchReadsOnRequestWithReference {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (J : ℕ) (power weight₀ power₀ outer : ℝ)
    (Q : PacketRequest m (n + q) k (Fin.append b u)) (V : Set (Space n)) (jets : ℕ) (reserve : ℝ) : Prop :=
  WindowBranchReadsUsing X room B mark J power weight₀ power₀ outer (@PreparedSheetReference m n k F b) Q V jets reserve

/-- A point read over the explicit angular reference also serves the full
prepared family when its reading fringes are given. -/
theorem WindowBranchReadsOnRequestWithReference.of_prepared
    {S : RealSquarePacketSystem P} {W : WideChart S.context} {X : WideSquare S W}
    {room : CoreRoom X.square} {B : RealOrdinaryBranch room.problem}
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {J : ℕ} {power weight₀ power₀ outer : ℝ}
    {Q : PacketRequest m (n + q) k (Fin.append b u)} {V : Set (Space n)} {jets : ℕ} {reserve : ℝ}
    (read : WindowBranchReadsOnRequestWithReference X room B mark J power weight₀ power₀ outer Q V jets reserve) :
    WindowBranchReadsOnRequest X room B mark J power weight₀ power₀ outer Q V jets reserve := by
  obtain ⟨side, join, positive, reads⟩ := read
  refine ⟨side, join, positive, fun R short weight joinLe ι A nonnegative prepared jet taylor tuned control inner less powers fringe => ?_⟩
  exact reads R short weight joinLe A (prepared.toSheetReference fringe) jet taylor tuned control inner less powers

/-- A fixed pair of native equation and side rooms gives one real
point-reading room and one jet budget for every backstep of the work. -/
theorem exists_preparedWindowBranchReads_of_fixedServices_withReference
    {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order J : ℕ} (orders : order ≤ J)
    {power weight₀ power₀ outer span step reserve : ℝ} (span0 : 0 < span) (step0 : 0 ≤ step)
    (enough : span + step + 1 < reserve) (words paidOrder : ℕ) (held : Finset (Fin m))
    (cap : Fin m → ℝ) (cap0 : ∀ j, 0 < cap j)
    {equationRoom sideRoom : Set (ComplexSpace (n + q))} {equationJets sideJets : ℕ}
    (selected : ∀ (β : ℝ) {angles : Fin m → ℝ} (positive : ∀ j, 0 < angles j), (∀ j, angles j ≤ cap j) →
      let Q := windowWordRequest m k (Fin.append b u) words paidOrder β held positive
      ∃ service : PreparedWindowBranchServices (S := S) (W := W) mark order power weight₀ power₀ outer span step Q,
        service.equationRoom = equationRoom ∧ service.equationJets = equationJets ∧
          service.sideRoom = sideRoom ∧ service.sideJets = sideJets) :
    ∃ (V : Set (Space n)) (jets : ℕ), IsOpen V ∧ b ∈ V ∧
      ∀ (β : ℝ) {angles : Fin m → ℝ} (positive : ∀ j, 0 < angles j), (∀ j, angles j ≤ cap j) →
        let Q := windowWordRequest m k (Fin.append b u) words paidOrder β held positive
        WindowBranchReadsOnRequestWithReference X room B mark J power weight₀ power₀ outer Q V jets reserve := by
  obtain ⟨sample, eqR, _, eqI, _⟩ := selected 0 cap0 (fun _ => le_rfl)
  obtain ⟨V, opened, germ, atClass⟩ :=
    exists_preparedWindowBranchReadForClass_withReference (mark := mark) (power := power) (weight₀ := weight₀)
      (power₀ := power₀) (outer := outer) X anchors room B orders
      (eqR ▸ sample.equationOpen) (eqR ▸ sample.equationBase) (eqI ▸ sample.sideOpen) (eqI ▸ sample.sideBase)
  obtain ⟨jets, read⟩ := atClass equationJets sideJets span0 step0 enough
  refine ⟨V, jets, opened, germ, fun β angles positive below => ?_⟩
  let Q := windowWordRequest m k (Fin.append b u) words paidOrder β held positive
  obtain ⟨service, eqRoom, eqJets, sideRoomEq, sideJetsEq⟩ := selected β positive below
  have equations : JointWindowBandReadsIn W.chart mark order power (fun c => S.tuple.core c) Q service.equationSide
      service.equationBack service.equationJoins equationJets equationRoom service.equationLead := by
    rw [← eqRoom, ← eqJets]
    exact service.equationReads
  have inside : WindowInsideSideIn W.chart mark order power weight₀ power₀ outer Q.maximumJoinEpsilon
      service.sideWeight service.sideLead sideJets service.sideBackstep sideRoom := by
    rw [← sideRoomEq, ← sideJetsEq]
    exact service.sideReads
  exact read Q equations service.equationAngles inside service.sideFits service.equationBackFits
    service.sideLeadFits service.equationSpan service.sideSpan

/-- The point reader on the full prepared family. -/
theorem exists_preparedWindowBranchReads_of_fixedServices
    {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order J : ℕ} (orders : order ≤ J)
    {power weight₀ power₀ outer span step reserve : ℝ} (span0 : 0 < span) (step0 : 0 ≤ step)
    (enough : span + step + 1 < reserve) (words paidOrder : ℕ) (held : Finset (Fin m))
    (cap : Fin m → ℝ) (cap0 : ∀ j, 0 < cap j)
    {equationRoom sideRoom : Set (ComplexSpace (n + q))} {equationJets sideJets : ℕ}
    (selected : ∀ (β : ℝ) {angles : Fin m → ℝ} (positive : ∀ j, 0 < angles j), (∀ j, angles j ≤ cap j) →
      let Q := windowWordRequest m k (Fin.append b u) words paidOrder β held positive
      ∃ service : PreparedWindowBranchServices (S := S) (W := W) mark order power weight₀ power₀ outer span step Q,
        service.equationRoom = equationRoom ∧ service.equationJets = equationJets ∧
          service.sideRoom = sideRoom ∧ service.sideJets = sideJets) :
    ∃ (V : Set (Space n)) (jets : ℕ), IsOpen V ∧ b ∈ V ∧
      ∀ (β : ℝ) {angles : Fin m → ℝ} (positive : ∀ j, 0 < angles j), (∀ j, angles j ≤ cap j) →
        let Q := windowWordRequest m k (Fin.append b u) words paidOrder β held positive
        WindowBranchReadsOnRequest X room B mark J power weight₀ power₀ outer Q V jets reserve := by
  obtain ⟨V, jets, opened, germ, read⟩ :=
    exists_preparedWindowBranchReads_of_fixedServices_withReference X anchors room B orders span0 step0 enough
      words paidOrder held cap cap0 selected
  exact ⟨V, jets, opened, germ, fun β {angles} positive bounded => (read β positive bounded).of_prepared⟩

/-- The selected native replies serve the class on a room and jet budget
fixed before the old backstep and retained angles are given. -/
theorem exists_preparedWindowBranchReads_of_nativeFrameClasses_withReference
    {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order J : ℕ} (orders : order ≤ J) (order7 : 7 ≤ order)
    {power weight₀ power₀ outer : ℝ} (weight0 : 0 ≤ weight₀) (strict : outer < power₀)
    (top : power₀ ≤ 4) (low : 2 ≤ power₀) {depth : RayDepth W.chart}
    (words : ℕ) (frame : NativeWindowFrameClasses W mark order power depth)
    (native : NativeWindowEquationSelections S W mark power words) :
    ∃ (cap : Fin m → ℝ), (∀ j, 0 < cap j) ∧ ∃ (reserve : ℝ) (paidOrder : ℕ), 0 ≤ reserve ∧
      ∃ (V : Set (Space n)) (jets : ℕ), IsOpen V ∧ b ∈ V ∧
        ∀ (β : ℝ) {angles : Fin m → ℝ} (positive : ∀ j, 0 < angles j), (∀ j, angles j ≤ cap j) →
          let Q := windowWordRequest m k (Fin.append b u) words paidOrder β Finset.univ positive
          WindowBranchReadsOnRequestWithReference X room B mark J power weight₀ power₀ outer Q V jets reserve := by
  obtain ⟨paidOrder, cap, cap0, span, step, span0, step0, _, _, _, _, selected⟩ :=
    exists_nativeWindowEquationServices_of_frameClasses anchors order7 weight0 strict top low words frame native
  have enough : span + step + 1 < span + step + 2 := by linarith
  exact ⟨cap, cap0, span + step + 2, paidOrder, by positivity,
    exists_preparedWindowBranchReads_of_fixedServices_withReference X anchors room B orders span0 step0 enough
      words paidOrder Finset.univ cap cap0 selected⟩

/-- The selected native replies on the full prepared family. -/
theorem exists_preparedWindowBranchReads_of_nativeFrameClasses
    {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order J : ℕ} (orders : order ≤ J) (order7 : 7 ≤ order)
    {power weight₀ power₀ outer : ℝ} (weight0 : 0 ≤ weight₀) (strict : outer < power₀)
    (top : power₀ ≤ 4) (low : 2 ≤ power₀) {depth : RayDepth W.chart}
    (words : ℕ) (frame : NativeWindowFrameClasses W mark order power depth)
    (native : NativeWindowEquationSelections S W mark power words) :
    ∃ (cap : Fin m → ℝ), (∀ j, 0 < cap j) ∧ ∃ (reserve : ℝ) (paidOrder : ℕ), 0 ≤ reserve ∧
      ∃ (V : Set (Space n)) (jets : ℕ), IsOpen V ∧ b ∈ V ∧
        ∀ (β : ℝ) {angles : Fin m → ℝ} (positive : ∀ j, 0 < angles j), (∀ j, angles j ≤ cap j) →
          let Q := windowWordRequest m k (Fin.append b u) words paidOrder β Finset.univ positive
          WindowBranchReadsOnRequest X room B mark J power weight₀ power₀ outer Q V jets reserve := by
  obtain ⟨cap, cap0, reserve, paid, nonnegative, V, jets, opened, germ, read⟩ :=
    exists_preparedWindowBranchReads_of_nativeFrameClasses_withReference X anchors room B orders order7
      weight0 strict top low words frame native
  exact ⟨cap, cap0, reserve, paid, nonnegative, V, jets, opened, germ,
    fun β {angles} positive bounded => (read β positive bounded).of_prepared⟩

/-- Reserve the same real reading room when the frame uses one common angle ceiling. -/
theorem exists_preparedWindowBranchReads_of_nativeSelections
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
    ∃ (cap : Fin m → ℝ), (∀ j, 0 < cap j) ∧ ∃ (reserve : ℝ) (paidOrder : ℕ), 0 ≤ reserve ∧
      ∃ (V : Set (Space n)) (jets : ℕ), IsOpen V ∧ b ∈ V ∧
        ∀ (β : ℝ) {angles : Fin m → ℝ} (positive : ∀ j, 0 < angles j), (∀ j, angles j ≤ cap j) →
          let Q := windowWordRequest m k (Fin.append b u) words paidOrder β Finset.univ positive
          WindowBranchReadsOnRequest X room B mark J power weight₀ power₀ outer Q V jets reserve :=
  exists_preparedWindowBranchReads_of_nativeFrameClasses X anchors room B orders order7 weight0 strict top low words
    (nativeWindowFrameClasses_of_commonCeiling frameCap frameCap0 frame) native

#print axioms exists_preparedWindowBranchReads_of_nativeFrameClasses_withReference
#print axioms exists_preparedWindowBranchReads_of_nativeFrameClasses
#print axioms exists_preparedWindowBranchReads_of_nativeSelections
#print axioms exists_preparedWindowBranchReads_of_fixedServices

end Hilbert16.CleanRoom
