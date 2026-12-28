import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FittedReservedMemberPay
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedSheetReference
import Hilbert16.CleanRoom.Calculus.PreparedTrialSourceFloor
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ReservedMemberSheetReadData
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedMemberAssembly
import Hilbert16.CleanRoom.Calculus.SolvedMemberChoices
import Hilbert16.CleanRoom.Calculus.SolvedRootRepresentative
import Hilbert16.CleanRoom.Calculus.SolvedTailRequests
import Hilbert16.CleanRoom.Calculus.TerminalBounds
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TrialControls
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.RequestRooms.AngularRooms
/-! # The prepared trials of the solved list -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
open Hilbert16.OrdinaryPacketPackages (ProductRoom)

variable {Tag T₀ : Type} {m n n₀ k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q} {b₀ : Space n₀}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {Xw : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {C₀ : PacketCore T₀ F n₀ b₀} {Ko : PacketCore Tag F (n + q) (Fin.append b u)}
  {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  (law : PreparedListAnswerData (V.restrict frameCut) old g)
  {short : law.ShortWindows} (Gx : SheetGraph Xw L weight)
  {C' : PacketCore Gx.graph.Lift F n b} (X : SolvedMembers Gx.graph old C') (V' : ServedChart C')

local notation "Jacobian" => limitJacobian P
local notation "SolvedMembersHere" => X.withOperandRoot true

/-- The selected class fixes the geometry and its cap, and the actual
old answer supplies the earlier admission used for the trials. -/
def PreparedCentralPreparationsUsing {T : Type}
    (key : ℕ → PacketRequest m (n + q) k (Fin.append b u) → T)
    (ρ : ℝ) (equations : Fin q → Fin v) (ctx : Fin v)
    (Reply : ∀ (a : law.Answer) (d : ℕ) {c : PacketRequest m n k b} {ι : Type}
      {A : ControlledPacketTests F b c ι},
      WindowSheetService Gx.graph V V'.mark Gx.wide.value Jacobian ρ (law.working a).controls A (d + 1) →
        Bool → Fin v → (Fin v → PacketRequest m (n + q) k (Fin.append b u)) → Prop)
    (bounded : Bool := false)
    (lower : Fin v → PacketRequest m n k b → Fin m → ℝ := fun _ _ _ => 0)
    (scheduled : Option (ScheduledReplyControls (V.restrict frameCut)) := none) : Prop :=
  ∀ (e : Fin v) (M : MemberSetting SolvedMembersHere e) (Wi : PacketRequest m n k b) (d : ℕ),
    ∃ (cap : T → Fin m → ℝ) (readOrder : ℕ → ℕ), (∀ t j, 0 < cap t j) ∧
    (∀ t j, lower e Wi j ≤ cap t j) ∧
    ∀ (B : ℕ) (model : PacketRequest m (n + q) k (Fin.append b u)), ∃ (jets : ℕ) (near : Set (ComplexSpace n)),
      IsOpen near ∧ Blueprint.complexify b ∈ near ∧
      (bounded = true → model.jetOrder ≤ B → model.taylorOrder ≤ B → jets ≤ readOrder B) ∧
      (∀ t ∈ near, t ∈ Gx.graph.ordinary.complexDomain →
        Gx.graph.ordinary.complexInput t ∈ ball (Blueprint.complexify (Fin.append b u)) ρ) ∧
      ∀ a : law.Answer, law.On a univ → model.SameBeforeCeiling ((law.working a).controls.withItems model) →
        (law.good a).sweeps.order ≤ B → (law.working a).controls.safeIntervalLength ≤ 1 →
        (∀ j, (law.working a).controls.maximumJoinEpsilon j ≤ cap (key B model) j) →
        law.WithTrialControls a scheduled fun _ =>
          ∃ (reserve side : ℝ), 13 ≤ reserve ∧
            ∀ c : PacketRequest m n k b, TrialControls Gx.graph near (law.working a).controls side jets c →
            c.backstep + 13 ≤ (law.working a).controls.backstep →
            c.collarWindowConstant ≤ (law.working a).controls.collarWindowConstant →
            ∀ (ι : Type) (A : ControlledPacketTests F b c ι), A.InAngularRooms → V'.carrier.Carries A →
              SheetPreparedAdmission A reserve →
              ∃ Y : WindowSheetService Gx.graph V V'.mark Gx.wide.value Jacobian ρ (law.working a).controls A (d + 1),
                Reply a d Y (X.clean e) e
                  (M.need Jacobian equations ctx (M.paidSymbolSet Jacobian) (M.paidSymbolSet_free Jacobian)
                    (M.paidSymbolSet_band Jacobian) Wi d)

/-- The selected class fixes the geometry and its cap, and the actual
old answer supplies the earlier admission used for the trials. -/
def PreparedCentralPreparationsBy {T : Type}
    (key : ℕ → PacketRequest m (n + q) k (Fin.append b u) → T)
    (ρ : ℝ) (equations : Fin q → Fin v) (ctx : Fin v) (bounded : Bool := false)
    (lower : Fin v → PacketRequest m n k b → Fin m → ℝ := fun _ _ _ => 0) : Prop :=
  PreparedCentralPreparationsUsing law Gx X V' key ρ equations ctx
    (fun a d {_ _ _} Y clean e need => ReservedMemberSheetReads law short (a := a) (d := d) Y clean e equations need)
    bounded lower

/-- At each finite working class, the selected sheet supplies its full
member reply with the safe-column estimates on the same marked inputs. -/
def PreparedCentralPreparationsWithRepliesBy {T : Type}
    (key : ℕ → PacketRequest m (n + q) k (Fin.append b u) → T)
    (ρ : ℝ) (equations : Fin q → Fin v) (ctx : Fin v) (bounded : Bool := false)
    (lower : Fin v → PacketRequest m n k b → Fin m → ℝ := fun _ _ _ => 0)
    (scheduled : Option (ScheduledReplyControls (V.restrict frameCut)) := none) : Prop :=
  PreparedCentralPreparationsUsing law Gx X V' key ρ equations ctx
    (fun a d {_ _ _} Y clean e need => ReservedMemberReplies law short (a := a) (d := d) Y clean e equations need
      (scheduled.map ScheduledReplyControls.sourcePrecision))
    bounded lower scheduled

/-- The selected member may reserve a common inner room and keep
all its working neighborhoods in an outer one. -/
def PreparedMemberClass {T : Type}
    (key : ℕ → PacketRequest m (n + q) k (Fin.append b u) → T)
    (ρ : ℝ) (equations : Fin q → Fin v) (ctx : Fin v) (reserveBounded : Prop)
    (bounded : Bool := false)
    (lower : Fin v → PacketRequest m n k b → Fin m → ℝ := fun _ _ _ => 0)
    (scheduled : Option (ScheduledReplyControls (V.restrict frameCut)) := none)
    (usePrimary : Prop) (inner outer : Set (ComplexSpace n))
    (e : Fin v) (M : MemberSetting SolvedMembersHere e) (Wi : PacketRequest m n k b) (d : ℕ) : Prop :=
    ∃ (cap : T → Fin m → ℝ) (readOrder : ℕ → ℕ), (∀ t j, 0 < cap t j) ∧
    (∀ t j, lower e Wi j ≤ cap t j) ∧
    ∀ B : ℕ, ∃ zone : Set (ComplexSpace n), IsOpen zone ∧ Blueprint.complexify b ∈ zone ∧ inner ⊆ zone ∧
    ∀ model : PacketRequest m (n + q) k (Fin.append b u),
      ∃ (jets : ℕ) (near : Set (ComplexSpace n)) (reserveLimit : ℝ → ℝ),
        IsOpen near ∧ Blueprint.complexify b ∈ near ∧ near ⊆ outer ∧
        (reserveBounded → model.jetOrder ≤ B → model.taylorOrder ≤ B → zone ⊆ near) ∧
        (bounded = true → model.jetOrder ≤ B → model.taylorOrder ≤ B → jets ≤ readOrder B) ∧
        (∀ t ∈ near, t ∈ Gx.graph.ordinary.complexDomain →
          Gx.graph.ordinary.complexInput t ∈ ball (Blueprint.complexify (Fin.append b u)) ρ) ∧
        (usePrimary → model.jetOrder ≤ B → model.taylorOrder ≤ B → reserveLimit B ≤ readOrder B) ∧
        Monotone reserveLimit ∧ (∀ r, 0 ≤ reserveLimit r) ∧
        ∀ a : law.Answer, law.On a univ → model.SameBeforeCeiling ((law.working a).controls.withItems model) →
          (law.good a).sweeps.order ≤ B → (law.working a).controls.safeIntervalLength ≤ 1 →
          (∀ j, (law.working a).controls.maximumJoinEpsilon j ≤ cap (key B model) j) →
          (usePrimary → ∀ x, DemandsIn
            (M.need Jacobian equations ctx (M.paidSymbolSet Jacobian) (M.paidSymbolSet_free Jacobian)
              (M.paidSymbolSet_band Jacobian) Wi d x) ((law.working a).member x)) →
          law.WithTrialControls a scheduled fun floor =>
            ∃ (reserve side : ℝ), 13 ≤ reserve ∧ (reserveBounded → reserve ≤ reserveLimit (law.reserve a)) ∧
              ∀ c : PacketRequest m n k b, TrialControls Gx.graph near (law.working a).controls side jets c →
              c.backstep + 13 ≤ (law.working a).controls.backstep →
              c.collarWindowConstant ≤ (law.working a).controls.collarWindowConstant →
              ∀ (ι : Type) (A : ControlledPacketTests F b c ι), A.InAngularRooms → V'.carrier.Carries A →
                SheetPreparedAdmission A reserve →
                ∃ Y : WindowSheetService Gx.graph V V'.mark Gx.wide.value Jacobian ρ (law.working a).controls A (d + 1),
                  ReservedMemberReplies law short (a := a) (d := d) Y (X.clean e) e equations
                    (M.need Jacobian equations ctx (M.paidSymbolSet Jacobian) (M.paidSymbolSet_free Jacobian)
                      (M.paidSymbolSet_band Jacobian) Wi d) floor

/-- The finite working model announces a monotone bound on the member's
admission reserve in terms of the selected old answer's reserve. The
same prepared member pays the bound and supplies its reply. -/
def PreparedCentralPreparationsWithRepliesAndReserveBy {T : Type}
    (key : ℕ → PacketRequest m (n + q) k (Fin.append b u) → T)
    (ρ : ℝ) (equations : Fin q → Fin v) (ctx : Fin v) (reserveBounded : Prop)
    (bounded : Bool := false)
    (lower : Fin v → PacketRequest m n k b → Fin m → ℝ := fun _ _ _ => 0)
    (scheduled : Option (ScheduledReplyControls (V.restrict frameCut)) := none)
    (usePrimary : Prop := False) : Prop :=
  ∀ (e : Fin v) (M : MemberSetting SolvedMembersHere e) (Wi : PacketRequest m n k b) (d : ℕ),
    PreparedMemberClass law (short := short) Gx X V' key ρ equations ctx reserveBounded bounded
      lower scheduled usePrimary ∅ univ e M Wi d

/-- Read the same prepared member replies without the class reserve bound. -/
theorem PreparedCentralPreparationsWithRepliesAndReserveBy.toReplies {T : Type}
    {key : ℕ → PacketRequest m (n + q) k (Fin.append b u) → T}
    {ρ : ℝ} {equations : Fin q → Fin v} {ctx : Fin v} {reserveBounded : Prop} {bounded : Bool}
    {lower : Fin v → PacketRequest m n k b → Fin m → ℝ}
    {scheduled : Option (ScheduledReplyControls (V.restrict frameCut))}
    (prepares : PreparedCentralPreparationsWithRepliesAndReserveBy law (short := short) Gx X V'
      key ρ equations ctx reserveBounded bounded lower scheduled) :
    PreparedCentralPreparationsWithRepliesBy law (short := short) Gx X V' key ρ equations ctx bounded lower scheduled := by
  intro e M Wi d
  obtain ⟨cap, readOrder, positive, floor, atClass⟩ := prepares e M Wi d
  refine ⟨cap, readOrder, positive, floor, fun B model => ?_⟩
  obtain ⟨_, _, _, _, select⟩ := atClass B
  obtain ⟨jets, near, _, opened, germ, _, _, orders, graphNear, _, _, _, atAnswer⟩ := select model
  refine ⟨jets, near, opened, germ, orders, graphNear, fun a on same sweep safe angle => ?_⟩
  have read := atAnswer a on same sweep safe angle False.elim
  cases scheduled with
  | none =>
    obtain ⟨reserve, side, enough, _, reply⟩ := read
    exact ⟨reserve, side, enough, reply⟩
  | some controls =>
    intro power receipt
    obtain ⟨reserve, side, enough, _, reply⟩ := read power receipt
    exact ⟨reserve, side, enough, reply⟩

/-- The ordinary preparation supplies the same replies when a reserve
bound has not been requested. -/
theorem PreparedCentralPreparationsWithRepliesBy.withoutReserveBound {T : Type}
    {key : ℕ → PacketRequest m (n + q) k (Fin.append b u) → T}
    {ρ : ℝ} {equations : Fin q → Fin v} {ctx : Fin v} {bounded : Bool}
    {lower : Fin v → PacketRequest m n k b → Fin m → ℝ}
    {scheduled : Option (ScheduledReplyControls (V.restrict frameCut))}
    (prepares : PreparedCentralPreparationsWithRepliesBy law (short := short) Gx X V'
      key ρ equations ctx bounded lower scheduled) :
    PreparedCentralPreparationsWithRepliesAndReserveBy law (short := short) Gx X V'
      key ρ equations ctx False bounded lower scheduled := by
  intro e M Wi d
  obtain ⟨cap, readOrder, positive, floor, atClass⟩ := prepares e M Wi d
  refine ⟨cap, readOrder, positive, floor, fun B => ⟨univ, isOpen_univ, mem_univ _, empty_subset _, fun model => ?_⟩⟩
  obtain ⟨jets, near, opened, germ, orders, graphNear, atAnswer⟩ := atClass B model
  refine ⟨jets, near, fun _ => 0, opened, germ, subset_univ _, False.elim, orders, graphNear, False.elim, fun _ _ _ => le_rfl,
    fun _ => le_rfl, fun a on same sweep safe angle _ => ?_⟩
  have read := atAnswer a on same sweep safe angle
  cases scheduled with
  | none =>
    obtain ⟨reserve, side, enough, reply⟩ := read
    exact ⟨reserve, side, enough, False.elim, reply⟩
  | some controls =>
    intro power receipt
    obtain ⟨reserve, side, enough, reply⟩ := read power receipt
    exact ⟨reserve, side, enough, False.elim, reply⟩

/-- The selected reserved preparation supplies the direct member replies
at its exact working cuts and mark function. -/
theorem PreparedCentralPreparationsBy.withReplies {T : Type}
    {key : ℕ → PacketRequest m (n + q) k (Fin.append b u) → T}
    {ρ : ℝ} {equations : Fin q → Fin v} {ctx : Fin v} {bounded : Bool}
    {lower : Fin v → PacketRequest m n k b → Fin m → ℝ}
    {T₀ : Type} {n₀ : ℕ} {b₀ : Space n₀} {C₀ : PacketCore T₀ F n₀ b₀}
    (anchors : PacketRegimeWitness C₀)
    (markNames : V'.mark = fun φ sign j => pathMark Gx.old S.context.firstBand φ sign j)
    (prepares : PreparedCentralPreparationsBy law (short := short) Gx X V' key ρ equations ctx bounded lower) :
    PreparedCentralPreparationsWithRepliesBy law (short := short) Gx X V' key ρ equations ctx bounded lower := by
  intro e M Wi d
  obtain ⟨cap, readOrder, positive, floor, atClass⟩ := prepares e M Wi d
  refine ⟨cap, readOrder, positive, floor, fun B model => ?_⟩
  obtain ⟨jets, near, opened, germ, orders, graphNear, atAnswer⟩ := atClass B model
  refine ⟨jets, near, opened, germ, orders, graphNear, fun a on same sweep safe angle => ?_⟩
  obtain ⟨reserve, side, enough, read⟩ := atAnswer a on same sweep safe angle
  refine ⟨reserve, side, enough, fun c controls clock collar ι A angular carried admitted => ?_⟩
  obtain ⟨Y, receipt⟩ := read c controls clock collar ι A angular carried admitted
  exact ⟨Y, ReservedMemberSheetReads.replies law short receipt markNames anchors on⟩

#print axioms PreparedCentralPreparationsBy.withReplies
#print axioms PreparedCentralPreparationsWithRepliesAndReserveBy.toReplies
#print axioms PreparedCentralPreparationsWithRepliesBy.withoutReserveBound

end Hilbert16.CleanRoom.Series
