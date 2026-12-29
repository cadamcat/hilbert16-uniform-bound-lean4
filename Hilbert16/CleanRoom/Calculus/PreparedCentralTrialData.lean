import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FittedReservedMemberPay
import Hilbert16.CleanRoom.Calculus.PreparedSheetReference
/-! # The prepared trials of the solved list -/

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

end Hilbert16.CleanRoom.Series
