import Hilbert16.CleanRoom.Calculus.ScheduledHeldTrial
/-! # The finite angular and ordinary reservations of a later answer

For each part and finite inventory, choose both order bounds, a
precision floor, the required ordinary neighborhood and a ceiling.
The same numerical requirements apply to an analytic operation and
to an implicit solution.
Source: `03-separation.tex:91–112,142–147,191–205`,
`04-calculus.tex:34–77,223–241,407–432,494–537,943–1075`. -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.Series

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {g : Fin v → PacketRequest m n k b → ℝ} (D : PreparedListAnswerData V Y g)

def MeasuredFirst : Prop :=
  ∀ R, ∃ (cls : ScheduledInitialClass D R) (r : ℝ) (positive : 0 < r),
    cls.SelectsWhen False (fun a => D.FullFloor a univ r positive)

def ReservedLater : Prop :=
  ∀ a (part : Set (Fin v)), part.Nonempty → D.On a part → ∀ (R₀ : ListRequest m n k v b) (T : ℕ),
    ∃ (B : ℕ) (r : ℝ) (pos : 0 < r) (zone : Set (ComplexSpace n)) (cap : Fin m → ℝ),
      IsOpen zone ∧ Blueprint.complexify b ∈ zone ∧ (∀ j, 0 < cap j) ∧
      ∀ R : ListRequest m n k v b, R.controls.retainedJoins = R₀.controls.retainedJoins →
        (∀ e ∈ part, R.items e = R₀.items e) → R.controls.jetOrder ≤ T → R.controls.taylorOrder ≤ T →
        (∀ e ∈ part, LaterRequestExtension ((D.working a).member e) (R.member e)) →
        (∀ e ∈ part, HeldItemsCovered ((D.working a).member e) (R.member e)) →
        (∀ e ∈ part, HeldEntryPrefixes ((D.working a).member e) (R.member e)) →
        (∀ j ∈ (D.working a).controls.retainedJoins, (D.working a).controls.maximumJoinEpsilon j ≤ cap j) →
        ((∀ e ∈ part, OrdinaryRoomFits (Y e).core (((D.working a).member e).withRoom R.controls.ordinary)
          (R.member e)) → closure R.controls.ordinary.larger ⊆ zone) →
        ∃ next, D.FittedLater a part R next ∧ D.FullFloor next part r pos ∧
          ((D.working next).controls.jetOrder ≤ B ∧ (D.working next).controls.taylorOrder ≤ B)

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.ReserveDraft

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {weight : ℝ} {K : PacketCore Tag F (n + q) (Fin.append b u)}
  {cut : PacketRestriction S.context K} {old : Fin v → FrameAtom K}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  {Xw : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P}
  {Gx : SheetGraph Xw L weight} {D : PreparedListAnswerData (V.restrict cut) old g}
  {C' : PacketCore Gx.graph.Lift F n b} {V' : ServedChart C'} {X : SolvedMembers Gx.graph old C'}
  {growth : Fin v → PacketRequest m n k b → ℝ} {kept : KeptItems m v}

end Hilbert16.CleanRoom.Series
