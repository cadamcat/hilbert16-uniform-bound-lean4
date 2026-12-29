import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.CleanRoom.Calculus.PreparedBeforeFringe
import Hilbert16.CleanRoom.Calculus.ReservedWindowAdmissionReply
/-! # Restricting the admitted window and its literal reading -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R W : PacketRequest m n k b} {T U : PacketTest F n b W} {s a : ℝ}

/-- Restricting the admission and taking the literal reading commute at
the level of paths, determinations and all three angular regions.
Source: `03-separation.tex:106–112`; `04-calculus.tex:42–77`. -/
theorem PacketTestStartRestriction.on_weaker_request (cut : PacketTestStartRestriction T U s a)
    (fit : R.Refines W) (later : T.workingAnchor ≤ a) :
    PacketTestStartRestriction (T.weaken fit) (U.weaken fit) (a - R.backstep) a := by
  have admissionCut : s = a - W.backstep :=
    cut.start.symm.trans (U.geometry_backstep.trans (congrArg (fun x => x - W.backstep) cut.anchor))
  have earlier : s ≤ a - R.backstep := by
    rw [admissionCut]
    exact sub_le_sub_left fit.2.2.2.2.2.2.2.2.2.2.1 _
  have original : T.workingAnchor - R.backstep ≤ a - R.backstep := sub_le_sub_right later _
  have region {X Y : Set ℂ} (restriction : Y = X ∩ {z | s < z.re}) :
      Y ∩ {z | U.workingAnchor - R.backstep < z.re} =
        (X ∩ {z | T.workingAnchor - R.backstep < z.re}) ∩ {z | a - R.backstep < z.re} := by
    rw [restriction, cut.anchor]
    ext z
    constructor
    · rintro ⟨⟨hx, _⟩, late⟩
      exact ⟨⟨hx, original.trans_lt late⟩, late⟩
    · rintro ⟨⟨hx, _⟩, late⟩
      exact ⟨⟨hx, earlier.trans_lt late⟩, late⟩
  refine {
    path := cut.path
    ordinary := congrArg (fun t => t.weaken fit.2.2.2.2.2.2.2.2.1) cut.ordinary
    anchor := cut.anchor
    input := cut.input
    start := congrArg (fun x => x - R.backstep) cut.anchor
    determination := cut.determination
    sideDefining := cut.sideDefining
    sideWeight := cut.sideWeight
    sidePower := cut.sidePower
    epsilon := cut.epsilon
    constant := cut.constant
    error := cut.error
    jetOrder := cut.jetOrder
    polylogPower := cut.polylogPower
    bufferPower := cut.bufferPower
    rooms := cut.rooms
    domains := fun sign j => ?_
    collars := fun sign j => ?_
    fringes := fun sign j => ?_ }
  · simp only [PacketTest.weaken, AngularGeometry.restrictStart_domain]
    exact region (cut.domains sign j)
  · simp only [PacketTest.weaken, AngularGeometry.restrictStart_collar]
    exact region (cut.collars sign j)
  · simp only [PacketTest.weaken, AngularGeometry.restrictStart_fringe]
    exact region (cut.fringes sign j)

end Hilbert16.Blueprint

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near box : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {ι : Type}

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
