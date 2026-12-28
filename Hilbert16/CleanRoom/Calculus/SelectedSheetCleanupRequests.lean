import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveRepliesAfter
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.SelectedBoundedPreparedReplies
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.ExactZeroCharts.PacketRequestWitness
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OrdinaryPacketPackages.Affine.Words
/-! # The finite angular requests of a sheet reply

The retained angles and the backstep are supplied after fixing the
transition list and the word order. Each original transition remains
in the canonical cleaned reply.
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77,494–537,839–855`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {K : PacketCore Tag F n b} {D : PacketData K} {supply : RoomComplexPathSupply K D}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

/-- Ask all words through the indicated order, the given transitions,
and the gaps of the retained joins. -/
def sheetCleanupRequest (b : Space n) (cuts : List (TransitionRequest m)) (words order : ℕ)
    (backstep : ℝ) {angles : Fin m → ℝ} (positive : ∀ j, 0 < angles j) : PacketRequest m n k b :=
  { ((ExactZeroCharts.packet_request_nonempty m n k b).some : PacketRequest m n k b) with
    retainedJoins := Finset.univ
    maximumJoinEpsilon := angles
    maximumJoinEpsilon_positive := positive
    transitions := cuts
    ordinaryDomainRequirements := []
    derivatives := Hilbert16.OrdinaryPacketPackages.wordsUpTo (n := n) (k := k) words
    derivatives_sublist := fun _ h _ sub => Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mpr
      (sub.length_le.trans (Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mp h))
    backstep := max 1 (backstep + 1)
    backstep_positive := one_pos.trans_le (le_max_left _ _)
    jetOrder := order
    taylorOrder := order }.withBandGapTransitions

theorem mem_sheetCleanupRequest_transition (cuts : List (TransitionRequest m)) {t : TransitionRequest m}
    (mem : t ∈ cuts) (words order : ℕ) (backstep : ℝ) {angles : Fin m → ℝ} (positive : ∀ j, 0 < angles j) :
    t ∈ (sheetCleanupRequest (k := k) b cuts words order backstep positive).transitions :=
  List.mem_append_left _ mem

theorem mem_sheetCleanupRequest_word (cuts : List (TransitionRequest m)) {words : ℕ}
    {w : List (ComplexDerivativeSlot (n + k))} (short : w.length ≤ words)
    (order : ℕ) (backstep : ℝ) {angles : Fin m → ℝ} (positive : ∀ j, 0 < angles j) :
    w ∈ (sheetCleanupRequest (k := k) b cuts words order backstep positive).derivatives :=
  Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mpr short

/-- Select the working class and physical lead together with the
angular ceiling. Each reply retains its fit to that class. -/
theorem SelectedBoundedPreparedRepliesWith.select_sheetCleanup
    {Key : Type} {region : Key → Set (ComplexSpace n)}
    {fits : Key → PacketRequest m n k b → PacketRequest m n k b → Prop}
    (native : SelectedBoundedPreparedRepliesWith D supply mark region fits)
    (cuts : List (TransitionRequest m)) (words : ℕ) :
    ∃ (needed : ℕ) (lead : ℝ), 0 ≤ lead ∧ ∀ order : ℕ, needed ≤ order →
      ∃ (key : Key) (bound : ℕ) (cap : Fin m → ℝ),
        IsOpen (region key) ∧ complexify b ∈ region key ∧ (∀ j, 0 < cap j) ∧
        ∀ backstep : ℝ, ∀ {angles : Fin m → ℝ} (positive : ∀ j, 0 < angles j), (∀ j, angles j ≤ cap j) →
          let request := sheetCleanupRequest (k := k) b cuts words order backstep positive
          ∃ Q : PacketRequest m n k b,
            let W := (D.plan Q).working
            request.Refines W ∧ fits key Q W ∧ W.jetOrder ≤ bound ∧ W.taylorOrder ≤ bound ∧
            (∀ j, W.maximumJoinEpsilon j = angles j) ∧ backstep ≤ W.backstep ∧
            RepliesAfterUsing .bounded D supply mark Q request (sourceCleanupCut K request) lead := by
  let angles : Fin m → ℝ := fun _ => 1
  have positive (j : Fin m) : 0 < angles j := one_pos
  let seed := sheetCleanupRequest (k := k) b cuts words 0 0 positive
  have germ : OrdinaryRequirementsAtGerm seed := by
    intro U mem
    change U ∈ ([] : List (Set (ComplexSpace n))) at mem
    simp at mem
  have gaps : GapTransitionsAtBands seed := withBandGapTransitions_gaps _
  obtain ⟨needed, lead, lead0, prepare⟩ := native seed germ gaps seed.derivatives
  refine ⟨needed, lead, lead0, fun order enough => ?_⟩
  let prototype := sheetCleanupRequest (k := k) b cuts words order 0 positive
  have keeps : KeepsLabels seed prototype :=
    ⟨rfl, rfl, rfl, fun _ hw => hw, rfl, rfl, Nat.zero_le _, Nat.zero_le _, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨key, bound, cap, opened, contains, cap0, serve⟩ :=
    prepare prototype keeps (fun _ hw => hw) enough enough
  refine ⟨key, bound, cap, opened, contains, cap0, fun β heights heights0 small => ?_⟩
  let request := sheetCleanupRequest (k := k) b cuts words order β heights0
  have before : prototype.SameBeforeCeiling request :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨_, Q, cut, _, _, refines, retained, jet, taylor, same, eq, reply⟩ :=
    serve request before (fun j _ => small j)
  have past : β ≤ request.backstep :=
    (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
  exact ⟨Q, refines, same, jet, taylor, fun j => retained j (Finset.mem_univ j),
    past.trans refines.2.2.2.2.2.2.2.2.2.2.1, eq ▸ reply⟩

/-- The selected cleanup reply has the ordinary room and finite order
of its announced class. -/
theorem SelectedBoundedPreparedRepliesInClasses.select_sheetCleanup
    (native : SelectedBoundedPreparedRepliesInClasses D supply mark)
    (cuts : List (TransitionRequest m)) (words : ℕ) :
    ∃ (needed : ℕ) (lead : ℝ), 0 ≤ lead ∧ ∀ order : ℕ, needed ≤ order →
      ∃ (key : PacketRequest m n k b) (bound : ℕ) (cap : Fin m → ℝ),
        IsOpen key.ordinary.larger ∧ complexify b ∈ key.ordinary.larger ∧ (∀ j, 0 < cap j) ∧
        ∀ backstep : ℝ, ∀ {angles : Fin m → ℝ} (positive : ∀ j, 0 < angles j), (∀ j, angles j ≤ cap j) →
          let request := sheetCleanupRequest (k := k) b cuts words order backstep positive
          ∃ Q : PacketRequest m n k b,
            let W := (D.plan Q).working
            request.Refines W ∧ key.SameBeforeCeiling W ∧ W.jetOrder ≤ bound ∧ W.taylorOrder ≤ bound ∧
            (∀ j, W.maximumJoinEpsilon j = angles j) ∧ backstep ≤ W.backstep ∧
            RepliesAfterUsing .bounded D supply mark Q request (sourceCleanupCut K request) lead :=
  SelectedBoundedPreparedRepliesWith.select_sheetCleanup
    (region := fun W : PacketRequest m n k b => W.ordinary.larger)
    (fits := fun key _ W => key.SameBeforeCeiling W) native cuts words

/-- The reserve bound of a cleanup class is fixed with its finite
order. It covers the actual selected datum after the angle and
backstep are supplied.
Source: `03-separation.tex:91–112,142–147`; `04-calculus.tex:42–77,494–537,839–869`. -/
theorem SelectedBoundedPreparedRepliesInReservedClasses.select_sheetCleanup
    (native : SelectedBoundedPreparedRepliesInReservedClasses D supply mark)
    (cuts : List (TransitionRequest m)) (words : ℕ) :
    ∃ (needed : ℕ) (lead : ℝ), 0 ≤ lead ∧ ∀ order : ℕ, needed ≤ order →
      ∃ (key : PacketRequest m n k b) (bound : ℕ) (cap : Fin m → ℝ) (reserveBound : ℝ),
        IsOpen key.ordinary.larger ∧ complexify b ∈ key.ordinary.larger ∧ (∀ j, 0 < cap j) ∧
        0 ≤ reserveBound ∧
        ∀ backstep : ℝ, ∀ {angles : Fin m → ℝ} (positive : ∀ j, 0 < angles j), (∀ j, angles j ≤ cap j) →
          let request := sheetCleanupRequest (k := k) b cuts words order backstep positive
          ∃ Q : PacketRequest m n k b,
            let W := (D.plan Q).working
            request.Refines W ∧ key.SameBeforeCeiling W ∧ W.jetOrder ≤ bound ∧ W.taylorOrder ≤ bound ∧
            (∀ j, W.maximumJoinEpsilon j = angles j) ∧ backstep ≤ W.backstep ∧
            D.familyReserve Q ≤ reserveBound ∧
            RepliesAfterUsing .bounded D supply mark Q request (sourceCleanupCut K request) lead := by
  obtain ⟨needed, lead, lead0, prepare⟩ :=
    SelectedBoundedPreparedRepliesWith.select_sheetCleanup
      (region := fun key : PacketRequest m n k b × ℝ => key.1.ordinary.larger)
      (fits := fun key Q W => key.1.SameBeforeCeiling W ∧ D.familyReserve Q ≤ max key.2 0)
      native cuts words
  refine ⟨needed, lead, lead0, fun order enough => ?_⟩
  obtain ⟨key, bound, cap, opened, centre, cap0, serve⟩ := prepare order enough
  refine ⟨key.1, bound, cap, max key.2 0, opened, centre, cap0, le_max_right _ _, ?_⟩
  intro backstep angles positive below
  obtain ⟨Q, refines, ⟨same, reserve⟩, jet, taylor, held, clock, reply⟩ := serve backstep positive below
  exact ⟨Q, refines, same, jet, taylor, held, clock, reserve, reply⟩

#print axioms SelectedBoundedPreparedRepliesInClasses.select_sheetCleanup
#print axioms SelectedBoundedPreparedRepliesInReservedClasses.select_sheetCleanup

end Hilbert16.CleanRoom
