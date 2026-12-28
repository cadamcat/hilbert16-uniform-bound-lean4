import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularPreparedLabelValues
import Hilbert16.CleanRoom.Calculus.AngularPreparedNumericClass
import Hilbert16.CleanRoom.Calculus.AngularReservedRateReply
import Hilbert16.CleanRoom.Calculus.SelectedAnswerPrecision
import Hilbert16.CleanRoom.Calculus.SelectedReplyPrecision
import Hilbert16.CleanRoom.Calculus.SelectedScalarPrecision
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRateFamily
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarSelection
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # Exact numerical precision of a selected prepared list member

The singleton reader keeps the selected answer, its reserve, and the
fitted ordinary room. The two rates of the list reply survive that
restriction. Source: 03-separation.tex:91–112,142–172;
04-calculus.tex:42–77,223–241,280–304.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ}

/-- The rates are read at a selected answer and a prescribed set of
common angles before supplying its admitted family. -/
def PreparedListAnswers.PreciseAt (S : PreparedListAnswers V L G) (a : S.Answer)
    (ε : Fin m → ℝ) (source join : Fin v → ℝ) : Prop :=
  ∀ {w : ℕ} (index : Fin (w + 1) → Fin v) (on : S.On a (range index)) (ι : Type)
    (B : ControlledPacketTests F b (S.admission a) ι),
    B.InAngularRooms → V.carrier.Carries B → (∀ i, (B.test i).geometry.epsilon = ε) →
  let A := B.weaken (refines_replyReference (S.working a).controls (S.reserve_nonnegative a)) rfl
  ∀ seed : ∀ e i, PacketFlagEvaluation (L (index e)).core ((A.withItems ((S.working a).items (index e))).test i),
    (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ : ℝ, 0 < δ →
    ListReplyWithPrecision ((S.working a).select index) A (fun e => L (index e))
      (fun e => S.cuts a (index e) (S.on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self e)) on)) seed
      (fun e => G (index e)) (fun _ => (S.good a).sets δ) (fun e => source (index e)) (fun e => join (index e))

/-- The selected list rates are retained at the fitted scalar's exact
admission and literal cut. -/
theorem PreparedListAnswers.scalar_preciseAt (S : PreparedListAnswers V L G)
    (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) (e : Fin v)
    (a : (S.scalar shape (X := V.carrier) rfl e).Answer)
    {ε : Fin m → ℝ} {source join : Fin v → ℝ} (precision : S.PreciseAt a.val.1 ε source join) :
    PreparedScalarAnswers.PreciseAt (S.scalar shape (X := V.carrier) rfl e) a ε (source e) (join e) := by
  rcases a with ⟨⟨a, O⟩, on, _, large⟩
  intro ι B angular carried angles
  intro seed
  let controls := (S.working a).controls
  let W := (S.working a).member e
  let A := B.weaken (refines_replyReference (W.withRoom O) (S.reserve_nonnegative a)) rfl
  let within := PacketFamilyOrdinaryRange.of_box_subset B controls.ordinary large
  let full := packetFamilyOnOrdinaryRoom B controls.ordinary within
  let wide : ControlledPacketTests F b (S.admission a) ι := full.withItems controls
  have held : V.carrier.Carries wide :=
    ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
  have single : S.On a (range fun _ : Fin 1 => e) :=
    S.on_subset a _ _ (range_subset_iff.mpr fun _ => mem_singleton e) on
  let readWide := (wide.weaken (refines_replyReference controls (S.reserve_nonnegative a)) rfl).withItems W
  let flags (i : ι) : PacketFlagEvaluation (L e).core (readWide.test i) := { seed i with }
  have fixed (i : ι) : (wide.test i).geometry.epsilon = ε := angles i
  have reply := (precision (fun _ : Fin 1 => e) single ι wide angular held fixed
    (fun _ => flags) (fun _ _ _ => rfl) 1 one_pos).member 0
  have back : PacketFamilyOrdinaryRange readWide O := PacketFamilyOrdinaryRange.of_box_subset A O Subset.rfl
  exact reply.onOrdinaryRoom (shape e) back

/-- Reserve zero preserves an already verified two-rate list reply. -/
theorem _root_.Hilbert16.CleanRoom.JointGrowth.ListAnswers.preciseAt_withPreparedReply
    (S : ListAnswers V L G) (a : S.Answer) {ε : Fin m → ℝ} {source join : Fin v → ℝ}
    (precision : S.PreciseAt a ε source join) :
    PreparedListAnswers.PreciseAt (ReserveDraft.ListAnswers.withPreparedReply S) a ε source join := by
  intro u index on ι B angular carried angles
  let fit := refines_replyReference (S.working a).controls (reserve := 0) le_rfl
  let A := B.weaken fit rfl
  exact precision index on ι A
    (ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular)
    (CarriedFamily.weaken carried fit (fun _ => rfl)) angles

/-- A scalar answer with a numerical read at every allowed angle retains
that read when a later request selects its fitted ordinary room. -/
theorem PreparedScalarAnswers.hasPreciseLater_of_rates {carrier : FamilyCarrier C}
    {K : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}
    (P : PreparedScalarAnswers carrier K growth)
    (rates : ∀ (a : P.Answer) (ε : Fin m → ℝ), (∀ j, 0 < ε j) →
      ∃ (source join : ℝ), 0 < source ∧ 0 < join ∧ P.PreciseAt a ε source join) :
    P.HasPreciseLater := by
  intro a R eps extra eps0 extra0 later fits
  let Q := withPhase R ((P.working a).backstep + 1)
  obtain ⟨a', paid, extension, joins, fitsRoom⟩ := P.later a Q (withPhase_later _ later)
  obtain ⟨small, ordinary⟩ := fitsRoom (withPhase_fits _ fits)
  let ε j := if j ∈ (P.working a).retainedJoins then eps j
    else min (min ((P.working a').maximumJoinEpsilon j) (eps j / 2)) (extra j)
  have ε0 (j : Fin m) : 0 < ε j := by
    dsimp only [ε]
    split
    · exact eps0 j
    · exact lt_min (lt_min ((P.working a').maximumJoinEpsilon_positive j) (half_pos (eps0 j))) (extra0 j)
  obtain ⟨source, join, source0, join0, precision⟩ := rates a' ε ε0
  exact ⟨a', source, join, paid, extension, joins, small, ordinary, source0, join0, precision⟩

/-- The selected list rates also serve the later scalar at its exact
fitted ordinary room. -/
theorem PreparedListAnswers.scalar_hasPreciseLater (S : PreparedListAnswers V L G)
    (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) (e : Fin v)
    (rates : ∀ (a : S.Answer) (ε : Fin m → ℝ), (∀ j, 0 < ε j) →
      ∃ (source join : Fin v → ℝ), (∀ i, 0 < source i) ∧ (∀ i, 0 < join i) ∧
        S.PreciseAt a ε source join) :
    (S.scalar shape (X := V.carrier) rfl e).HasPreciseLater := by
  apply PreparedScalarAnswers.hasPreciseLater_of_rates
  intro a ε positive
  obtain ⟨source, join, source0, join0, precision⟩ := rates a.val.1 ε positive
  exact ⟨source e, join e, source0 e, join0 e, S.scalar_preciseAt shape e a precision⟩

#print axioms ListAnswers.preciseAt_withPreparedReply
#print axioms PreparedScalarAnswers.hasPreciseLater_of_rates
#print axioms PreparedListAnswers.scalar_preciseAt
#print axioms PreparedListAnswers.scalar_hasPreciseLater

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
