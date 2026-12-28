import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ListLaw
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # The answered requests of the repetitions of one planned scalar

A scalar with a plan for every finite request answers every list of its repetitions at the working requests of the
plans. A later request is planned again; a plan which keeps a room inside the planned room and adds no requirement
that the room does not fit keeps the room of a later request which fits. The empty part is answered by the request
itself.
Source: `03-separation.tex:91–112,1107–1115,1146–1162,1211–1254`; `04-calculus.tex:34–77`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A request pays itself. -/
theorem paysFiniteRequest_refl (R : PacketRequest m n k b) : PaysFiniteRequest R R :=
  ⟨R.refines_refl, fun _ h => h, le_rfl, le_rfl⟩

/-- The whole real input space is met by every curve, in the intervals of every length. -/
theorem univ_meetsCurves_length {C : PacketCore Tag F n b} (Cw : ℝ) {length : ℝ} (nonneg : 0 ≤ length) :
    MeetsCurves C (fun _ _ => (univ : Set (Space (n + k)))) univ 0 length Cw := by
  intro n₁ b₁ R₁ ι A _ _ _ box _ _ M
  exact ⟨⟨[]⟩, fun _ h => (List.not_mem_nil h).elim, fun i x a _ _ =>
    ⟨a, ⟨le_rfl, le_add_of_nonneg_right nonneg⟩, ⟨mem_univ _, fun _ _ _ _ _ _ => mem_univ _⟩⟩⟩

/-- The whole real input space is met by every curve. -/
theorem univ_meetsCurves {C : PacketCore Tag F n b} (W : PacketRequest m n k b) :
    MeetsCurves C (fun _ _ => (univ : Set (Space (n + k)))) univ 0 W.safeIntervalLength W.collarWindowConstant :=
  univ_meetsCurves_length W.collarWindowConstant W.safeIntervalLength_positive.le

/-- The room of a later extension lies in the room of the earlier request. -/
theorem laterRequestExtension_room_subset {O R : PacketRequest m n k b} (h : LaterRequestExtension O R) :
    R.ordinary.larger ⊆ O.ordinary.larger := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, large, _⟩, _⟩ := h
  exact large

/-- A plan of the request, or the request itself for the empty part. -/
abbrev PlannedAnswer (m n k : ℕ) (b : Space n) : Type := PacketRequest m n k b ⊕ PacketRequest m n k b

variable {K : PacketCore Tag F n b} (V : ServedChart K) (s : ℕ) (g : PacketRequest m n k b → ℝ)
  (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest K R)

/-- The answers of the repetitions of a planned scalar: every plan answers every part, and the request itself
answers the empty part. Source: `03-separation.tex:91–112,1107–1115,1146–1162,1211–1254`;
`04-calculus.tex:34–77`. -/
def plannedRequests (joins : ∀ R, (plan R).working.retainedJoins = R.retainedJoins)
    (later : ∀ O R, LaterRequestExtension O R → LaterRequestExtension O (plan R).working)
    (keeps : ∀ R₀ R', LaterRequestExtension (plan R₀).working R' →
      R'.ordinary.larger ⊆ (plan R₀).working.ordinary.larger →
      OrdinaryRoomFits K ((plan R₀).working.withRoom R'.ordinary) R' → (plan R').working.ordinary = R'.ordinary)
    (fits : ∀ R₀ R', LaterRequestExtension (plan R₀).working R' →
      R'.ordinary.larger ⊆ (plan R₀).working.ordinary.larger →
      OrdinaryRoomFits K ((plan R₀).working.withRoom R'.ordinary) R' →
      OrdinaryRoomFits K ((plan R₀).working.withRoom R'.ordinary) (plan R').working)
    (ordinary : ∀ R (t : Space n), (fun j => (t j : ℂ)) ∈ (plan R).working.ordinary.larger → t ∈ K.ordinaryDomain)
    (estimates : ∀ R {t : ℕ} (ι : Type) (A : ControlledPacketTests F b (plan R).working ι), A.InAngularRooms →
      V.Carries A → ∀ seed : Fin (t + 1) → ∀ i, PacketFlagEvaluation K (A.test i),
        (∀ e i, (seed e i).lift = V.mark (A.test i).path.freeLog) →
        SeedCutoffAgreement (Y := fun _ : Fin (t + 1) => FrameAtom.context K) seed →
        ∃ far : RateThreshold m, CommonFar A far ∧
          ServedOn A (fun _ : Fin (t + 1) => FrameAtom.context K) (fun _ => RequestCuts.ofPlan (plan R)) seed far
            (fun _ => g) fun _ => univ) :
    ServedRequests V (fun _ : Fin s => FrameAtom.context K) (fun _ => g) where
  Answer := PlannedAnswer m n k b
  working a := Sum.elim (fun R => (plan R).working) id a
  On a P := Sum.elim (fun _ => True) (fun _ => P = ∅) a
  on_subset a P P' sub on := by
    cases a with
    | inl R => trivial
    | inr R => exact subset_empty_iff.mp (on ▸ sub)
  cuts a e on := by
    cases a with
    | inl R => exact RequestCuts.ofPlan (plan R)
    | inr R => exact absurd on (singleton_ne_empty e)
  ordinary a e on := by
    cases a with
    | inl R => exact ordinary R
    | inr R => exact absurd on (singleton_ne_empty e)
  initial R := ⟨Sum.inl R, trivial, plannedRequest_pays _, joins R⟩
  later a P R on extension := by
    by_cases empty : P = ∅
    · refine ⟨Sum.inr R, empty, paysFiniteRequest_refl R, extension, rfl, fun _ => ⟨subset_rfl, ?_⟩⟩
      rw [empty]
      exact fun e he => he.elim
    · obtain ⟨e, he⟩ := nonempty_iff_ne_empty.mpr empty
      cases a with
      | inr R₀ => exact absurd on empty
      | inl R₀ =>
        refine ⟨Sum.inl R, trivial, plannedRequest_pays _, later _ _ extension, joins R, fun fit => ?_⟩
        have inside := laterRequestExtension_room_subset extension
        have kept := keeps R₀ R extension inside (fit e he)
        refine ⟨?_, fun _ _ => fits R₀ R extension inside (fit e he)⟩
        change R.ordinary.larger ⊆ (plan R).working.ordinary.larger
        rw [kept]
  good _ _ := univ
  columns a := ⟨univ, 0, isOpen_univ, mem_univ _, univ_meetsCurves _⟩
  estimates a t index on ι A angular carried seed marks agree := by
    cases a with
    | inr R₀ => exact absurd on (Set.Nonempty.ne_empty ⟨_, mem_range_self (f := index) 0⟩)
    | inl R => exact estimates R ι A angular carried seed marks agree

/-- A planned scalar has the served law for all lists of its repetitions. -/
theorem plannedRequests_servedLaw (shape : ∀ L L', L.SameGrowthShape L' → g L = g L')
    (joins : ∀ R, (plan R).working.retainedJoins = R.retainedJoins)
    (later : ∀ O R, LaterRequestExtension O R → LaterRequestExtension O (plan R).working)
    (keeps : ∀ R₀ R', LaterRequestExtension (plan R₀).working R' →
      R'.ordinary.larger ⊆ (plan R₀).working.ordinary.larger →
      OrdinaryRoomFits K ((plan R₀).working.withRoom R'.ordinary) R' → (plan R').working.ordinary = R'.ordinary)
    (fits : ∀ R₀ R', LaterRequestExtension (plan R₀).working R' →
      R'.ordinary.larger ⊆ (plan R₀).working.ordinary.larger →
      OrdinaryRoomFits K ((plan R₀).working.withRoom R'.ordinary) R' →
      OrdinaryRoomFits K ((plan R₀).working.withRoom R'.ordinary) (plan R').working)
    (ordinary : ∀ R (t : Space n), (fun j => (t j : ℂ)) ∈ (plan R).working.ordinary.larger → t ∈ K.ordinaryDomain)
    (estimates : ∀ R {t : ℕ} (ι : Type) (A : ControlledPacketTests F b (plan R).working ι), A.InAngularRooms →
      V.Carries A → ∀ seed : Fin (t + 1) → ∀ i, PacketFlagEvaluation K (A.test i),
        (∀ e i, (seed e i).lift = V.mark (A.test i).path.freeLog) →
        SeedCutoffAgreement (Y := fun _ : Fin (t + 1) => FrameAtom.context K) seed →
        ∃ far : RateThreshold m, CommonFar A far ∧
          ServedOn A (fun _ : Fin (t + 1) => FrameAtom.context K) (fun _ => RequestCuts.ofPlan (plan R)) seed far
            (fun _ => g) fun _ => univ) :
    ServedLaw V (fun _ : Fin s => FrameAtom.context K) :=
  ⟨fun _ => g, fun _ => shape, ⟨plannedRequests V s g plan joins later keeps fits ordinary estimates⟩⟩

#print axioms laterRequestExtension_room_subset
#print axioms plannedRequests
#print axioms plannedRequests_servedLaw

end Hilbert16.CleanRoom.JointGrowth
