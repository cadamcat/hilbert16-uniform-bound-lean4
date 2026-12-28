import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.RequestRooms.AngularRooms
/-! # The law of a list read at one of its members

The members of a list share the background atlas, the backgrounds, the logarithms, the real lift and the free domain of
the frame. A served chart of the frame therefore serves the frame of every member whose real room lies in that of the
frame: the chart has the backgrounds and logarithms of the member, and its real lift is the member's on the member's
real room (`ServedChart.toMember`). The list, its answers and the service of the chart do not read the frame core beyond
these, so they are a list, answers and a service over the frame of the member. A flag evaluation of the member is one of
the frame with the same lifts. So the law of a list passes to the frame of a member whose real room holds those of all
members (`FiniteListLaw.toMember`, `ListedLaw.toMember`).
Source: `03-separation.tex:78–112,1211–1287`; `04-calculus.tex:34–77,223–241,280–313,663–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- An evaluation of a lifted function is one of every equal lifted function, with the same lift and jets. -/
def _root_.Hilbert16.Blueprint.LiftedEvaluation.ofEq {d : ℕ} {g g' : LiftedFunction Tag d} (same : g = g') {D : Set ℂ}
    {input : ℂ → ComplexSpace d} (E : LiftedEvaluation g D input) : LiftedEvaluation g' D input :=
  ⟨E.lift, E.jet, by subst same; exact E.locally_represented⟩

/-- A flag evaluation of a member is one of the frame with the same lifts, backgrounds and logarithms; the cutoffs of
the frame are evaluated nowhere. -/
def _root_.Hilbert16.Blueprint.PacketFlagEvaluation.ofMember (P : FrameAtom C) {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketFlagEvaluation P.core T) : PacketFlagEvaluation C T where
  lift := E.lift
  root_lifts := by
    have band : C.firstBand = P.core.firstBand := Fin.ext (C.firstBand_zero.trans P.core.firstBand_zero.symm)
    rw [band]
    exact E.root_lifts
  background sign j l := (E.background sign j l).ofEq (congrFun (congrFun (congrFun P.background_frame sign) j) l)
  logarithm sign j l := (E.logarithm sign j l).ofEq (congrFun (congrFun (congrFun P.logarithm_frame sign) j) l)
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := E.background_identity
  logarithm_identity := E.logarithm_identity
  cutoffDomain _ := ∅
  cutoff _ := ⟨E.lift true C.firstBand, fun _ _ => 0, fun _ hz => hz.elim⟩

end Hilbert16.CleanRoom.JointGrowth

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- A served chart of a frame serves the frame of a member whose real room lies in the frame's.
Source: `04-calculus.tex:36–77,223–241`. -/
def ServedChart.toMember (V : ServedChart C) (P : FrameAtom C) (inside : P.core.realDomain ⊆ C.realDomain) :
    ServedChart P.core where
  chart := V.chart
  background := V.background.trans P.background_frame.symm
  logarithm := V.logarithm.trans P.logarithm_frame.symm
  lift x hx := (V.lift x (inside hx)).trans (congrFun P.realLift_frame x).symm
  level := V.level
  level_nonneg := V.level_nonneg
  region := V.region
  slow := V.slow
  served := V.served
  mark := V.mark
  order := V.order
  power := V.power
  room := V.room
  serves_at_power := V.serves_at_power
  first_mark := V.first_mark

end Hilbert16.CleanRoom

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- A member of a list over the frame of another member. -/
def _root_.Hilbert16.Blueprint.FrameAtom.toMember (Y P : FrameAtom C) : FrameAtom P.core :=
  ⟨Y.core, Y.backgroundAtlas_frame.trans P.backgroundAtlas_frame.symm, Y.background_frame.trans P.background_frame.symm,
    Y.logarithm_frame.trans P.logarithm_frame.symm, Y.realLift_frame.trans P.realLift_frame.symm,
    Y.freeDomain_frame.trans P.freeDomain_frame.symm⟩

variable {V : ServedChart C} {P : FrameAtom C} {inside : P.core.realDomain ⊆ C.realDomain}

/-- The joint estimates of a list read only the cores of its members. -/
def OwnEstimates.toMember {u : ℕ} {W : ListRequest m n k u b} {ι : Type} {A : ControlledPacketTests F b W.controls ι}
    {L : Fin u → FrameAtom C} (J : OwnEstimates W A L) : OwnEstimates W A fun e => (L e).toMember P :=
  { J with }

/-- The reply of a list reads only the cores of its members. -/
theorem ListReply.toMember {u : ℕ} {W : ListRequest m n k u b} {ι : Type} {A : ControlledPacketTests F b W.controls ι}
    {L : Fin u → FrameAtom C} {cuts : ∀ e, WorkingCuts (L e).core (W.member e)}
    {seed : ∀ e i, PacketFlagEvaluation (L e).core ((A.withItems (W.items e)).test i)}
    {G : Fin u → PacketRequest m n k b → ℝ} {Good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k))}
    (h : ListReply W A L cuts seed G Good) : ListReply W A (fun e => (L e).toMember P) cuts seed G Good := by
  obtain ⟨J, rest⟩ := h
  exact ⟨J.toMember, rest⟩

/-- The answers of a list over the frame of one of its members whose real room lies in the frame's.
Source: `03-separation.tex:91–112,1211–1254`; `04-calculus.tex:34–77,223–241`. -/
def ListAnswers.toMember {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ} (S : ListAnswers V L G)
    (P : FrameAtom C) (inside : P.core.realDomain ⊆ C.realDomain) :
    ListAnswers (V.toMember P inside) (fun e => (L e).toMember P) G where
  Answer := S.Answer
  working := S.working
  On := S.On
  on_subset := S.on_subset
  cuts := S.cuts
  cuts_canonical := S.cuts_canonical
  ordinary := S.ordinary
  fits := S.fits
  initial := S.initial
  later := S.later
  later_bounded := S.later_bounded
  good := S.good
  reply a _ index on ι A angular carried seed marks δ hδ :=
    (S.reply a index on ι A angular carried seed marks δ hδ).toMember

/-- The service of a chart is a service of the chart over the frame of a member. -/
theorem RoomService.toMember {near : Set (ComplexSpace n)} (S : RoomService V near) (P : FrameAtom C)
    (inside : P.core.realDomain ⊆ C.realDomain) : RoomService (V.toMember P inside) near :=
  ⟨S.neighbourhood, S.slow, S.rooms⟩

/-- A scalar read at the marks over the frame is read at the marks over the frame of a member. -/
theorem ReadsAtMarks.toMember {K : PacketCore Tag F n b} (h : ReadsAtMarks V.carrier V.mark K) (P : FrameAtom C)
    (inside : P.core.realDomain ⊆ C.realDomain) : ReadsAtMarks (V.toMember P inside).carrier V.mark K :=
  fun A angular carried seed => h A angular carried fun i => (seed i).ofMember P

/-- The law of a finite list passes to the frame of a member whose real room lies in the frame's and holds the real
rooms of all members. -/
theorem FiniteListLaw.toMember {V : ServedChart C} {near : Set (ComplexSpace n)} {order : ℕ} {L : Fin v → FrameAtom C}
    (law : FiniteListLaw V near order L) (p : Fin v) (inside : (L p).core.realDomain ⊆ C.realDomain)
    (members : ∀ e, (L e).core.realDomain ⊆ (L p).core.realDomain) :
    FiniteListLaw (V.toMember (L p) inside) near order fun e => (L e).toMember (L p) where
  service := law.service.toMember (L p) inside
  background_marks l := by
    rw [(L p).backgroundAtlas_frame]
    exact law.background_marks l
  marks e := law.marks e
  reads := ⟨ReadsAtMarks.toMember (law.reads.2 p) (L p) inside,
    fun e => ReadsAtMarks.toMember (law.reads.2 e) (L p) inside⟩
  coherent e := law.coherent e
  answered := by
    obtain ⟨G, shape, ⟨S⟩⟩ := law.answered
    exact ⟨G, shape, ⟨S.toMember (L p) inside⟩⟩
  inside e := members e
  zero_pruned e := law.zero_pruned e

/-- The law of a list passes to the frame of a member whose real room holds the real rooms of all members, at a real
regime of the member. -/
theorem ListedLaw.toMember {L : Fin v → FrameAtom C} (h : ListedLaw C L) (p : Fin v)
    (members : ∀ e, (L e).core.realDomain ⊆ (L p).core.realDomain) (regime : PacketRegimeWitness (L p).core) :
    ListedLaw (L p).core fun e => (L e).toMember (L p) := by
  obtain ⟨V, near, order, law, one, -, -, -⟩ := h
  have inside : (L p).core.realDomain ⊆ C.realDomain := law.inside p
  exact ⟨V.toMember (L p) inside, near, order, law.toMember p inside members, one, ⟨regime⟩, p, rfl⟩

namespace ReserveDraft

/-- Keep the earlier reference and literal answer over the frame of a listed member. -/
def PreparedListAnswers.toMember {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ} (S : PreparedListAnswers V L G)
    (P : FrameAtom C) (inside : P.core.realDomain ⊆ C.realDomain) :
    PreparedListAnswers (V.toMember P inside) (fun e => (L e).toMember P) G where
  Answer := S.Answer
  working := S.working
  On := S.On
  on_subset := S.on_subset
  cuts := S.cuts
  cuts_canonical := S.cuts_canonical
  ordinary := S.ordinary
  fits := S.fits
  initial := S.initial
  later := S.later
  later_bounded := S.later_bounded
  good := S.good
  reserve := S.reserve
  reserve_nonnegative := S.reserve_nonnegative
  reply a _ index on ι A angular carried seed marks δ hδ :=
    (S.reply a index on ι A angular carried seed marks δ hδ).toMember

#print axioms PreparedListAnswers.toMember

end ReserveDraft

#print axioms Hilbert16.Blueprint.PacketFlagEvaluation.ofMember
#print axioms Hilbert16.CleanRoom.ServedChart.toMember
#print axioms ListAnswers.toMember
#print axioms RoomService.toMember
#print axioms ReadsAtMarks.toMember
#print axioms FiniteListLaw.toMember
#print axioms ListedLaw.toMember

end Hilbert16.CleanRoom.JointGrowth
