import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ColumnLaw
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # The law of a finite list

One statement for everything which the calculus carries about a finite list of scalars over one frame.
The frame has a served chart, which fixes the determinations of every free path. A finite request is refined by
a served one. The served request fixes the ordinary room, the angular ceilings, the finite truncations with their
child uses, and the good real inputs at each choice of determinations. After that, on every family which the
chart carries in its angular rooms, at the determinations of the chart and at common cutoffs, the list has its
joint estimates past a common far threshold. A later finite request on the same path keeps
the joins which are already selected and is served again. The growth constants depend on the shape of the
smaller request alone. The germs of every member are determined by finitely many real jets.

The joint law of the list keeps the histories, probes and independent tests of the members. It is a part of
the statement, so that every reader of the joint law can use the law of the list.
Source: `03-separation.tex:91–205,1107–1115,1211–1254`;
`04-calculus.tex:34–77,90–134,223–241,407–429,1068–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {W : PacketRequest m n k b} {ι : Type}

/-- The finite truncations of the transitions of a request, for a scalar and for the backgrounds of its
frame. They are chosen before every family. The request contains the uses of all retained children on the
fringe of their parent. Source: `03-separation.tex:91–98,132–147`; `04-calculus.tex:46–57,141–158,280–304`. -/
structure RequestCuts (K : PacketCore Tag F n b) (W : PacketRequest m n k b) where
  truncation : ∀ t ∈ W.transitions, PrefixTruncation K.tree t.sign t.band t.prefixValues t.budget
  truncation_terms : ∀ t ht, ∀ a ∈ (truncation t ht).terms, a < max 0 t.budget + 1
  child_use : ∀ t ht a, a ∈ (truncation t ht).terms →
    ({ sign := t.sign, label := PacketLabel.child t.band t.prefixValues a, backgroundNode := none,
       owner := t.band, region := .fringe } : PacketDomainUse m) ∈ W.domainUses
  backgroundTruncation : ∀ l sign j t, t ∈ W.transitions → t.Matches sign j 0 →
    PrefixTruncation (K.backgroundAtlas l).tree sign j 0 t.budget
  backgroundTruncation_terms : ∀ l sign j t ht matchAt,
    ∀ a ∈ (backgroundTruncation l sign j t ht matchAt).terms, a < max 0 t.budget + 1
  background_child_use : ∀ l sign j t ht matchAt a, a ∈ (backgroundTruncation l sign j t ht matchAt).terms →
    ({ sign := sign, label := PacketLabel.child j 0 a, backgroundNode := some l, owner := j,
       region := .fringe } : PacketDomainUse m) ∈ W.domainUses

/-- The truncations of a finite plan. -/
def RequestCuts.ofPlan {K : PacketCore Tag F n b} {R : PacketRequest m n k b} (P : PlannedPacketRequest K R) :
    RequestCuts K P.working where
  truncation := P.truncation
  truncation_terms := P.truncation_terms
  child_use := P.child_use
  backgroundTruncation := P.backgroundTruncation
  backgroundTruncation_terms := P.backgroundTruncation_terms
  background_child_use := P.background_child_use

/-- The joint estimates of a list on one controlled family, evaluated on this very family at the retained
determinations: common constants, common thresholds and common sources for all members, the losses of each
member at the sources of every other member, simultaneous safe columns, the chosen truncations, the fixed
growth constants, and no exceptional growth above the good real inputs of each member of the family. The common
threshold and the losses use the rate and gap inequalities of the family alone.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127,407–429`. -/
def ServedOn (A : ControlledPacketTests F b W ι) (Y : Fin s → FrameAtom C)
    (cuts : ∀ e, RequestCuts (Y e).core W) (seed : ∀ e i, PacketFlagEvaluation (Y e).core (A.test i))
    (far : RateThreshold m) (growth : Fin s → PacketRequest m n k b → ℝ) (Good : ι → Set (Space (n + k))) : Prop :=
  ∃ (E : ∀ e i, PacketEvaluation (Y e).core (A.test i))
    (J : FrameEstimates A s Y E (fun _ _ _ _ => True)),
    (∀ e i, (J.evaluation e i).lift = (seed e i).lift) ∧
    (∀ e i c word z, z ∈ (J.evaluation e i).cutoffDomain c → z ∈ (seed e i).cutoffDomain c →
      ((J.evaluation e i).cutoff c).jet word z = ((seed e i).cutoff c).jet word z) ∧
    (∀ i z, ForwardTarget A far i z → J.commonThreshold.Ready (A.test i).path z.re) ∧
    (∀ e t ht, ((J.bounds e).transition t ht).truncation = (cuts e).truncation t ht) ∧
    (∀ e l sign j t ht matchAt, ((J.bounds e).background_transition l sign j t ht matchAt).truncation =
      (cuts e).backgroundTruncation l sign j t ht matchAt) ∧
    (∀ ε : ℝ, 0 < ε → ∃ (c : ℝ) (H : RateThreshold m), 0 ≤ c ∧ CommonFar A H ∧
      ∀ e e' (src : PacketSourceIndex (J.bounds e').toUniformPacketBounds),
        NumericalCrossLossAt (J.bounds e).toUniformPacketBounds (J.bounds e).fixedSourceLossData src
          ⟨(J.bounds e).threshold.comparisons ++ (J.bounds e').threshold.comparisons ++ H.comparisons⟩ ε c
          (J.crossJoinWeight e e')) ∧
    (∀ e L, L.Refines W → PacketLabelGrowth A (J.evaluation e) L (growth e L)) ∧
    ∃ K : ℝ, ∀ e i z, ForwardTarget A far i z → packetRealSourcePath (A.test i) z.re ∈ Good i →
      ColumnGrowth W (J.evaluation e i) K z

/-- The served requests of a list with given growth constants over a served chart of its frame. A request is
answered for some members of the list, and then for all parts of them.
* Every finite request is paid by one which is answered for the whole list, with the same retained joins.
* Every later extension of an answered request is paid by a later extension of it which is answered for the same
  members, with the retained joins of the later request. Its ordinary room may be narrower; if the ordinary room of
  the later request fits the new labels of these members, then this room is kept and fits the new answer.
* The real points of the room of an answer lie in the ordinary domains of its members.
* Each answer fixes good real inputs for each choice of determinations. Every slow real curve over a tuned free path
  meets them, at the determinations of its path, in each safe interval, with the entering windows.
* The members of an answer, also with repetitions, are estimated together on every family which the chart carries in
  the angular rooms of the answer, at the determinations of the chart and at common cutoffs.
Source: `03-separation.tex:91–112,149–172,1107–1115,1146–1162,1211–1254`; `04-calculus.tex:34–77,95–134,223–241`. -/
structure ServedRequests (V : ServedChart C) (Y : Fin s → FrameAtom C)
    (growth : Fin s → PacketRequest m n k b → ℝ) where
  Answer : Type
  working : Answer → PacketRequest m n k b
  On : Answer → Set (Fin s) → Prop
  on_subset : ∀ a P P', P' ⊆ P → On a P → On a P'
  cuts : ∀ a e, On a {e} → RequestCuts (Y e).core (working a)
  ordinary : ∀ a e, On a {e} → ∀ t : Space n, (fun j => (t j : ℂ)) ∈ (working a).ordinary.larger →
    t ∈ (Y e).core.ordinaryDomain
  initial : ∀ R, ∃ a, On a univ ∧ PaysFiniteRequest R (working a) ∧ (working a).retainedJoins = R.retainedJoins
  later : ∀ a P R, On a P → LaterRequestExtension (working a) R → ∃ a', On a' P ∧
    PaysFiniteRequest R (working a') ∧ LaterRequestExtension (working a) (working a') ∧
    (working a').retainedJoins = R.retainedJoins ∧
    ((∀ e ∈ P, OrdinaryRoomFits (Y e).core ((working a).withRoom R.ordinary) R) →
      R.ordinary.larger ⊆ (working a').ordinary.larger ∧
      ∀ e ∈ P, OrdinaryRoomFits (Y e).core ((working a).withRoom R.ordinary) (working a'))
  good : Answer → (Bool → Fin m → Tag) → Set (Space (n + k))
  columns : ∀ a, ∃ (near : Set (ComplexSpace n)) (order : ℕ), IsOpen near ∧ complexify b ∈ near ∧
    MeetsCurves V.chart (fun f _ => good a (V.mark f)) near order (working a).safeIntervalLength
      (working a).collarWindowConstant
  estimates : ∀ a {t : ℕ} (index : Fin (t + 1) → Fin s) (on : On a (range index)) (ι : Type)
    (A : ControlledPacketTests F b (working a) ι), A.InAngularRooms → V.Carries A →
    ∀ seed : ∀ e i, PacketFlagEvaluation (Y (index e)).core (A.test i),
      (∀ e i, (seed e i).lift = V.mark (A.test i).path.freeLog) → SeedCutoffAgreement seed →
      ∃ far : RateThreshold m, CommonFar A far ∧
        ServedOn A (fun e => Y (index e))
          (fun e => cuts a (index e) (on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self e)) on)) seed far
          (fun e => growth (index e)) fun i => good a (V.mark (A.test i).path.freeLog)

/-- The estimates of a finite list on the families of its answered requests. The growth constants depend on
the shape of the smaller request alone and are fixed first.
Source: `03-separation.tex:91–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,95–134,407–429,1068–1105`. -/
def ServedLaw (V : ServedChart C) (Y : Fin s → FrameAtom C) : Prop :=
  ∃ growth : Fin s → PacketRequest m n k b → ℝ,
    (∀ e L L', L.SameGrowthShape L' → growth e L = growth e L') ∧ Nonempty (ServedRequests V Y growth)

/-- The local germs of a scalar are determined by finitely many common real jets. The order does not depend
on the finite request. Source: `03-separation.tex:101–103`; `04-calculus.tex:95–99,223–232`. -/
def Coherent (C : PacketCore Tag F n b) : Prop :=
  ∃ order : ℕ, ∀ plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R, PacketCoherence C order plan

/-- The law of a finite list over a frame. The initial scalar has it, and every evaluated list keeps it.
Source: `03-separation.tex:91–205,1107–1115,1211–1254`;
`04-calculus.tex:34–77,90–134,223–241,407–429,1068–1105`. -/
structure ListLaw (C : PacketCore Tag F n b) (Y : Fin s → FrameAtom C) : Prop where
  joint : JointLaw C Y
  coherent : ∀ e, Coherent (Y e).core
  served : ∃ V : ServedChart C, ServedLaw V Y

/-- The answered requests of a list answer every part of it: a part is answered where its members are.
Source: `03-separation.tex:91–112,1211–1254`. -/
def ServedRequests.select {V : ServedChart C} {t : ℕ} {Y : Fin s → FrameAtom C}
    {growth : Fin s → PacketRequest m n k b → ℝ} (S : ServedRequests V Y growth) (index : Fin t → Fin s) :
    ServedRequests V (fun e => Y (index e)) fun e => growth (index e) where
  Answer := S.Answer
  working := S.working
  On a P := S.On a (index '' P)
  on_subset a P P' sub on := S.on_subset a _ _ (image_mono sub) on
  cuts a e on := S.cuts a (index e) (by simpa only [image_singleton] using on)
  ordinary a e on := S.ordinary a (index e) (by simpa only [image_singleton] using on)
  initial R := by
    obtain ⟨a, on, pays, joins⟩ := S.initial R
    exact ⟨a, S.on_subset a _ _ (subset_univ _) on, pays, joins⟩
  later a P R on extension := by
    obtain ⟨a', on', pays, next, joins, room⟩ := S.later a (index '' P) R on extension
    refine ⟨a', on', pays, next, joins, fun fits => ?_⟩
    obtain ⟨kept, fit⟩ := room (by
      rintro _ ⟨e, he, rfl⟩
      exact fits e he)
    exact ⟨kept, fun e he => fit (index e) (mem_image_of_mem index he)⟩
  good := S.good
  columns := S.columns
  estimates a u part on ι A angular carried seed marks agree := by
    have on' : S.On a (range (fun e => index (part e))) := by
      rw [show (fun e => index (part e)) = index ∘ part from rfl, range_comp]
      exact on
    exact S.estimates a (fun e => index (part e)) on' ι A angular carried seed marks agree

/-- The law passes to every part of the list. -/
theorem ServedLaw.select {V : ServedChart C} {t : ℕ} {Y : Fin s → FrameAtom C} (law : ServedLaw V Y)
    (index : Fin t → Fin s) : ServedLaw V (fun e => Y (index e)) := by
  obtain ⟨growth, shape, ⟨S⟩⟩ := law
  exact ⟨fun e => growth (index e), fun e => shape (index e), ⟨S.select index⟩⟩

#print axioms ServedRequests.select
#print axioms ServedLaw.select

end Hilbert16.CleanRoom.JointGrowth
