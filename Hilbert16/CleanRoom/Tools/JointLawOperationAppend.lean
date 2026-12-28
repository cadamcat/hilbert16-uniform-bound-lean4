import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawAppendRequests
import Hilbert16.CleanRoom.Tools.JointLawGrowthReaders
import Hilbert16.CleanRoom.Tools.JointLawOperationAdmission
import Hilbert16.CleanRoom.Tools.JointLawOperationPlans
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.FlagPaths.FamilyCapControl
import Hilbert16.RequestRooms.AngularRooms
/-! # Appending a planned datum to a joint law -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

variable {Tag : Type} {m n k t : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Y : Fin t → FrameAtom C} {Z : FrameAtom C}
  {R W : PacketRequest m n k b} {ι : Type}

private def castDatum {K K' : FrameAtom C} (h : K = K')
    (D : PacketData K.core) : PacketData K'.core :=
  (congrArg (fun X => PacketData X.core) h).mp D

private theorem castDatum_receipts {K K' : FrameAtom C} (h : K = K') (D : PacketData K.core)
    (receipt : DatumReceipts D) : DatumReceipts (castDatum h D) := by
  subst K'
  exact receipt

private theorem castDatum_carries {K K' : FrameAtom C} (h : K = K') (D : PacketData K.core)
    {A : ControlledPacketTests F b W ι} (carried : (castDatum h D).carrier.Carries A) : D.carrier.Carries A := by
  subst K'
  exact carried

private theorem castDatum_working {K K' : FrameAtom C} (h : K = K') (D : PacketData K.core)
    (R : PacketRequest m n k b) : ((castDatum h D).plan R).working = (D.plan R).working := by
  subst K'
  rfl

private theorem castDatum_admitted {K K' : FrameAtom C} (h : K = K') (D : PacketData K.core)
    (A : ControlledPacketTests F b W ι)
    (fit : ((castDatum h D).plan R).working.Refines W)
    (order : ((castDatum h D).plan R).working.taylorOrder = W.taylorOrder)
    (fit' : (D.plan R).working.Refines W) (order' : (D.plan R).working.taylorOrder = W.taylorOrder)
    (cov : (A.weaken fit order).Covers ((castDatum h D).plan R).comparisons)
    (rooms : (castDatum h D).familyRooms R ι (A.weaken fit order)) :
    (A.weaken fit' order').Covers (D.plan R).comparisons ∧
      D.familyRooms R ι (A.weaken fit' order') := by
  subst K'
  exact ⟨cov, rooms⟩

private def castFlag {K K' : FrameAtom C} (h : K = K') {T : PacketTest F n b W}
    (seed : PacketFlagEvaluation K.core T) : PacketFlagEvaluation K'.core T :=
  (congrArg (fun X => PacketFlagEvaluation X.core T) h).mp seed

private theorem castFlag_lift {K K' : FrameAtom C} (h : K = K') {T : PacketTest F n b W}
    (seed : PacketFlagEvaluation K.core T) : (castFlag h seed).lift = seed.lift := by
  subst K'
  rfl

private theorem castFlag_cutoffAgreement {X X' K K' : FrameAtom C} (h : X = X') (k : K = K')
    {T : PacketTest F n b W} (left : PacketFlagEvaluation X.core T) (right : PacketFlagEvaluation K.core T)
    (agrees : ∀ c c', X.core.cutoff c = K.core.cutoff c' →
      (left.cutoff c).lift = (right.cutoff c').lift) :
    ∀ c c', X'.core.cutoff c = K'.core.cutoff c' →
      ((castFlag h left).cutoff c).lift = ((castFlag k right).cutoff c').lift := by
  subst X'
  subst K'
  exact agrees

/-- The extended list uses the selected old datums and one output datum. -/
def appendDatums (D : DatumFamily Y) (P : PacketData Z.core) : DatumFamily (Fin.snoc (α := fun _ => FrameAtom C) Y Z) :=
  Fin.snoc (α := fun e => PacketData (Fin.snoc (α := fun _ => FrameAtom C) Y Z e).core)
    (fun e => castDatum (Fin.snoc_castSucc (α := fun _ => FrameAtom C) Z Y e).symm (D e))
    (castDatum (Fin.snoc_last (α := fun _ => FrameAtom C) Z Y).symm P)

private theorem appendDatums_old (D : DatumFamily Y) (P : PacketData Z.core) (e : Fin t) :
    appendDatums D P e.castSucc = castDatum (Fin.snoc_castSucc (α := fun _ => FrameAtom C) Z Y e).symm (D e) :=
  Fin.snoc_castSucc _ _ e

private theorem appendDatums_last (D : DatumFamily Y) (P : PacketData Z.core) :
    appendDatums D P (Fin.last t) = castDatum (Fin.snoc_last (α := fun _ => FrameAtom C) Z Y).symm P :=
  Fin.snoc_last _ _

theorem appendDatums_receipts (D : DatumFamily Y) (P : PacketData Z.core)
    (old : ∀ e, DatumReceipts (D e)) (out : DatumReceipts P) :
    ∀ e, DatumReceipts (appendDatums D P e) := by
  intro e
  induction e using Fin.lastCases with
  | last => rw [appendDatums_last]; exact castDatum_receipts _ _ out
  | cast e => rw [appendDatums_old]; exact castDatum_receipts _ _ (old e)

/-- The output datum's plan for each request includes the selected old plan at
the source request and uses the same Taylor order. -/
structure AppendSchedule (D : DatumFamily Y) (Z : FrameAtom C)
    (source : PacketRequest m n k b → PacketRequest m n k b) where
  old : ∀ R, RequestSelection D (source R)
  output : PacketData Z.core
  requested : ∀ R : PacketRequest m n k b, R.Refines (source R)
  fits : ∀ R, (old R).working.Refines (output.plan R).working
  order : ∀ R, (old R).working.taylorOrder = (output.plan R).working.taylorOrder

namespace AppendSchedule

variable {D : DatumFamily Y} {source : PacketRequest m n k b → PacketRequest m n k b}
  (S : AppendSchedule D Z source)

abbrev datums : DatumFamily (Fin.snoc (α := fun _ => FrameAtom C) Y Z) := appendDatums D S.output

abbrev asks (R : PacketRequest m n k b) : Fin (t + 1) → PacketRequest m n k b :=
  Fin.snoc (S.old R).requests R

abbrev working (R : PacketRequest m n k b) := (S.output.plan R).working

private theorem old_working (R : PacketRequest m n k b) (e : Fin t) :
    ((S.datums e.castSucc).plan (S.asks R e.castSucc)).working =
      ((D e).plan ((S.old R).requests e)).working := by
  rw [datums, asks, appendDatums_old, Fin.snoc_castSucc, castDatum_working]

private theorem last_working (R : PacketRequest m n k b) :
    ((S.datums (Fin.last t)).plan (S.asks R (Fin.last t))).working = S.working R := by
  rw [datums, asks, appendDatums_last, Fin.snoc_last, castDatum_working]

theorem member_fits (R : PacketRequest m n k b) (e : Fin (t + 1)) :
    ((S.datums e).plan (S.asks R e)).working.Refines (S.working R) := by
  induction e using Fin.lastCases with
  | last => rw [last_working]; exact PacketRequest.refines_refl _
  | cast e => rw [old_working]; exact ((S.old R).fits e).trans (S.fits R)

theorem member_order (R : PacketRequest m n k b) (e : Fin (t + 1)) :
    ((S.datums e).plan (S.asks R e)).working.taylorOrder = (S.working R).taylorOrder := by
  induction e using Fin.lastCases with
  | last => rw [last_working]
  | cast e => rw [old_working]; exact ((S.old R).order e).trans (S.order R)

abbrev oldFamily (A : ControlledPacketTests F b (S.working R) ι) :=
  A.weaken (S.fits R) (S.order R)

def oldSeeds {A : ControlledPacketTests F b (S.working R) ι}
    (seed : ∀ e i, PacketFlagEvaluation (Fin.snoc (α := fun _ => FrameAtom C) Y Z e).core (A.test i))
    (e : Fin t) (i : ι) : PacketFlagEvaluation (Y e).core (A.test i) :=
  castFlag (Fin.snoc_castSucc (α := fun _ => FrameAtom C) Z Y e) (seed e.castSucc i)

abbrev sourceSeeds {A : ControlledPacketTests F b (S.working R) ι}
    (seed : ∀ e i, PacketFlagEvaluation (Fin.snoc (α := fun _ => FrameAtom C) Y Z e).core (A.test i)) :=
  fun e i => weakenFlag (S.oldSeeds seed e i) (S.fits R)

/-- For each admitted family, the source is the response of the selected old
list on its shortened tests, with the original cutoff germs and tag lifts. -/
theorem source_response (A : ControlledPacketTests F b (S.working R) ι)
    (covers : ∀ e, (A.weaken (S.member_fits R e) (S.member_order R e)).Covers
      ((S.datums e).plan (S.asks R e)).comparisons)
    (rooms : ∀ e, (S.datums e).familyRooms (S.asks R e) ι
      (A.weaken (S.member_fits R e) (S.member_order R e)))
    (seed : ∀ e i, PacketFlagEvaluation (Fin.snoc (α := fun _ => FrameAtom C) Y Z e).core (A.test i))
    (lifts : ∀ e e' i sign j, (seed e i).lift sign j = (seed e' i).lift sign j)
    (cutoffs : SeedCutoffAgreement seed)
    (cap : FamilyCapControl A.test) (taylor : Nonempty (OrdinaryTaylorControl A (S.working R).taylorOrder)) :
    ∃ far, CommonFar (S.oldFamily A) far ∧
      JointResponse (S.oldFamily A) Y (S.sourceSeeds seed) far (source R) (datumGrowth D) := by
  have admission {K : FrameAtom C} (P : PacketData K.core) (r : PacketRequest m n k b)
      (e : Fin (t + 1)) (h : K = Fin.snoc (α := fun _ => FrameAtom C) Y Z e)
      (datum : S.datums e = castDatum h P) (request : S.asks R e = r)
      (fit : (P.plan r).working.Refines (S.working R))
      (order : (P.plan r).working.taylorOrder = (S.working R).taylorOrder) :
      (A.weaken fit order).Covers (P.plan r).comparisons ∧
        P.familyRooms r ι (A.weaken fit order) := by
    have H (Q : PacketData (Fin.snoc (α := fun _ => FrameAtom C) Y Z e).core) (r' : PacketRequest m n k b)
        (fit' : (Q.plan r').working.Refines (S.working R))
        (order' : (Q.plan r').working.taylorOrder = (S.working R).taylorOrder)
        (cov : (A.weaken fit' order').Covers (Q.plan r').comparisons)
        (room : Q.familyRooms r' ι (A.weaken fit' order'))
        (hQ : Q = castDatum h P) (hr : r' = r) :=
      by
        subst Q
        subst r'
        exact castDatum_admitted h P A fit' order' fit order cov room
    exact H _ _ _ _ (covers e) (rooms e) datum request
  have admitted (e : Fin t) := admission (D e) ((S.old R).requests e) e.castSucc
    (Fin.snoc_castSucc (α := fun _ => FrameAtom C) Z Y e).symm
    (appendDatums_old D S.output e) (Fin.snoc_castSucc (α := fun _ => PacketRequest m n k b) _ _ e)
    (((S.old R).fits e).trans (S.fits R)) (((S.old R).order e).trans (S.order R))
  refine (S.old R).respond_weakened A (S.fits R) (S.order R)
    (fun e => (admitted e).1) (fun e => (admitted e).2) (S.oldSeeds seed) ?_ ?_ cap taylor
  · intro e e' i sign j
    simpa only [oldSeeds, castFlag_lift] using lifts e.castSucc e'.castSucc i sign j
  · intro e e' i
    exact castFlag_cutoffAgreement _ _ _ _ (cutoffs e.castSucc e'.castSucc i)

/-- Extend the actual selected source response on the operation's working
family, including the output's targets and all the ordered pair losses. -/
def ResponseExtension : Prop :=
  ∀ (R : PacketRequest m n k b) (ι : Type) (A : ControlledPacketTests F b (S.working R) ι),
    (∀ e, (A.weaken (S.member_fits R e) (S.member_order R e)).Covers
      ((S.datums e).plan (S.asks R e)).comparisons) →
    (∀ e, (S.datums e).familyRooms (S.asks R e) ι
      (A.weaken (S.member_fits R e) (S.member_order R e))) →
    ∀ seed : ∀ e i, PacketFlagEvaluation (Fin.snoc (α := fun _ => FrameAtom C) Y Z e).core (A.test i),
      (∀ e e' i sign j, (seed e i).lift sign j = (seed e' i).lift sign j) →
      SeedCutoffAgreement seed →
      FamilyCapControl A.test → Nonempty (OrdinaryTaylorControl A (S.working R).taylorOrder) →
      ∀ far, CommonFar (S.oldFamily A) far →
        JointResponse (S.oldFamily A) Y (S.sourceSeeds seed) far (source R) (datumGrowth D) →
        ∃ far', CommonFar A far' ∧ JointResponse A (Fin.snoc (α := fun _ => FrameAtom C) Y Z) seed far' R (datumGrowth S.datums)

theorem jointLaw (oldReceipts : ∀ e, DatumReceipts (D e))
    (outputReceipt : DatumReceipts S.output) (extend : S.ResponseExtension) :
    JointLaw C (Fin.snoc (α := fun _ => FrameAtom C) Y Z) := by
  refine ⟨S.datums, ?_, fun R => ?_⟩
  · intro e
    induction e using Fin.lastCases with
    | last => rw [datums, appendDatums_last]; exact castDatum_receipts _ _ outputReceipt
    | cast e => rw [datums, appendDatums_old]; exact castDatum_receipts _ _ (oldReceipts e)
  let Q := normalizeRequest R
  have requested : R.Refines Q := normalizeRequest_refines R
  have requests (e : Fin (t + 1)) : Q.Refines (S.asks Q e) := by
    induction e using Fin.lastCases with
    | last => rw [asks, Fin.snoc_last]; exact Q.refines_refl
    | cast e => rw [asks, Fin.snoc_castSucc]; exact (S.requested Q).trans ((S.old Q).asks e)
  have normal (e : Fin (t + 1)) : NormalRequest (S.asks Q e) := by
    induction e using Fin.lastCases with
    | last => rw [asks, Fin.snoc_last]; exact normalizeRequest_normal R
    | cast e => rw [asks, Fin.snoc_castSucc]; exact (S.old Q).normal e
  refine ⟨S.working Q, S.asks Q, S.member_fits Q, S.member_order Q,
    (normalizeRequest_pays R).trans (plannedRequest_pays (S.output.plan Q)),
    fun e => requested.trans (requests e), normal, ?_⟩
  intro ι A covers rooms seed lifts cutoffs cap taylor
  obtain ⟨far, hfar, joint⟩ := S.source_response A covers rooms seed lifts cutoffs cap taylor
  obtain ⟨far', common, response⟩ := extend Q ι A covers rooms seed lifts cutoffs cap taylor far hfar joint
  exact ⟨far', common, response.request_mono requested⟩

end AppendSchedule

#print axioms AppendSchedule.source_response
#print axioms AppendSchedule.jointLaw
#print axioms appendDatums_receipts

end Hilbert16.CleanRoom.JointGrowth

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Hilbert16.Blueprint

variable {Tag : Type} {m n k t : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Y : Fin t → FrameAtom C} {Z : FrameAtom C}
  {R : PacketRequest m n k b} {ι : Type}

/-- The append plan chooses both sides before a family. The output admission
pays the selected old admission, while datum requests fit the output reading. -/
structure PreparedAppendSchedule (D : DatumFamily Y) (Z : FrameAtom C)
    (source : PacketRequest m n k b → PacketRequest m n k b) where
  old : ∀ R, PreparedRequestSelection D (source R)
  output : PacketData Z.core
  requested : ∀ R : PacketRequest m n k b, R.Refines (source R)
  fits : ∀ R, (old R).working.Refines (output.plan R).working
  order : ∀ R, (old R).working.taylorOrder = (output.plan R).working.taylorOrder
  reserve : PacketRequest m n k b → ℝ
  reserve_nonnegative : ∀ R, 0 ≤ reserve R
  admits : ∀ R, (old R).admission.Refines
    (replyReferenceRequest (output.plan R).working (reserve R) (reserve_nonnegative R))

namespace PreparedAppendSchedule

variable {D : DatumFamily Y} {source : PacketRequest m n k b → PacketRequest m n k b}
  (S : PreparedAppendSchedule D Z source)

abbrev datums : DatumFamily (Fin.snoc (α := fun _ => FrameAtom C) Y Z) := appendDatums D S.output

abbrev asks (R : PacketRequest m n k b) : Fin (t + 1) → PacketRequest m n k b :=
  Fin.snoc (S.old R).requests R

abbrev working (R : PacketRequest m n k b) := (S.output.plan R).working

private theorem old_working (R : PacketRequest m n k b) (e : Fin t) :
    ((S.datums e.castSucc).plan (S.asks R e.castSucc)).working =
      ((D e).plan ((S.old R).requests e)).working := by
  rw [datums, asks, appendDatums_old, Fin.snoc_castSucc, castDatum_working]

private theorem last_working (R : PacketRequest m n k b) :
    ((S.datums (Fin.last t)).plan (S.asks R (Fin.last t))).working = S.working R := by
  rw [datums, asks, appendDatums_last, Fin.snoc_last, castDatum_working]

theorem member_fits (R : PacketRequest m n k b) (e : Fin (t + 1)) :
    ((S.datums e).plan (S.asks R e)).working.Refines (S.working R) := by
  induction e using Fin.lastCases with
  | last => rw [last_working]; exact PacketRequest.refines_refl _
  | cast e => rw [old_working]; exact ((S.old R).fits e).trans (S.fits R)

theorem member_order (R : PacketRequest m n k b) (e : Fin (t + 1)) :
    ((S.datums e).plan (S.asks R e)).working.taylorOrder = (S.working R).taylorOrder := by
  induction e using Fin.lastCases with
  | last => rw [last_working]
  | cast e => rw [old_working]; exact ((S.old R).order e).trans (S.order R)

abbrev oldFamily (A : ControlledPacketTests F b (S.working R) ι) :=
  A.weaken (S.fits R) (S.order R)

def oldSeeds {A : ControlledPacketTests F b (S.working R) ι}
    (seed : ∀ e i, PacketFlagEvaluation (Fin.snoc (α := fun _ => FrameAtom C) Y Z e).core (A.test i))
    (e : Fin t) (i : ι) : PacketFlagEvaluation (Y e).core (A.test i) :=
  castFlag (Fin.snoc_castSucc (α := fun _ => FrameAtom C) Z Y e) (seed e.castSucc i)

abbrev sourceSeeds {A : ControlledPacketTests F b (S.working R) ι}
    (seed : ∀ e i, PacketFlagEvaluation (Fin.snoc (α := fun _ => FrameAtom C) Y Z e).core (A.test i)) :=
  fun e i => weakenFlag (S.oldSeeds seed e i) (S.fits R)

abbrev admission (R : PacketRequest m n k b) :=
  replyReferenceRequest (S.working R) (S.reserve R) (S.reserve_nonnegative R)

abbrev reading (B : ControlledPacketTests F b (S.admission R) ι) :=
  B.weaken (refines_replyReference (S.working R) (S.reserve_nonnegative R)) rfl

/-- Read the old bounds at its literal cut, from the same family that pays
the enclosing operation's admission. -/
theorem source_response (B : ControlledPacketTests F b (S.admission R) ι)
    (angular : B.InAngularRooms) (carried : ∀ e, (S.datums e).carrier.Carries B) :
    let A := S.reading B
    ∀ (covers : ∀ e, (A.weaken (S.member_fits R e) (S.member_order R e)).Covers
      ((S.datums e).plan (S.asks R e)).comparisons)
    (rooms : ∀ e, (S.datums e).familyRooms (S.asks R e) ι
      (A.weaken (S.member_fits R e) (S.member_order R e)))
    (seed : ∀ e i, PacketFlagEvaluation (Fin.snoc (α := fun _ => FrameAtom C) Y Z e).core (A.test i))
    (lifts : ∀ e e' i sign j, (seed e i).lift sign j = (seed e' i).lift sign j)
    (cutoffs : SeedCutoffAgreement seed)
    (cap : FamilyCapControl A.test) (taylor : Nonempty (OrdinaryTaylorControl A (S.working R).taylorOrder)),
    ∃ far, CommonFar (S.oldFamily A) far ∧
      JointResponse (S.oldFamily A) Y (S.sourceSeeds seed) far (source R) (datumGrowth D) := by
  dsimp only
  intro covers rooms seed lifts cutoffs cap taylor
  let A := S.reading B
  have admission {K : FrameAtom C} (P : PacketData K.core) (r : PacketRequest m n k b)
      (e : Fin (t + 1)) (h : K = Fin.snoc (α := fun _ => FrameAtom C) Y Z e)
      (datum : S.datums e = castDatum h P) (request : S.asks R e = r)
      (fit : (P.plan r).working.Refines (S.working R))
      (order : (P.plan r).working.taylorOrder = (S.working R).taylorOrder) :
      (A.weaken fit order).Covers (P.plan r).comparisons ∧
        P.familyRooms r ι (A.weaken fit order) := by
    have H (Q : PacketData (Fin.snoc (α := fun _ => FrameAtom C) Y Z e).core) (r' : PacketRequest m n k b)
        (fit' : (Q.plan r').working.Refines (S.working R))
        (order' : (Q.plan r').working.taylorOrder = (S.working R).taylorOrder)
        (cov : (A.weaken fit' order').Covers (Q.plan r').comparisons)
        (room : Q.familyRooms r' ι (A.weaken fit' order'))
        (hQ : Q = castDatum h P) (hr : r' = r) :=
      by
        subst Q
        subst r'
        exact castDatum_admitted h P A fit' order' fit order cov room
    exact H _ _ _ _ (covers e) (rooms e) datum request
  have admitted (e : Fin t) := admission (D e) ((S.old R).requests e) e.castSucc
    (Fin.snoc_castSucc (α := fun _ => FrameAtom C) Z Y e).symm
    (appendDatums_old D S.output e) (Fin.snoc_castSucc (α := fun _ => PacketRequest m n k b) _ _ e)
    (((S.old R).fits e).trans (S.fits R)) (((S.old R).order e).trans (S.order R))
  obtain ⟨cov', room'⟩ := append_old_admissions D (S.old R).requests A (S.fits R) (S.order R)
    (S.old R).fits (S.old R).order (fun e => (admitted e).1) (fun e => (admitted e).2)
  have read_eq : B.weaken ((refines_replyReference (S.old R).working (S.old R).reserve_nonnegative).trans
      (S.admits R)) (S.order R) = S.oldFamily A :=
    (family_weaken_trans B (S.fits R) (refines_replyReference (S.working R) (S.reserve_nonnegative R))
      (S.order R) rfl).symm
  have carriedOld (e : Fin t) : (D e).carrier.Carries B := by
    have held := carried e.castSucc
    rw [datums, appendDatums_old] at held
    exact castDatum_carries _ _ held
  have response := (S.old R).respond_on_admission B (S.admits R) (S.order R) angular carriedOld
  dsimp only at response
  rw [read_eq] at response
  refine response cov' room' (S.sourceSeeds seed) ?_ ?_ ?_ (taylor.map (weakenTaylor (S.fits R) (S.order R)))
  · intro e e' i sign j
    change (S.oldSeeds seed e i).lift sign j = (S.oldSeeds seed e' i).lift sign j
    simpa only [oldSeeds, castFlag_lift] using lifts e.castSucc e'.castSucc i sign j
  · have oldCutoffs : SeedCutoffAgreement (S.oldSeeds seed) := by
      intro e e' i
      exact castFlag_cutoffAgreement _ _ _ _ (cutoffs e.castSucc e'.castSucc i)
    exact oldCutoffs.weaken (S.fits R) (S.order R)
  · exact cap.reindex id (fun _ => rfl)
      (fun i => sub_le_sub_left (S.fits R).2.2.2.2.2.2.2.2.2.2.1 (A.test i).workingAnchor)

/-- Append the output response and ordered pair losses on the literal
output reading, using the old source response from the same admission. -/
def ResponseExtension : Prop :=
  ∀ (R : PacketRequest m n k b) (ι : Type) (B : ControlledPacketTests F b (S.admission R) ι),
    let A := S.reading B
    (∀ e, (A.weaken (S.member_fits R e) (S.member_order R e)).Covers
      ((S.datums e).plan (S.asks R e)).comparisons) →
    (∀ e, (S.datums e).familyRooms (S.asks R e) ι
      (A.weaken (S.member_fits R e) (S.member_order R e))) →
    ∀ seed : ∀ e i, PacketFlagEvaluation (Fin.snoc (α := fun _ => FrameAtom C) Y Z e).core (A.test i),
      (∀ e e' i sign j, (seed e i).lift sign j = (seed e' i).lift sign j) →
      SeedCutoffAgreement seed →
      FamilyCapControl A.test → Nonempty (OrdinaryTaylorControl A (S.working R).taylorOrder) →
      ∀ far, CommonFar (S.oldFamily A) far →
        JointResponse (S.oldFamily A) Y (S.sourceSeeds seed) far (source R) (datumGrowth D) →
        ∃ far', CommonFar A far' ∧ JointResponse A (Fin.snoc (α := fun _ => FrameAtom C) Y Z) seed far' R (datumGrowth S.datums)

theorem jointLaw (oldReceipts : ∀ e, DatumReceipts (D e))
    (outputReceipt : DatumReceipts S.output) (extend : S.ResponseExtension) :
    PreparedJointLaw C (Fin.snoc (α := fun _ => FrameAtom C) Y Z) := by
  refine ⟨S.datums, ?_, fun R => ?_⟩
  · intro e
    induction e using Fin.lastCases with
    | last => rw [datums, appendDatums_last]; exact castDatum_receipts _ _ outputReceipt
    | cast e => rw [datums, appendDatums_old]; exact castDatum_receipts _ _ (oldReceipts e)
  let Q := normalizeRequest R
  have requested : R.Refines Q := normalizeRequest_refines R
  have requests (e : Fin (t + 1)) : Q.Refines (S.asks Q e) := by
    induction e using Fin.lastCases with
    | last => rw [asks, Fin.snoc_last]; exact Q.refines_refl
    | cast e => rw [asks, Fin.snoc_castSucc]; exact (S.requested Q).trans ((S.old Q).asks e)
  have normal (e : Fin (t + 1)) : NormalRequest (S.asks Q e) := by
    induction e using Fin.lastCases with
    | last => rw [asks, Fin.snoc_last]; exact normalizeRequest_normal R
    | cast e => rw [asks, Fin.snoc_castSucc]; exact (S.old Q).normal e
  refine ⟨S.working Q, S.asks Q, S.reserve Q, S.reserve_nonnegative Q, S.member_fits Q, S.member_order Q,
    (normalizeRequest_pays R).trans (plannedRequest_pays (S.output.plan Q)),
    fun e => requested.trans (requests e), normal, ?_⟩
  dsimp only
  intro ι B angular carried covers rooms seed lifts cutoffs cap taylor
  obtain ⟨far, hfar, joint⟩ := S.source_response B angular carried covers rooms seed lifts cutoffs cap taylor
  obtain ⟨far', common, response⟩ := extend Q ι B covers rooms seed lifts cutoffs cap taylor far hfar joint
  exact ⟨far', common, response.request_mono requested⟩


end PreparedAppendSchedule

#print axioms PreparedAppendSchedule.source_response
#print axioms PreparedAppendSchedule.jointLaw

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
