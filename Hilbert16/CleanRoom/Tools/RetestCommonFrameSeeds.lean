import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailDataTransport
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
/-! # Common actual flag determinations for a finite packet frame -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth
open Set Hilbert16.Blueprint
open private castLiftedEvaluation_lift castLiftedEvaluation_jet
  from Hilbert16.Blueprint.FlagCalculus.TailDataTransport

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b} {ι : Type}

/-- The common flag charts have literally the same first owning band. -/
theorem FrameAtom.firstBand_eq (Q : FrameAtom C) : Q.core.firstBand = C.firstBand := by
  apply Fin.ext
  rw [Q.core.firstBand_zero,C.firstBand_zero]

/-- Transport the background and logarithm evaluations using their exact
frame identities. The cutoff seed may start on the empty domain and all
its lifts can be chosen to agree; the response supplies its actual uses
on the controlled family. -/
def FrameAtom.commonFlagSeed (Q : FrameAtom C) {T : PacketTest F n b W}
    (E : PacketFlagEvaluation C T) : PacketFlagEvaluation Q.core T where
  lift := E.lift
  root_lifts := by rw [FrameAtom.firstBand_eq Q]; exact E.root_lifts
  background := fun sign j l =>
    (congrFun (congrFun (congrFun Q.background_frame sign) j) l).symm ▸ E.background sign j l
  logarithm := fun sign j l =>
    (congrFun (congrFun (congrFun Q.logarithm_frame sign) j) l).symm ▸ E.logarithm sign j l
  background_lift := by
    intro sign j l
    rw [castLiftedEvaluation_lift]
    exact E.background_lift sign j l
  logarithm_lift := by
    intro sign j l
    rw [castLiftedEvaluation_lift]
    exact E.logarithm_lift sign j l
  background_identity := by
    intro sign j l z hz
    rw [castLiftedEvaluation_jet]
    exact E.background_identity sign j l z hz
  logarithm_identity := by
    intro sign j l z hz
    rw [castLiftedEvaluation_jet]
    exact E.logarithm_identity sign j l z hz
  cutoffDomain := fun _ => ∅
  cutoff := fun _ => ⟨E.lift true C.firstBand,fun _ _ => 0,fun _ hz => (notMem_empty _ hz).elim⟩

variable {Y : Fin s → FrameAtom C} {A : ControlledPacketTests F b W ι}

/-- Every context seed gives common flag seeds of all selected members.
The band decisions and every equal cutoff lift agree on the very same
independent path. -/
theorem commonFrameSeeds (E : ∀ i, PacketFlagEvaluation C (A.test i)) :
    ∃ seed : ∀ e i, PacketFlagEvaluation (Y e).core (A.test i),
      (∀ e i sign j, (seed e i).lift sign j = (E i).lift sign j) ∧ SeedCutoffAgreement seed := by
  refine ⟨fun e i => FrameAtom.commonFlagSeed (Y e) (E i),fun _ _ _ _ => rfl,?_⟩
  intro e e' i c c' h
  rfl

/-- The selected common packet datum responds to a single actual context
flag seed on every admitted controlled family, with identical retained
band lifts and cutoff seed determinations for the entire frame. -/
theorem JointLaw.commonFlagResponse (law : JointLaw C Y) (R : PacketRequest m n k b) :
    ∃ (D : ∀ e, PacketData (Y e).core), (∀ e, DatumReceipts (D e)) ∧
      ∃ (W : PacketRequest m n k b) (Q : Fin s → PacketRequest m n k b)
        (fits : ∀ e, ((D e).plan (Q e)).working.Refines W)
        (taylor : ∀ e, ((D e).plan (Q e)).working.taylorOrder = W.taylorOrder),
        PaysFiniteRequest R W ∧ (∀ e, R.Refines (Q e)) ∧ (∀ e, NormalRequest (Q e)) ∧
        ∀ (ι : Type) (A : ControlledPacketTests F b W ι),
          (∀ e, (A.weaken (fits e) (taylor e)).Covers ((D e).plan (Q e)).comparisons) →
          (∀ e, (D e).familyRooms (Q e) ι (A.weaken (fits e) (taylor e))) →
          ∀ E : ∀ i, PacketFlagEvaluation C (A.test i),
            Blueprint.FamilyCapControl A.test → Nonempty (OrdinaryTaylorControl A W.taylorOrder) →
            ∃ far : RateThreshold m, CommonFar A far ∧
              JointResponse A Y (fun e i => FrameAtom.commonFlagSeed (Y e) (E i)) far R
                (fun e => (D e).uniform_forward_anchors.growthBound) := by
  obtain ⟨D,laws,requests⟩ := law
  obtain ⟨W,Q,fits,taylor,pays,refines,normal,respond⟩ := requests R
  refine ⟨D,laws,W,Q,fits,taylor,pays,refines,normal,?_⟩
  intro ι A covers rooms E cap ordinary
  exact respond ι A covers rooms (fun e i => FrameAtom.commonFlagSeed (Y e) (E i))
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) cap ordinary

#print axioms JointLaw.commonFlagResponse

#print axioms commonFrameSeeds

end Hilbert16.CleanRoom.JointGrowth
