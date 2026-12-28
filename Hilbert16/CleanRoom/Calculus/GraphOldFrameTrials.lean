import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.GraphListOld
import Hilbert16.CleanRoom.Calculus.GraphSeedOldEquationRead
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.Tools.JointLawGrowthReaders
import Hilbert16.CleanRoom.Tools.JointLawOperationPlans
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Old equations served by one retained packet list -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k q s : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u}
  {C : PacketCore Tag F (n + q) (Fin.append b u)} {X : Fin s → FrameAtom C}
  {D : DatumFamily X} {R : PacketRequest m (n + q) k (Fin.append b u)} {ι : Type}

/-- Use the selected old equation packets on their common recut as the trial problem.
The ordered trees are those of the original equations, while the datums come from
one retained list. Source: `04-calculus.tex:210–241,663–694,839–869,1068–1087`. -/
def problemOnOldFrame (P : OrdinaryImplicitProblem Tag F n q b u)
    (D : DatumFamily X) (index : Fin q → Fin s)
    (tree : ∀ i, (X (index i)).core.tree = (P.equation i).tree) :
    OrdinaryImplicitProblem Tag F n q b u where
  equation i := (X (index i)).core
  data i := D (index i)
  positive i := (tree i).symm ▸ P.positive i
  zero_coefficient := by
    intro i sign
    rw [tree i]
    exact P.zero_coefficient i sign
  __ := P

private theorem oldGermOfAtlasEq {p : ℕ} {g h : LiftedFunction Tag p} (same : g = h)
    {t s : Tag} {x : ComplexSpace p}
    (read : ∀ (r : RepresentativeAt g t x) (r' : RepresentativeAt g s x),
      g.value r.representative =ᶠ[𝓝 x] g.value r'.representative) :
    ∀ (r : RepresentativeAt h t x) (r' : RepresentativeAt h s x),
      h.value r.representative =ᶠ[𝓝 x] h.value r'.representative := by
  subst h
  exact read

/-- An old-frame trial compares the original equations whenever its members have the
exact original raw functions, as in a recut. Source: `04-calculus.tex:95–109,
223–241,839–869`. -/
theorem oldEquationsAgreeAt_of_oldFrame {index : Fin q → Fin s}
    {tree : ∀ i, (X (index i)).core.tree = (P.equation i).tree}
    (raw : ∀ i, (X (index i)).core.raw = (P.equation i).raw)
    {sign : Bool} {band : Fin m} {tube seed : Tag} {x : ComplexSpace ((n + q) + k)}
    (onFrame : OldEquationsAgreeAt (problemOnOldFrame P D index tree) sign band tube seed x) :
    OldEquationsAgreeAt P sign band tube seed x := by
  intro i
  exact oldGermOfAtlasEq (congrFun (congrFun (raw i) sign) ⟨band.castSucc, 0⟩) (onFrame i)

/-- The old joint response serves every selected equation on a single actual trial family.
Weakening to each datum's own selected request retains its input, raw domains, lifts and
independent jets. Source: `04-calculus.tex:46–77,223–241,839–869`. -/
theorem oldEquationTrialReads_of_joint_response (Q : RequestSelection D R)
    {A : ControlledPacketTests F (Fin.append b u) Q.working ι}
    (covers : ∀ e, (A.weaken (Q.fits e) (Q.order e)).Covers ((D e).plan (Q.requests e)).comparisons)
    {seed : ∀ e i, PacketFlagEvaluation (X e).core (A.test i)} {far : RateThreshold m}
    (response : JointResponse A X seed far R (datumGrowth D))
    (index : Fin q → Fin s) (tree : ∀ i, (X (index i)).core.tree = (P.equation i).tree) :
    ∃ (T : ControlledPacketTests F (Fin.append b u) Q.working ι)
      (trials : PreparedEquationTrials (P := problemOnOldFrame P D index tree)
        (fun i => D (index i)) T),
      (∀ e i, (A.test i).SameInputs ((T.weaken (trials.fits e) (trials.order e)).test i)) ∧
      (∀ e i sign j, (trials.evaluation e i).lift sign j = (seed (index e) i).lift sign j) ∧
      ∀ e i sign label z, ForwardTarget A far i z →
        (T.test i).MainDemandAt Q.working sign label z → z ∈ (trials.evaluation e i).domain sign label := by
  obtain ⟨T, _, J, answers, exactResponses, ready, _, _⟩ := response
  have workCovers (e : Fin s) :
      (T.weaken (Q.fits e) (Q.order e)).Covers ((D e).plan (Q.requests e)).comparisons := by
    intro v hv
    obtain ⟨c, hc, same⟩ := covers e v hv
    have hcA : c ∈ A.threshold.comparisons := hc
    obtain ⟨c', hc', equal⟩ := (answers e).retained_threshold_expressions c hcA
    rw [(exactResponses e).1] at hc'
    exact ⟨c', hc', same.trans equal⟩
  let trials : PreparedEquationTrials (P := problemOnOldFrame P D index tree) (fun i => D (index i)) T :=
    { request := fun i => Q.requests (index i)
      fits := fun i => Q.fits (index i)
      order := fun i => Q.order (index i)
      evaluation := fun e i => (J.evaluation (index e) i).weaken (Q.fits (index e))
      covers := fun i => workCovers (index i) }
  refine ⟨T, trials, ?_, ?_, ?_⟩
  · intro e i
    change (A.test i).SameInputs (T.test i)
    rw [← (exactResponses (index e)).1]
    exact (answers (index e)).same_inputs i
  · intro e i sign j
    change (J.evaluation (index e) i).lift sign j = (seed (index e) i).lift sign j
    have held (f : Fin s) (O : FlagPacketResponse A (seed f))
        (family : O.family = T) (E : HEq O.evaluation (J.evaluation f)) :
        (J.evaluation f i).lift sign j = (seed f i).lift sign j := by
      cases family
      exact (congrArg (fun V => (V i).lift sign j) (eq_of_heq E)).symm.trans (O.lifts i sign j)
    exact held (index e) (answers (index e)) (exactResponses (index e)).1 (exactResponses (index e)).2.1
  · intro e i sign label z target use
    have past : (T.test i).workingAnchor - Q.working.backstep ≤ z.re := by
      rcases use with ⟨j, α, _, _, band⟩ | ⟨v, _, _, _, _, _, region⟩
      · exact (T.test i).cut_le_re_of_mem_room ((T.test i).ownerRegion_subset_domain sign j .band band)
      · exact (T.test i).cut_le_re_of_mem_room
          ((T.test i).ownerRegion_subset_domain v.sign v.owner v.region region)
    have window := J.bounds_ready (index e) i z.re (ready i z.re target.1 target.2.1 target.2.2)
    exact ((J.bounds (index e)).coverage i z ⟨past, window⟩).1 sign label use

/-- Read the old equation marks from the common retained response.
Source: 04-calculus.tex:95–109,223–241,839–869. -/
theorem oldEquationTrials_of_joint_response (Q : RequestSelection D R)
    {A : ControlledPacketTests F (Fin.append b u) Q.working ι}
    (covers : ∀ e, (A.weaken (Q.fits e) (Q.order e)).Covers ((D e).plan (Q.requests e)).comparisons)
    {seed : ∀ e i, PacketFlagEvaluation (X e).core (A.test i)} {far : RateThreshold m}
    (response : JointResponse A X seed far R (datumGrowth D))
    (index : Fin q → Fin s) (tree : ∀ i, (X (index i)).core.tree = (P.equation i).tree) :
    ∃ (T : ControlledPacketTests F (Fin.append b u) Q.working ι)
      (trials : PreparedEquationTrials (P := problemOnOldFrame P D index tree)
        (fun i => D (index i)) T),
      ∀ e i sign j, (trials.evaluation e i).lift sign j = (seed (index e) i).lift sign j := by
  obtain ⟨T, trials, _, marks, _⟩ := oldEquationTrialReads_of_joint_response Q covers response index tree
  exact ⟨T, trials, marks⟩

/-- Each member datum admits the trial's restriction to its working
request. The joint response serves all equations on one family at the
given lifts. Source: `04-calculus.tex:46–77,223–241,839–869`. -/
theorem oldEquationTrials_of_angular_family (Q : RequestSelection D R)
    (receipts : ∀ e, DatumReceipts (D e))
    {A : ControlledPacketTests F (Fin.append b u) Q.working ι}
    (admission : ∀ e, (D e).Admits (Q.requests e) (A.weaken (Q.fits e) (Q.order e)))
    (seed : ∀ e i, PacketFlagEvaluation (X e).core (A.test i))
    (marks : ∀ e e' i sign j, (seed e i).lift sign j = (seed e' i).lift sign j)
    (cutoffs : SeedCutoffAgreement seed)
    (taylor : Nonempty (OrdinaryTaylorControl A Q.working.taylorOrder))
    (index : Fin q → Fin s) (tree : ∀ i, (X (index i)).core.tree = (P.equation i).tree) :
    ∃ (T : ControlledPacketTests F (Fin.append b u) Q.working ι)
      (trials : PreparedEquationTrials (P := problemOnOldFrame P D index tree) (fun i => D (index i)) T),
      ∀ e i sign j, (trials.evaluation e i).lift sign j = (seed (index e) i).lift sign j := by
  have covers (e : Fin s) : (A.weaken (Q.fits e) (Q.order e)).Covers
      ((D e).plan (Q.requests e)).comparisons :=
    (receipts e).2.2.2.2.covers (Q.requests e) _
  have rooms (e : Fin s) : (D e).familyRooms (Q.requests e) ι (A.weaken (Q.fits e) (Q.order e)) :=
    admitted D Q.fits Q.order A seed e (admission e)
  obtain ⟨_, _, response⟩ := Q.respond ι A covers rooms seed marks cutoffs A.cap_control taylor
  exact oldEquationTrials_of_joint_response Q covers response index tree

#print axioms problemOnOldFrame
#print axioms oldEquationsAgreeAt_of_oldFrame
#print axioms oldEquationTrialReads_of_joint_response
#print axioms oldEquationTrials_of_joint_response
#print axioms oldEquationTrials_of_angular_family

end Hilbert16.CleanRoom.JointGrowth
