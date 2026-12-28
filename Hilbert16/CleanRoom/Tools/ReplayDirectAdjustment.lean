import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestCorrectionLift
import Hilbert16.CleanRoom.Calculus.RetestFiniteCorrection
import Hilbert16.CleanRoom.Calculus.RetestFreeCorrectionCase
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.EmbeddedFreeSteps
import Hilbert16.CleanRoom.Tools.ReplayNamedAdjustment
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetestBackgroundSeries
import Hilbert16.CleanRoom.Tools.RetestCorrectionBox
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RoomHistory
/-! # Replaying a correction in one step

When the corrected points of the current anchors already form a regime,
the correction is replayed by one adjustment, without a further
selection. The preceding selection of the replay can be chosen so that
this holds; the old selection and correction are then replayed one for
one.
Source: `05-elimination.tex:41–48,138–155,383–401,943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D J : Endpoint source} {p : Retention E D} {sub track : ℕ → ℕ}

set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Correcting the retained inputs at anchors whose corrected points
form a regime is one adjustment; it leaves every added reference
unchanged, and the two adjustments have commuting input maps. -/
theorem replay_direct_adjustment
    (offset : ℕ → Space (E.n+E.k)) (small : Tendsto offset atTop (𝓝 0))
    (fixed : ∀ a i, offset a (Fin.natAdd E.n (E.oldFree i)) = 0)
    (old : RegimeAt (E.slots 0).core (fun a => E.anchors.point a + offset a))
    (regime : RegimeAt D.field.core (fun a =>
      D.anchors.point a + p.liftCorrection (offset (sub a))))
    (same : p.SameStage sub) (passive : p.Passive) (embedded : p.EmbeddedFreeSteps sub)
    (before : p.MatchesAlongFree) (bg : p.BackgroundSeries)
    (hit : ∀ a, p.project (D.anchors.point a) = E.anchors.point (sub a))
    (keep : p.KeepsAddedAt J track)
    (cuts : D.history.chain.cutsAdmit (fun x : Space D.k => x ∘ p.free ∈ E.field.core.freeDomain)) :
    let E' := E.adjustCoordinates offset small fixed old
    Reached source fun V => V.first = D.first ∧
      ∃ out : Retention E' V,
        out.sameInsertion p ∧ (∀ x, (out.slot x).val = (p.slot x).val) ∧
        ActualStep D V .adjust ∧ p.AdjacentMaps out ∧
        out.Passive ∧ out.SameStage sub ∧ out.MatchesAlongFree ∧
        out.BackgroundSeries ∧ out.EmbeddedFreeSteps sub ∧
        (∀ a, out.project (V.anchors.point a) = E'.anchors.point (sub a)) ∧
        out.KeepsAddedAt J track ∧ V.history.chain.cutsAdmit
          (fun x : Space V.k => x ∘ out.free ∈ E'.field.core.freeDomain) ∧
        ∃ g : D.Earlier V, D.indexAt V g = id := by
  intro E'
  let shift (a : ℕ) : Space (D.n+D.k) := p.liftCorrection (offset (sub a))
  have shiftSmall : Tendsto shift atTop (𝓝 0) :=
    p.liftCorrection_tendsto (small.comp same.1.tendsto_atTop)
  have shiftFixed : ∀ a i, shift a (Fin.natAdd D.n (D.oldFree i)) = 0 :=
    fun a i => p.liftCorrection_fixedOriginal _ (fixed _) i
  let reg : RegimeAt (D.slots 0).core (fun a => D.anchors.point a + shift a) := regime
  let V := D.adjustCoordinates shift shiftSmall shiftFixed reg
  let out := p.adjustCoordinates small shiftSmall fixed shiftFixed old reg
  have hits (a : ℕ) : out.project (V.anchors.point a) = E'.anchors.point (sub a) := by
    change p.project (reg.choose.point a) = old.choose.point (sub a)
    rw [reg.choose_spec,old.choose_spec,p.project_add]
    change p.project (D.anchors.point a) + p.project (shift a) = _
    rw [hit a]
    exact congrArg (E.anchors.point (sub a) + ·) (p.project_liftCorrection _)
  have admit : ∀ᶠ a in atTop, p.FreeAdmitted (reg.choose.point a) := Eventually.of_forall fun a => by
    have project := hits a
    change p.project (reg.choose.point a) = old.choose.point (sub a) at project
    unfold FreeAdmitted
    rw [project]
    exact ((E.field.core.real_domain_product _).mp (old.choose.admissible _)).2
  have box := before.boxAt reg.choose admit
  have stage : out.SameStage sub :=
    ⟨same.1,Eventually.of_forall hits,same.2.2.1,box,same.2.2.2.2⟩
  have oldPath : E'.path = Position.append E E.path .adjust id id := by cases E; rfl
  have newPath : V.path = Position.append D D.path .adjust id id := by cases D; rfl
  obtain ⟨a,aMap,aTime⟩ := Endpoint.at_last_step oldPath
  obtain ⟨b,bMap,bTime⟩ := Endpoint.at_last_step newPath
  have left : E'.path = Position.append E E.path .adjust (E.inputAt E' a) (E.indexAt E' a) := by
    rw [aMap,aTime]
    exact oldPath
  have right : V.path = Position.append D D.path .adjust (D.inputAt V b) (D.indexAt V b) := by
    rw [bMap,bTime]
    exact newPath
  have tape : out.EmbeddedFreeSteps sub := by
    refine embedded.append_nonstore same (out := out)
      ⟨HEq.rfl,HEq.rfl,passive,rfl⟩ rfl (fun _ => rfl) a b left right ?_ rfl ?_ ?_
    · simp [Retention.step]
    · rw [aTime,bTime]
      exact fun _ => rfl
    · intro a' b'
      have mapE : E.inputAt E' a' = id := aMap
      have mapD : D.inputAt V b' = id := bMap
      rw [mapE,mapD]
      exact fun _ => Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => rfl
  have maps : p.AdjacentMaps out := by
    intro o n
    have mapE : E.inputAt E' o = id := aMap
    have mapD : D.inputAt V n = id := bMap
    rw [mapE,mapD]
    exact fun _ => Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => rfl
  refine V.reached _ ⟨D.first_adjustCoordinates shift shiftSmall shiftFixed reg,out,
    ⟨HEq.rfl,HEq.rfl,passive,rfl⟩,fun _ => rfl,
    ActualStep.adjust D shift shiftSmall shiftFixed reg,maps,
    passive,stage,before,bg,tape,hits,?_,cuts,⟨b,bTime⟩⟩
  intro a
  refine ⟨(keep a).1,?_,?_⟩
  · intro i j eq fresh
    change reg.choose.point a (Fin.castAdd D.k i) = _
    rw [reg.choose_spec]
    change D.anchors.point a (Fin.castAdd D.k i) + shift a (Fin.castAdd D.k i) = _
    rw [show shift a (Fin.castAdd D.k i) = 0 from p.liftCorrection_addedOrdinary _ fresh,add_zero]
    exact (keep a).2.1 i j eq fresh
  · intro i j eq fresh
    change reg.choose.point a (Fin.natAdd D.n i) = _
    rw [reg.choose_spec]
    change D.anchors.point a (Fin.natAdd D.n i) + shift a (Fin.natAdd D.n i) = _
    rw [show shift a (Fin.natAdd D.n i) = 0 from p.liftCorrection_addedFree _ fresh,add_zero]
    exact (keep a).2.2 i j eq fresh

#print axioms replay_direct_adjustment

end Hilbert16.CleanRoom.Retention
