import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularOwnAnswerReceipt
import Hilbert16.CleanRoom.Calculus.FiniteListCopies
import Hilbert16.CleanRoom.Calculus.FormationPreparedJoint
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.PreparedNegativePrefixValues
import Hilbert16.CleanRoom.Calculus.PreparedSelectedList
import Hilbert16.CleanRoom.Calculus.ScheduledFixedWindowWords
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.WeightedCurves.SweptListAnswers
import Hilbert16.RequestRooms.AngularRooms
/-! # A selected scalar plan as a listed datum -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.Route Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {order : ℕ} {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}

set_option maxHeartbeats 3200000 in
/-- A member of an unreserved list keeps its growth and its actual
working room on the singleton projection. The common answers here are
the ones selected by the scalar plan before any further reboxing.
Source: `03-separation.tex:91–112,142–147`;
`04-calculus.tex:42–77,223–241,505–537,662–673`. -/
theorem FiniteListLaw.listedOnFirstAnswers (law : FiniteListLaw V near order Y)
    (answers : ListAnswers V Y G) (shapes : ∀ i R Q, R.SameGrowthShape Q → G i R = G i Q)
    (short : answers.ShortWindows) (e : Fin v) (D : PacketData (Y e).core)
    (level : D.coherenceOrder = order) (growth : D.uniform_forward_anchors.growthBound = G e)
    (pays : ∀ R, PaysFiniteRequest R (D.plan R).working)
    (chosen : ∀ R, ∃ a : answers.Answer, answers.On a univ ∧
      ∀ i, (answers.working a).member i = (D.plan R).working) :
    PreparedListedDatumOn V D := by
  let index : Fin 1 → Fin v := fun _ => e
  let single := answers.comap index
  have windows : single.ShortWindows := by
    refine ⟨short.fits, short.orders, ?_⟩
    intro a u part on ι A angular carried seed lifts δ positive
    have original : answers.On a (range (index ∘ part)) := by
      rw [range_comp]
      exact on
    exact short.reply a (index ∘ part) original ι A angular carried seed lifts δ positive
  let S := LaterWordsDraft.ListAnswers.withPreparedReply (fun _ _ => True) single
  have swept : S.ShortWindows :=
    LaterWordsDraft.ListAnswers.ShortWindows.withPreparedReply (LaterWords := fun _ _ => True) windows
  have finite := law.comap index
  have prepared : LaterWordsDraft.PreparedFiniteListLaw (fun _ _ => True) V (fun _ => near) order
      (fun i => Y (index i)) :=
    ⟨PreparedRoomServices.of_fixed finite.service, finite.background_marks, finite.marks, finite.reads,
      finite.coherent, ⟨_, fun _ => shapes e, S, swept⟩, finite.inside, finite.zero_pruned⟩
  refine ⟨1, fun _ => Y e, 0, fun _ => near, order, prepared, rfl, level, fun _ => G e, S,
    fun _ => D, swept, HEq.rfl, fun _ => shapes e, fun _ => growth, fun R => ?_⟩
  obtain ⟨a, on, same⟩ := chosen R
  let W := (D.plan R).working
  have unchanged (Q : PacketRequest m n k b) : Q = Q.withRoom Q.ordinary := by cases Q; rfl
  exact ⟨⟨a, W, W.ordinary, answers.on_subset _ _ _ (subset_univ _) on, fun _ => same e,
    subset_rfl, subset_rfl, pays R, fun _ => unchanged W⟩⟩

#print axioms FiniteListLaw.listedOnFirstAnswers

end Hilbert16.CleanRoom.JointGrowth
