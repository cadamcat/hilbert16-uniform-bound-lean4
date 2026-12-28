import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CarriedOnInputs
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PreparedFreeClockOrder
import Hilbert16.CleanRoom.Tools.JointLawAnalyticNativeHistories
import Hilbert16.CleanRoom.Tools.JointLawAnsweredHistories
import Hilbert16.CleanRoom.Tools.JointLawCarriedReplies
import Hilbert16.CleanRoom.Tools.JointLawCarriedStates
import Hilbert16.CleanRoom.Tools.JointLawCofinalTransportCertificate
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPolynomialCertifiedStart
import Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.PreparedMemberDatum
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OneRateLayers.PathSupply.Continuation
/-! # Carriage of prepared native histories -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ} {Ctx : PacketData C}
  {P : PreparedScalarAnswers Ctx.carrier Out growth} {V : PacketPathSupply C Ctx}

/-- An answered native history stays within the native side-power bound and the context's ordinary domain. -/
def PreparedAnsweredHistory.NativeBounds (h : PreparedAnsweredHistory V P) : Prop :=
  (h.state.family.test ()).geometry.sidePower ≤ ((V.state h.native).family.test ()).geometry.sidePower ∧
  ∀ t : Space n, (fun j => (t j : ℂ)) ∈ h.state.request.ordinary.larger → t ∈ C.ordinaryDomain

/-- A later answer keeps the ordinary room inside the previous one and pays its side power from the next native state.
Source: `03-separation.tex:91–112,142–172,1211–1287`; `04-calculus.tex:34–77,223–241`. -/
theorem PreparedAnsweredHistory.continues_with_nativeBounds
    (same : SameFrame C Out) (carried : CarriedHistories Ctx V)
    (h : PreparedAnsweredHistory V P) (inside : h.NativeBounds)
    (R : PacketRequest m n k b) (later : LaterRequestExtension h.state.request R) :
    ∃ reached : PreparedAnsweredHistory V P, PathContinuationBase h.state R reached.state ∧
      (∀ sign j, j ∈ h.state.request.retainedJoins → j.val + 1 < m →
        ((reached.state.family.test ()).geometry.room sign j).collar ⊆
          ((h.state.family.test ()).geometry.room sign j).collar) ∧
      R.collarWindowConstant ≤ reached.state.request.collarWindowConstant ∧ reached.NativeBounds := by
  obtain ⟨reached, base, collars, window, power⟩ := h.continues_with_sidePower same carried R later
  have fit : h.state.request.Refines reached.state.request := base.2.1.1
  refine ⟨reached, base, collars, window, power, fun t here => ?_⟩
  exact inside.2 t (fit.2.2.2.2.2.2.2.2.2.2.2.2.1 here)

/-- Moving an answered history's start retains its request, native history, and side power.
Source: `03-separation.tex:91–112,142–147`; `04-calculus.tex:34–77`. -/
theorem PreparedAnsweredHistory.onStartRestriction_with_nativeBounds
    (h : PreparedAnsweredHistory Ctx.availability P) (inside : h.NativeBounds) {start anchor : ℝ}
    (Q : PacketFamilyStartRestriction h.state.family h.state.evaluation h.state.bounds (fun _ => start) (fun _ => anchor))
    (laterStart : (h.state.family.test ()).geometry.commonStart ≤ start)
    (laterAnchor : (h.state.family.test ()).workingAnchor ≤ anchor) :
    ∃ h' : PreparedAnsweredHistory Ctx.availability P,
      h'.state = ⟨h.state.request, Q.controlled.family, Q.evaluation, Q.differentiated.bounds⟩ ∧
        h'.native = h.native ∧ h'.NativeBounds := by
  obtain ⟨h', state, native⟩ := h.onStartRestriction Q laterStart laterAnchor
  refine ⟨h', state, native, ?_⟩
  unfold PreparedAnsweredHistory.NativeBounds
  rw [state, native]
  exact ⟨(Q.controlled.tests ()).sidePower.trans_le inside.1, inside.2⟩

/-- A supply of bounded answered histories lies in the context chart restricted to the scalar.
Source: `02-flags.tex:305–336,659–697`; `03-separation.tex:78–112`; `04-calculus.tex:46–77,663–694`. -/
theorem carriedHistories_of_answeredNativeBounds
    {data : PacketData Out} (same : SameFrame C Out) (chart : data.carrier = Ctx.carrier.onFrame same)
    (supply : PacketPathSupply Out data)
    (stored : ∀ i, ∃ (source : PacketPathSupply C Ctx) (_ : CarriedHistories Ctx source)
      (h : PreparedAnsweredHistory source P), h.state = supply.state i ∧ h.NativeBounds) :
    CarriedHistories data supply := by
  intro i
  obtain ⟨source, carried, h, state, inside⟩ := stored i
  rw [← state, chart]
  let T := (source.state h.native).family.test ()
  let U := h.state.family.test ()
  have later : T.workingAnchor - (source.state h.native).request.backstep ≤ U.workingAnchor - h.state.request.backstep := by
    rw [← T.geometry_backstep, ← U.geometry_backstep]
    exact h.origin.start
  obtain ⟨tuned, power, references⟩ := carried h.native
  have path : SamePacketPath ((source.state h.native).family.test ()) (h.state.family.test ()) := h.origin.path
  have rules := (tuned.mono later).of_sameRaised path.1.symm path.2.2.2.2.1.symm
    path.2.2.2.1.symm path.2.1.symm
    (fun l => Hilbert16.CleanRoom.FreePath.monotoneOn_freeReferenceLog _ tuned.tuned.follows l)
    (T.path_backstep.trans later)
  refine ⟨rules, inside.1.trans power, fun t past => ?_⟩
  have before := later.trans_lt past
  have old := references t before
  have real : (h.state.family.test ()).ordinary.real_reference t = T.ordinary.real_reference t :=
    path.reference_eq before past
  have range := (U.room_ordinary_range (U.root_ray_of_cut_lt Out.firstBand Out.firstBand_zero true past)).2
  rw [h.state.family.reference_eq_value () past] at range
  have ordinary := inside.2 _ range
  rw [real] at ordinary
  rw [real, ← path.1, ← path.2.2.1]
  exact ⟨⟨old.1, by simpa only [Set.mem_ofPred_eq, Fin.append_left] using ordinary⟩, old.2⟩

namespace PreparedAnsweredSetup

variable (S : PreparedAnsweredSetup Ctx P)

/-- Store the selected bounded anchors and continue within the same class of native histories. -/
def nativeBoundedStates : PolynomialHistoryStates S.plan growth where
  History := {h : PreparedAnsweredHistory Ctx.availability P // h.NativeBounds}
  state h := h.1.state
  planned_joins := S.plan_joins
  next h R later _ := by
    obtain ⟨next, base, collars, window, inside⟩ := h.1.continues_with_nativeBounds S.same S.carried h.2 R later
    exact ⟨⟨next, inside⟩, base, fun sign j held adjacent z present _ => collars sign j held adjacent present, window⟩
  through R T := by
    obtain ⟨I, history, states, native⟩ := S.anchors_with_nativeBounds R T 0 Fin.elim0 fun _ j => Fin.elim0 j
    exact ⟨I.anchors, I.bounds, fun q => ⟨history q, (native q).2⟩, states⟩
  state_growth h := h.1.measured

/-- The native history under a bounded answered state. -/
def nativeBoundedBase (h : S.nativeBoundedStates.availability.History) : Ctx.availability.History :=
  h.1.native

/-- Cofinal certificates and the native bounds survive a later common start. -/
theorem nativeBoundedStartRestrictions
    (U : UniformForwardAnchorProduction Out S.plan S.nativeBoundedStates.availability)
    (certificates : ∀ R A, U.certified R A ↔
      Ctx.uniform_forward_anchors.CofinalTransportCertificate S.nativeBoundedBase A U.growthBound) :
    CertifiedFamilyStartRestrictions U := by
  apply certifiedStartRestrictions_of_cofinalTransport Ctx.uniform_forward_anchors U S.nativeBoundedBase certificates
  intro h start anchor Q laterStart laterAnchor
  obtain ⟨reached, state, native, bounds⟩ := h.1.onStartRestriction_with_nativeBounds h.2 Q laterStart laterAnchor
  exact ⟨⟨reached, bounds⟩, state, native⟩

/-- The selected native anchors and their successors are all carried by the answer's chart. -/
theorem nativeBoundedStates_carried
    (regime : PacketRegimeWitness Out) (prepare : S.PreparedRebases) (order : ℕ)
    (coherence : PacketCoherence Out order S.plan) :
    CarriedHistories (S.datum regime prepare order coherence) S.nativeBoundedStates.availability := by
  refine carriedHistories_of_answeredNativeBounds (data := S.datum regime prepare order coherence)
    (P := P) S.same rfl S.nativeBoundedStates.availability ?_
  intro h
  change {h : PreparedAnsweredHistory Ctx.availability P // h.NativeBounds} at h
  exact ⟨Ctx.availability, S.carried, h.1, rfl, h.2⟩

#print axioms PreparedAnsweredHistory.continues_with_nativeBounds
#print axioms PreparedAnsweredHistory.onStartRestriction_with_nativeBounds
#print axioms carriedHistories_of_answeredNativeBounds
#print axioms nativeBoundedStates
#print axioms nativeBoundedStartRestrictions
#print axioms nativeBoundedStates_carried

end PreparedAnsweredSetup

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
