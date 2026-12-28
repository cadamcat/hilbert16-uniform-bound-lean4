import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.ContextRequestSuccessor
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.PayloadFromSeededFamily
import Hilbert16.FramePolynomial.Pending.CanonicalCutJoint
import Hilbert16.FramePolynomial.Pending.ContextNext
import Hilbert16.FramePolynomial.Pending.FrameOverlayLaterStep
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.RetainedTransitions
import Hilbert16.OneRateLayers.PathSupply.Continuation
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Framed polynomial continuation from the selected source states -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- An output state is on a given context state when its request overlays
the context, its test is the same weakened test, and it uses the context's
band lifts. Source: 03-separation.tex:91–112,1211–1287;
04-calculus.tex:46–77,245–313. -/
def FramePayloadStateOn {A : PacketTuple C s} {p : PacketPolynomial s} {Z : ItemDomainLists m n b}
    (out : PacketPathState (framePolyPayloadCore A p Z))
    (R : PacketRequest m n k b) (context : PacketPathState C) : Prop :=
  ∃ h : R.Refines context.request,
    out.request = R.frameOverlay context.request ∧
    HEq out.family (context.family.weaken (PacketRequest.frameOverlay_refines_right h) rfl) ∧
    (out.evaluation ()).lift = (context.evaluation ()).lift

variable (D : PacketData C)
  {β : Type} (Src : β → SeededFrameAtom C)
  (prepare : PacketRequest m n k b → PacketRequest m n k b)
  (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
  {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
  (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
  (p : PacketPolynomial s) (Z : ItemDomainLists m n b)

local notation "src" => (fun R => frameContextSourceRequest C
  (frameJointRequest A p (fun e => L.growthBound (index e)) L.contextGrowthBound R))
local notation "growthBound" => framePolyGrowthBound A p (fun e => L.growthBound (index e)) L.contextGrowthBound
local notation "joint" => framePolyCanonicalCutJoint A p (fun e => L.growthBound (index e))
  (fun e => L.growthBound_sameShape (index e)) L.contextGrowthBound L.contextGrowthBound_sameShape

include hindex L

/-- A later context state with all seed evaluations supplies the later
framed polynomial state. The later request is fixed before the context
advances. The original paths, band lifts and retained joins pass through
the two exact family overlays. The context retains its payment
for the prepared polynomial sources at each selected level. The output
has the polynomial growth bound on every refinement of its state request.
Source: `03-separation.tex:91–112,132–147,1107–1115,1211–1287`,
`04-calculus.tex:46–77,245–285,291–313`. -/
theorem framePolyPayload_continue_seededGrowth
    (G : PacketPathState C → Prop)
    (continues : ContinuationClosed C G)
    (planned : ∀ context, G context → ∃ Q : PacketRequest m n k b,
      context.request = (D.plan Q).working)
    (seeds : ∀ context, G context → ∀ x : β,
      ∃ E : ∀ i, PacketEvaluation (Src x).core (context.family.test i),
        (∀ i, (Src x).Good context.request (context.family.test i) (E i)) ∧
        ∀ i, (E i).lift = (context.evaluation i).lift)
    {old : PacketPathState (framePolyPayloadCore A p Z)}
    {R : PacketRequest m n k b} {context : PacketPathState C}
    (origin : FramePayloadStateOn old R context) (ctx : G context)
    (paid : (prepare (src R)).Refines context.request)
    (Rnext : PacketRequest m n k b) (later : LaterRequestExtension old.request Rnext) :
    ∃ out : PacketPathState (framePolyPayloadCore A p Z),
      (∃ next, G next ∧
        (prepare (src (framePolyControlPlan A p D Rnext).working)).Refines next.request ∧
        FramePayloadStateOn out (framePolyControlPlan A p D Rnext).working next) ∧
      PathContinuation old Rnext out ∧
      ∀ J, J.Refines out.request → PacketLabelGrowth out.family out.evaluation J (growthBound J) := by
  obtain ⟨hRO, oldRequest, oldFamily, oldLift⟩ := origin
  let Snext := (framePolyControlPlan A p D Rnext).working
  let B := framePolyBase prepare (src Snext) Rnext
  have join : B.retainedJoins = Rnext.retainedJoins :=
    (L.prepare_joinControls (src Snext)).1.trans (joint.2.2.1 Snext).1
  have eps : ∀ j ∈ Rnext.retainedJoins, B.maximumJoinEpsilon j = Rnext.maximumJoinEpsilon j := by
    intro j hj
    exact ((L.prepare_joinControls (src Snext)).2.1 j ((joint.2.2.1 Snext).1.symm ▸ hj)).trans
      (congrFun (joint.2.2.1 Snext).2.1 j)
  have norm : ∀ r ∈ B.normalizations, r ∉ Rnext.normalizations →
      ∀ j ∈ Rnext.retainedJoins, ∀ l, l ≤ j → r.exponent l = 0 := by
    intro r hr hn j hj l hl
    apply (L.prepare_joinControls (src Snext)).2.2.1 r hr ?_ j ((joint.2.2.1 Snext).1.symm ▸ hj) l hl
    exact fun h => hn ((joint.2.2.1 Snext).2.2 ▸ h)
  have oldLater : LaterRequestExtension (R.frameOverlay context.request) Rnext :=
    oldRequest ▸ later
  obtain ⟨J, extend, pay, Jjoins, Jcollar, _⟩ :=
    framePolyContext_laterRequest_exists context.request R hRO Rnext oldLater B join eps norm
      (framePolyBase_keepsJoinedTransitions (X := src R) (Y := src Snext) (prepare := prepare)
        oldLater paid
        (frameJointRequest_transitions A p (fun e => L.growthBound (index e)) L.contextGrowthBound
          Snext R)
        ((L.prepare_joinControls (src R)).2.2.2 (src Snext)))
  obtain ⟨next, nextGood, step⟩ := continues context ctx J extend
  have prep : (prepare (src Snext)).Refines next.request :=
    (framePolyBase_refines prepare (src Snext) Rnext).trans (pay.trans step.1.1)
  obtain ⟨ready, evaluation, ⟨bounds⟩, lift, growth⟩ :=
    framePolyPayload_of_seededFamily D Src prepare refines W L A index hindex p Z
      Snext next.request prep (planned next nextGood) next.family next.evaluation (seeds next nextGood)
  let out : PacketPathState (framePolyPayloadCore A p Z) :=
    ⟨Snext.frameOverlay next.request, next.family.weaken
      (PacketRequest.frameOverlay_refines_right ready) rfl, evaluation, bounds⟩
  refine ⟨out, ⟨next, nextGood, prep, ready, rfl, HEq.rfl, lift ()⟩, ?_, growth⟩
  obtain ⟨⟨_, compatible, joins, path, anchor, tags, contours⟩, collars, collar⟩ := step
  have requested := frameOverlay_refines_of (framePolyControlPlan A p D Rnext).refines ready
  have shown := frameOverlay_later_step oldLater compatible
    (framePolyControlPlan A p D Rnext).refines rfl (fun _ ht _ => ht)
  have relation (S : PacketPathState (framePolyPayloadCore A p Z))
      (h : S.request = R.frameOverlay context.request)
      (eq : HEq S.family (context.family.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl))
      (lifts : (S.evaluation ()).lift = (context.evaluation ()).lift) :
      PathContinuation S Rnext out := by
    rcases S with ⟨request, family, ev, bounds⟩
    dsimp only at h eq lifts
    subst request
    cases eq_of_heq eq
    have before (sign : Bool) (j : Fin m) :
        ((context.family.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl).test
          ()).geometry.room sign j = (context.family.test ()).geometry.room sign j :=
      (context.family.test ()).weaken_room_of_backstep
        (PacketRequest.frameOverlay_refines_right hRO) rfl sign j
    have after (sign : Bool) (j : Fin m) :
        (out.family.test ()).geometry.room sign j = (next.family.test ()).geometry.room sign j :=
      (next.family.test ()).weaken_room_of_backstep
        (PacketRequest.frameOverlay_refines_right ready) rfl sign j
    refine ⟨⟨requested, shown, joins.trans Jjoins, path, anchor,
      (lift ()).trans (tags.trans lifts.symm), ?_⟩, ?_, Jcollar.trans collar⟩
    · intro sign j hj
      dsimp only
      rw [before, after]
      exact contours sign j hj
    · intro sign j hj
      dsimp only
      rw [before, after]
      exact collars sign j hj
  exact relation old oldRequest oldFamily oldLift

#print axioms framePolyPayload_continue_seededGrowth

end Hilbert16.FramePolynomial
