import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.OfRestrictionSmaller
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralFormula
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketLateralCentralFormula
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.ToLateral
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.ItemOrigins
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedJoinData
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LaterWordJoinRefinesRight
import Hilbert16.Blueprint.Pending.LaterWordJoinSame
import Hilbert16.Blueprint.Pending.OrdinaryAnchorProfileTransport
import Hilbert16.Blueprint.Pending.OverlayLaterStep
import Hilbert16.Blueprint.Pending.OverlayRefinesLeft
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
/-! # Tuples with jointly prepared original evaluations -/

noncomputable section

namespace Hilbert16.Blueprint

/-- Every member is evaluated from one actual old context, after a finite
preparation. The maps retain the same input functions, geometry and lifts.
Shared real backgrounds alone are not used as a joint-evaluation theorem.
Source: 04-calculus.tex:95–127,245–313,1006–1105. -/
structure SourcePacketTuple {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (C : PacketCore Tag F n b) (s : ℕ) extends PacketTuple C s where
  evaluationMap : ∀ i : Fin s, PreparedPacketEvaluationMap C (core i)

namespace SourcePacketTuple

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Any genuine old packet is a source-compatible family of copies. -/
def copies (C : PacketCore Tag F n b) (D : PacketData C) (s : ℕ) : SourcePacketTuple C s where
  core := fun _ => C
  data := fun _ => D
  path_supply := fun _ => D.pathSupply
  backgroundAtlas := fun _ => rfl
  background := fun _ => rfl
  logarithm := fun _ => rfl
  lift := fun _ => rfl
  free_domain := fun _ => rfl
  evaluationMap := fun _ => PreparedPacketEvaluationMap.identity C

/-- The source-compatible tuple is inhabited at positive arity over a
nonempty actual real packet room. No source tuple is assumed as input. -/
theorem copies_nonvacuity (C : PacketCore Tag F n b) (D : PacketData C) :
    ∃ A : SourcePacketTuple C 2, (∀ i, A.core i = C) ∧ C.realDomain.Nonempty :=
  ⟨copies C D 2, fun _ => rfl, ⟨D.regime.point 0, D.regime.admissible 0⟩⟩

end SourcePacketTuple

/-- Transport independent anchor tests from the source core `C` at request `O`
to a target core `Q` at request `W` along a packet restriction
`P : PacketRestriction C Q` and a prepared evaluation map
`M : PreparedPacketEvaluationMap C Q` whenever `(M.prepare S).Refines O`,
`W.Refines O` with equal Taylor order, `W.ordinary.smaller ⊆ O.ordinary.smaller`,
and `W`'s labels and domain uses are contained in `S`'s, when the map transports coverage.
Source: 03-separation.tex:1335–1354,1380–1392; 04-calculus.tex:46–77,245–313. -/
def IndependentAnchorTests.ofPreparedEvaluationMap
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C Q : PacketCore Tag F n b} {S W O : PacketRequest m n k b}
    {targets : PacketTargets Q W} {expressions : List (RateExpression m)}
    (P : PacketRestriction C Q) (M : PreparedPacketEvaluationMap C Q)
    (hMO : (M.prepare S).Refines O) (hWO : W.Refines O)
    (htaylor : W.taylorOrder = O.taylorOrder)
    (hsmall : W.ordinary.smaller ⊆ O.ordinary.smaller)
    (hlabels : W.labels ⊆ S.labels)
    (huses : ∀ u ∈ W.domainUses, u ∈ S.domainUses)
    (I : IndependentAnchorTests (targets.ofRestrictionSmaller P hsmall) expressions)
    (hM : PreparedCoverageTransport M.prepare M.refines M.evaluateOn) :
    IndependentAnchorTests targets expressions :=
  I.ofEvaluation hWO htaylor rfl rfl rfl
    (fun q => M.evaluateTo hMO hWO hlabels huses (I.evaluation q))
    (fun q sign => by
      rw [M.evaluateTo_lift]
      rfl)
    (I.coverage_transport hWO _ fun q _ hc =>
      M.coverAt_evaluateTo hM hMO hWO hlabels huses (I.evaluation q) hc)

/-- One-shot transport of independent anchor tests from a base request `O` to
an overlay request `S.overlay O` along `P : PacketRestriction C Q` and
`M : PreparedPacketEvaluationMap C Q` whenever `(M.prepare S).Refines O`.
See 03-separation.tex:91–112 and 04-calculus.tex:46–77,95–109. -/
def IndependentAnchorTests.ofOverlayEvaluationMap
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C Q : PacketCore Tag F n b} {S O : PacketRequest m n k b}
    {targets : PacketTargets Q (S.overlay O)}
    {expressions : List (RateExpression m)}
    (P : PacketRestriction C Q) (M : PreparedPacketEvaluationMap C Q)
    (hMO : (M.prepare S).Refines O)
    (I : IndependentAnchorTests
      (targets.ofRestrictionSmaller P
        (show (S.overlay O).ordinary.smaller ⊆ O.ordinary.smaller from Set.Subset.rfl))
      expressions)
    (hM : PreparedCoverageTransport M.prepare M.refines M.evaluateOn) :
    IndependentAnchorTests targets expressions :=
  I.ofPreparedEvaluationMap P M hMO
    (PacketRequest.overlay_refines_right ((M.refines S).trans hMO))
    rfl (show (S.overlay O).ordinary.smaller ⊆ O.ordinary.smaller from Set.Subset.rfl)
    Set.Subset.rfl (fun _ h => h) hM

/-- Heterogeneous equality of weakened tests when the base and target requests
and base tests agree. -/
theorem PacketTest.weaken_heq {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {O₁ O₂ R₁ R₂ : PacketRequest m n k b}
    {T₁ : PacketTest F n b O₁} {T₂ : PacketTest F n b O₂}
    (hO : O₁ = O₂) (hR : R₁ = R₂) (hT : HEq T₁ T₂)
    (href₁ : R₁.Refines O₁) (href₂ : R₂.Refines O₂) :
    HEq (T₁.weaken href₁) (T₂.weaken href₂) := by
  subst hO hR
  rcases eq_of_heq hT with rfl
  rfl

/-- The output plan preserves transitions at each retained join.
It may request further transitions at a fresh band. The base preparation
can expand each transition into several entries at its own band.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
def OverlayTransitions {m n k : ℕ} {b : Space n}
    (src prep : PacketRequest m n k b → PacketRequest m n k b) : Prop :=
  (∀ R, PacketRequest.KeepsJoinedTransitions R (src R)) ∧
  (∀ L R, TransitionOrigins (src L).transitions (src R).transitions
    (prep L).transitions (prep R).transitions)

/-- A prepared evaluation expands the transitions exposed by the overlay.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem OverlayTransitions.ofMap
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C Q : PacketCore Tag F n b} (M : PreparedPacketEvaluationMap C Q)
    {src : PacketRequest m n k b → PacketRequest m n k b}
    (unchanged : ∀ R, PacketRequest.KeepsJoinedTransitions R (src R)) :
    OverlayTransitions src (fun R => M.prepare (src R)) :=
  ⟨unchanged, fun L R => M.prepare_transitions (src L) (src R)⟩

/-- Selected history state for an overlay plan `(src R).overlay ((plan_C (prep R)).working)`,
backed by a base history `baseHistory : V.History` whose state request is refined
by `prep request`.
Source: 04-calculus.tex:245–313, 300–310. -/
structure OverlayHistory {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {plan_C : ∀ R, PlannedPacketRequest C R}
    (V : PacketAvailability C plan_C)
    (src prep : PacketRequest m n k b → PacketRequest m n k b) where
  request : PacketRequest m n k b
  baseHistory : V.History
  prep_refines : (prep request).Refines (V.state baseHistory).request
  joins_eq : (V.state baseHistory).request.retainedJoins = request.retainedJoins

namespace OverlayHistory

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {plan_C : ∀ R, PlannedPacketRequest C R}
  {V : PacketAvailability C plan_C}
  {src prep : PacketRequest m n k b → PacketRequest m n k b}

/-- Working request of an overlay history state: overlays `src h.request`'s
labels, domain uses, and transitions onto the base history state request. -/
def workingRequest (h : OverlayHistory V src prep) : PacketRequest m n k b :=
  (src h.request).overlay (V.state h.baseHistory).request

theorem workingRequest_refines_base
    (src_refines_prep : ∀ R, (src R).Refines (prep R))
    (h : OverlayHistory V src prep) :
    h.workingRequest.Refines (V.state h.baseHistory).request :=
  PacketRequest.overlay_refines_right
    ((src_refines_prep h.request).trans h.prep_refines)

/-- Unit-indexed test family weakened from the base history state to the
overlay working request. -/
def family (src_refines_prep : ∀ R, (src R).Refines (prep R))
    (h : OverlayHistory V src prep) :
    ControlledPacketTests F b h.workingRequest Unit :=
  (V.state h.baseHistory).family.weaken
    (h.workingRequest_refines_base src_refines_prep) rfl

/-- In a later request, an input needed at an old join was
already requested at that join. Its same-band expansion therefore
already belongs to the underlying history.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem kept (h : OverlayHistory V src prep) (tr : OverlayTransitions src prep)
    {R' : PacketRequest m n k b} (hr : LaterRequestExtension h.workingRequest R') :
    (V.state h.baseHistory).request.KeepsJoinedTransitions (prep R') := by
  intro t ht hj
  obtain ⟨u, hu, eq, use⟩ := tr.2 R' h.request t ht
  have held : u.band ∈ h.workingRequest.retainedJoins := eq.symm ▸ hj
  have old := hr.2.2.2.2.2.2 u (tr.1 R' u hu (hr.1.2.1 held)) held
  exact h.prep_refines.2.2.2.2.2.2.1 t (use old)

/-- The native continuation reads only words already present at a held
join when the prepared request preserves the output's word list. -/
theorem step_wordsKept (h : OverlayHistory V src prep)
    (src_refines_prep : ∀ R, (src R).Refines (prep R))
    (prep_controlsSame : ∀ R, (prep R).ControlsSame R)
    {R' : PacketRequest m n k b} (words : WordsKept h.workingRequest R') :
    WordsKept (V.state h.baseHistory).request
      (laterWordRequestJoin (V.state h.baseHistory).request (prep R')) := by
  intro held
  change ((V.state h.baseHistory).request.derivatives ∪ (prep R').derivatives) ⊆
    (V.state h.baseHistory).request.derivatives
  refine Finset.union_subset Finset.Subset.rfl ?_
  rw [(prep_controlsSame R').derivatives]
  exact (words held).trans ((src_refines_prep h.request).2.2.1.trans h.prep_refines.2.2.1)

/-- A continuation adds its prepared items to those paid by the old
request. The added right side carries the same entering-prefix condition. -/
private theorem laterWordRequestJoin_entries_iff {O P : PacketRequest m n k b} :
    HeldEntryPrefixes O (laterWordRequestJoin O P) ↔ HeldEntryPrefixes O P := by
  constructor
  · intro held j joined
    obtain ⟨labels, uses, transitions⟩ := held j joined
    exact ⟨fun x new => labels x (Finset.mem_union_right _ new),
      fun u new => uses u (List.mem_append_right _ new),
      fun t new => transitions t (List.mem_append_right _ new)⟩
  · intro held j joined
    obtain ⟨labels, uses, transitions⟩ := held j joined
    refine ⟨?_, ?_, ?_⟩
    · intro x new fresh
      exact labels x ((Finset.mem_union.mp new).resolve_left fresh) fresh
    · intro u new fresh
      exact uses u ((List.mem_append.mp new).resolve_left fresh) fresh
    · intro t new fresh
      exact transitions t ((List.mem_append.mp new).resolve_left fresh) fresh

/-- For the selected earlier history, each prepared item at a held join
is retained through an origin in the later request.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:291–313. -/
structure ItemReceipt (V : PacketAvailability C plan_C)
    (src prep : PacketRequest m n k b → PacketRequest m n k b) : Prop where
  origins : ∀ (h : OverlayHistory V src prep) (L : PacketRequest m n k b),
    LaterRequestExtension h.workingRequest L → HeldItemsCovered h.workingRequest L →
    ∀ j ∈ (V.state h.baseHistory).request.retainedJoins,
      ItemOrigins j L h.workingRequest (prep L) (V.state h.baseHistory).request
  /-- Every additional transition at a held join or its entering band reads a parent
  present in the base request or an item of the new preparation. -/
  transitionParents : ∀ (h : OverlayHistory V src prep) (L : PacketRequest m n k b),
    LaterRequestExtension h.workingRequest L → HeldItemsCovered h.workingRequest L →
    ∀ j ∈ (V.state h.baseHistory).request.retainedJoins, ∀ t ∈ (prep L).transitions,
      t.band.val ≤ j.val + 1 → t ∉ (V.state h.baseHistory).request.transitions →
      (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) ∈ (V.state h.baseHistory).request.labels ∨
      (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) ∈ (prep L).labels
  /-- The chosen base state has the fixed zero items of the preparation. -/
  prepared_zeros : ∀ (h : OverlayHistory V src prep),
    (withZeros C ((prep h.request).overlay (V.state h.baseHistory).request)).Refines
      (V.state h.baseHistory).request
  /-- A selected later preparation retains the finite items and entering
  prefixes of the earlier prepared request with its fixed zeros. -/
  prepared_held : ∀ (h : OverlayHistory V src prep) (L : PacketRequest m n k b),
    LaterRequestExtension h.workingRequest L → HeldDemandsKept h.workingRequest L →
    HeldPreparationItems
      (withZeros C ((prep h.request).overlay (V.state h.baseHistory).request)) (prep L)

/-- The selected base continuation keeps all items used at its held joins. -/
theorem step_demandsKept (h : OverlayHistory V src prep)
    (src_refines_prep : ∀ R, (src R).Refines (prep R))
    (prep_controlsSame : ∀ R, (prep R).ControlsSame R)
    (origins : ItemReceipt V src prep)
    {R' : PacketRequest m n k b} (later : LaterRequestExtension h.workingRequest R')
    (held : HeldDemandsKept h.workingRequest R') :
    HeldDemandsKept (V.state h.baseHistory).request
      (laterWordRequestJoin (V.state h.baseHistory).request (prep R')) := by
  let Q := (V.state h.baseHistory).request
  have paid := (origins.prepared_held h R' later held).monoEarlier
    (origins.prepared_zeros h) Finset.Subset.rfl
  refine ⟨h.step_wordsKept src_refines_prep prep_controlsSame held.words, ?_,
    laterWordRequestJoin_entries_iff.mpr paid.2⟩
  have itemKept (j : Fin m) (hj : j ∈ Q.retainedJoins) (item : RequestItem m)
      (mem : item.RequestedIn (prep R')) (touch : item.Touches j) : item.RequestedIn Q :=
    (origins.origins h R' later held.2 j hj).keeps
      (RequestItem.kept held.2 hj) item mem touch
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j hj l mem touch
    rcases Finset.mem_union.mp mem with old | new
    · exact old
    · exact itemKept j hj (.label l) new touch
  · intro j hj u mem touch
    rcases List.mem_append.mp mem with old | new
    · exact old
    · exact itemKept j hj (.use u) new touch
  · intro j hj r mem
    change r ∈ (prep R').normalizations at mem
    rw [(prep_controlsSame R').normalizations] at mem
    exact held.2.normalizations j hj r mem
  · intro j hj t ht near added
    rcases List.mem_append.mp ht with old | new
    · exact (added old).elim
    · rcases origins.transitionParents h R' later held.2 j hj t new near added with old | parent
      · exact old
      · exact itemKept j hj (.label (t.sign, ⟨t.band.castSucc, t.prefixValues⟩)) parent (Or.inl near)
  · intro j hj t ht near
    rcases List.mem_append.mp ht with old | new
    · exact old
    · exact itemKept j hj (.transition t) new near

/-- One-step later-request extension of an overlay history along the base
availability `V.next` at `laterWordRequestJoin Q (prep R')`.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
def step (prep_controlsSame : ∀ R, (prep R).ControlsSame R)
    (tr : OverlayTransitions src prep)
    (h : OverlayHistory V src prep)
    (R' : PacketRequest m n k b)
    (hr : LaterRequestExtension h.workingRequest R')
    (words : HeldDemandsKept (V.state h.baseHistory).request
      (laterWordRequestJoin (V.state h.baseHistory).request (prep R'))) :
    OverlayHistory V src prep :=
  let Q := (V.state h.baseHistory).request
  have hr_base : LaterRequestExtension Q (laterWordRequestJoin Q (prep R')) :=
    LaterRequestExtension.of_controlsSame
      (PacketRequest.overlay_controls (src h.request) Q)
      (prep_controlsSame R').symm hr (h.kept tr hr)
  let b' := V.next h.baseHistory (laterWordRequestJoin Q (prep R')) hr_base words
  { request := R'
    baseHistory := b'
    prep_refines :=
      (laterWordRequestJoin_refines_right Q (prep R')).trans
        (V.requested h.baseHistory (laterWordRequestJoin Q (prep R')) hr_base words)
    joins_eq :=
      (V.extension_joins h.baseHistory (laterWordRequestJoin Q (prep R')) hr_base words).trans
        ((laterWordRequestJoin_retainedJoins Q (prep R')).trans
          (prep_controlsSame R').retainedJoins) }

theorem step_requested
    (src_refines : ∀ R : PacketRequest m n k b, R.Refines (src R))
    (src_refines_prep : ∀ R : PacketRequest m n k b, (src R).Refines (prep R))
    (prep_controlsSame : ∀ R : PacketRequest m n k b, (prep R).ControlsSame R)
    (tr : OverlayTransitions src prep)
    (h : OverlayHistory V src prep)
    (R' : PacketRequest m n k b)
    (hr : LaterRequestExtension h.workingRequest R')
    (words : HeldDemandsKept (V.state h.baseHistory).request
      (laterWordRequestJoin (V.state h.baseHistory).request (prep R'))) :
    R'.Refines (h.step prep_controlsSame tr R' hr words).workingRequest :=
  PacketRequest.overlay_refines_left (src_refines R')
    ((src_refines_prep R').trans (h.step prep_controlsSame tr R' hr words).prep_refines)

theorem step_compatible
    (src_refines : ∀ R : PacketRequest m n k b, R.Refines (src R))
    (prep_controlsSame : ∀ R : PacketRequest m n k b, (prep R).ControlsSame R)
    (tr : OverlayTransitions src prep)
    (h : OverlayHistory V src prep)
    (R' : PacketRequest m n k b)
    (hr : LaterRequestExtension h.workingRequest R')
    (words : HeldDemandsKept (V.state h.baseHistory).request
      (laterWordRequestJoin (V.state h.baseHistory).request (prep R'))) :
    LaterRequestExtension h.workingRequest
      (h.step prep_controlsSame tr R' hr words).workingRequest := by
  let Q := (V.state h.baseHistory).request
  have hr_base : LaterRequestExtension Q (laterWordRequestJoin Q (prep R')) :=
    LaterRequestExtension.of_controlsSame
      (PacketRequest.overlay_controls (src h.request) Q)
      (prep_controlsSame R').symm hr (h.kept tr hr)
  exact LaterRequestExtension.overlay_step hr
    (V.compatible h.baseHistory (laterWordRequestJoin Q (prep R')) hr_base words)
    (src_refines R') (fun t ht hj => tr.1 R' t ht (hr.1.2.1 hj))

theorem step_joins
    (prep_controlsSame : ∀ R : PacketRequest m n k b, (prep R).ControlsSame R)
    (tr : OverlayTransitions src prep)
    (h : OverlayHistory V src prep)
    (R' : PacketRequest m n k b)
    (hr : LaterRequestExtension h.workingRequest R')
    (words : HeldDemandsKept (V.state h.baseHistory).request
      (laterWordRequestJoin (V.state h.baseHistory).request (prep R'))) :
    (h.step prep_controlsSame tr R' hr words).workingRequest.retainedJoins = R'.retainedJoins :=
  (h.step prep_controlsSame tr R' hr words).joins_eq

theorem step_same_path
    (src_refines_prep : ∀ R : PacketRequest m n k b, (src R).Refines (prep R))
    (prep_controlsSame : ∀ R : PacketRequest m n k b, (prep R).ControlsSame R)
    (tr : OverlayTransitions src prep)
    (h : OverlayHistory V src prep)
    (R' : PacketRequest m n k b)
    (hr : LaterRequestExtension h.workingRequest R')
    (words : HeldDemandsKept (V.state h.baseHistory).request
      (laterWordRequestJoin (V.state h.baseHistory).request (prep R'))) :
    SamePacketPath ((h.family src_refines_prep).test ())
      (((h.step prep_controlsSame tr R' hr words).family src_refines_prep).test ()) := by
  let Q := (V.state h.baseHistory).request
  have hr_base : LaterRequestExtension Q (laterWordRequestJoin Q (prep R')) :=
    LaterRequestExtension.of_controlsSame
      (PacketRequest.overlay_controls (src h.request) Q)
      (prep_controlsSame R').symm hr (h.kept tr hr)
  exact V.same_path h.baseHistory (laterWordRequestJoin Q (prep R')) hr_base words

theorem step_anchor
    (src_refines_prep : ∀ R : PacketRequest m n k b, (src R).Refines (prep R))
    (prep_controlsSame : ∀ R : PacketRequest m n k b, (prep R).ControlsSame R)
    (tr : OverlayTransitions src prep)
    (h : OverlayHistory V src prep)
    (R' : PacketRequest m n k b)
    (hr : LaterRequestExtension h.workingRequest R')
    (words : HeldDemandsKept (V.state h.baseHistory).request
      (laterWordRequestJoin (V.state h.baseHistory).request (prep R'))) :
    ((h.family src_refines_prep).test ()).workingAnchor ≤
      (((h.step prep_controlsSame tr R' hr words).family src_refines_prep).test ()).workingAnchor := by
  let Q := (V.state h.baseHistory).request
  have hr_base : LaterRequestExtension Q (laterWordRequestJoin Q (prep R')) :=
    LaterRequestExtension.of_controlsSame
      (PacketRequest.overlay_controls (src h.request) Q)
      (prep_controlsSame R').symm hr (h.kept tr hr)
  exact V.anchor h.baseHistory (laterWordRequestJoin Q (prep R')) hr_base words

theorem step_base_lifts
    (prep_controlsSame : ∀ R : PacketRequest m n k b, (prep R).ControlsSame R)
    (tr : OverlayTransitions src prep)
    (h : OverlayHistory V src prep)
    (R' : PacketRequest m n k b)
    (hr : LaterRequestExtension h.workingRequest R')
    (words : HeldDemandsKept (V.state h.baseHistory).request
      (laterWordRequestJoin (V.state h.baseHistory).request (prep R'))) :
    ((V.state (h.step prep_controlsSame tr R' hr words).baseHistory).evaluation ()).lift =
      ((V.state h.baseHistory).evaluation ()).lift := by
  let Q := (V.state h.baseHistory).request
  have hr_base : LaterRequestExtension Q (laterWordRequestJoin Q (prep R')) :=
    LaterRequestExtension.of_controlsSame
      (PacketRequest.overlay_controls (src h.request) Q)
      (prep_controlsSame R').symm hr (h.kept tr hr)
  exact V.lifts h.baseHistory (laterWordRequestJoin Q (prep R')) hr_base words

/-- A weakened room starts no earlier than the room. -/
private theorem weaken_room_start_le {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R O : PacketRequest m n k b} (T : PacketTest F n b O) (h : R.Refines O) (sign : Bool)
    (j : Fin m) :
    (T.geometry.room sign j).start ≤ ((T.weaken h).geometry.room sign j).start := by
  change (T.geometry.room sign j).start ≤ T.workingAnchor - R.backstep
  rw [T.geometry.common_start sign j]
  exact T.commonStart_le_weakenCut h

/-- A collar point past the start of the weakened room lies in the weakened collar. -/
private theorem weaken_mem_collar {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R O : PacketRequest m n k b} (T : PacketTest F n b O) (h : R.Refines O) {sign : Bool}
    {j : Fin m} {z : ℂ} (hz : z ∈ (T.geometry.room sign j).collar)
    (hs : ((T.weaken h).geometry.room sign j).start < z.re) :
    z ∈ ((T.weaken h).geometry.room sign j).collar := by
  change z ∈ ((T.geometry.restrictStart (T.workingAnchor - R.backstep)
    (T.commonStart_le_weakenCut h)).room sign j).collar
  rw [AngularGeometry.restrictStart_collar]
  exact ⟨hz, hs⟩

theorem step_base_joins
    (src_refines_prep : ∀ R : PacketRequest m n k b, (src R).Refines (prep R))
    (prep_controlsSame : ∀ R : PacketRequest m n k b, (prep R).ControlsSame R)
    (tr : OverlayTransitions src prep)
    (h : OverlayHistory V src prep)
    (R' : PacketRequest m n k b)
    (hr : LaterRequestExtension h.workingRequest R')
    (words : HeldDemandsKept (V.state h.baseHistory).request
      (laterWordRequestJoin (V.state h.baseHistory).request (prep R')))
    (sign : Bool) (j : Fin m)
    (hj : j ∈ h.workingRequest.retainedJoins) :
    (((h.step prep_controlsSame tr R' hr words).family src_refines_prep).test ()).geometry.epsilon j =
      ((h.family src_refines_prep).test ()).geometry.epsilon j ∧
    ∀ u,
      ((((h.step prep_controlsSame tr R' hr words).family src_refines_prep).test ()).geometry.room sign j).start < u →
      (((h.family src_refines_prep).test ()).geometry.room sign j).start < u →
      ((((h.step prep_controlsSame tr R' hr words).family src_refines_prep).test ()).geometry.room sign j).good u =
        (((h.family src_refines_prep).test ()).geometry.room sign j).good u := by
  let Q := (V.state h.baseHistory).request
  have hr_base : LaterRequestExtension Q (laterWordRequestJoin Q (prep R')) :=
    LaterRequestExtension.of_controlsSame
      (PacketRequest.overlay_controls (src h.request) Q)
      (prep_controlsSame R').symm hr (h.kept tr hr)
  obtain ⟨heps, hgood⟩ :=
    V.joins h.baseHistory (laterWordRequestJoin Q (prep R')) hr_base words sign j hj
  exact ⟨heps, fun u h1 h2 => hgood u ((weaken_room_start_le _
      ((h.step prep_controlsSame tr R' hr words).workingRequest_refines_base src_refines_prep)
      sign j).trans_lt h1)
    ((weaken_room_start_le _ (h.workingRequest_refines_base src_refines_prep) sign j).trans_lt h2)⟩

/-- The stepped base state keeps the retained collars of the old base state
beyond the old start. Source: 03-separation.tex:106–112,147–148,203–204.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem step_base_join_collars
    (src_refines_prep : ∀ R : PacketRequest m n k b, (src R).Refines (prep R))
    (prep_controlsSame : ∀ R : PacketRequest m n k b, (prep R).ControlsSame R)
    (tr : OverlayTransitions src prep)
    (h : OverlayHistory V src prep)
    (R' : PacketRequest m n k b)
    (hr : LaterRequestExtension h.workingRequest R')
    (words : HeldDemandsKept (V.state h.baseHistory).request
      (laterWordRequestJoin (V.state h.baseHistory).request (prep R')))
    (sign : Bool) (j : Fin m)
    (hj : j ∈ h.workingRequest.retainedJoins) (hm : j.val + 1 < m) :
    ∀ z ∈ ((((h.step prep_controlsSame tr R' hr words).family src_refines_prep).test ()).geometry.room
        sign j).collar,
      (((h.family src_refines_prep).test ()).geometry.room sign j).start < z.re →
        z ∈ (((h.family src_refines_prep).test ()).geometry.room sign j).collar := by
  let Q := (V.state h.baseHistory).request
  have hr_base : LaterRequestExtension Q (laterWordRequestJoin Q (prep R')) :=
    LaterRequestExtension.of_controlsSame
      (PacketRequest.overlay_controls (src h.request) Q)
      (prep_controlsSame R').symm hr (h.kept tr hr)
  intro z hz hs
  exact weaken_mem_collar _ (h.workingRequest_refines_base src_refines_prep)
    (V.join_collars h.baseHistory (laterWordRequestJoin Q (prep R')) hr_base words sign j hj hm z
      (PacketTest.weaken_collar_subset _
        ((h.step prep_controlsSame tr R' hr words).workingRequest_refines_base src_refines_prep) hz)
      ((weaken_room_start_le _ (h.workingRequest_refines_base src_refines_prep) sign j).trans_lt
        hs)) hs

/-- The stepped working request keeps the requested collar window: the overlay
keeps the base request's window, which the base availability keeps.
Source: 03-separation.tex:159–172; 04-calculus.tex:34–42.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem step_collar_window
    (prep_controlsSame : ∀ R : PacketRequest m n k b, (prep R).ControlsSame R)
    (tr : OverlayTransitions src prep)
    (h : OverlayHistory V src prep)
    (R' : PacketRequest m n k b)
    (hr : LaterRequestExtension h.workingRequest R')
    (words : HeldDemandsKept (V.state h.baseHistory).request
      (laterWordRequestJoin (V.state h.baseHistory).request (prep R'))) :
    R'.collarWindowConstant ≤
      (h.step prep_controlsSame tr R' hr words).workingRequest.collarWindowConstant := by
  let Q := (V.state h.baseHistory).request
  have hr_base : LaterRequestExtension Q (laterWordRequestJoin Q (prep R')) :=
    LaterRequestExtension.of_controlsSame
      (PacketRequest.overlay_controls (src h.request) Q)
      (prep_controlsSame R').symm hr (h.kept tr hr)
  have hw := V.collar_window h.baseHistory (laterWordRequestJoin Q (prep R')) hr_base words
  rw [← (prep_controlsSame R').collarWindowConstant]
  exact hw

end OverlayHistory

/-- Construct `PacketAvailability Q plan_Q` from a base availability
`V : PacketAvailability C plan_C`, a packet restriction `P : PacketRestriction C Q`,
source/preparation request maps `src prep` where `(plan_Q R).working = (src R).overlay (plan_C (prep R)).working`,
a base-to-overlay evaluation transport `evalOfBase`, and a differentiated-bounds
witness `boundsOfHistory` on each overlay history state.
Source: 04-calculus.tex:245–313, 300–310.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
def PacketAvailability.ofOverlay
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C Q : PacketCore Tag F n b}
    {plan_C : ∀ R, PlannedPacketRequest C R}
    {plan_Q : ∀ R, PlannedPacketRequest Q R}
    (V : PacketAvailability C plan_C)
    (P : PacketRestriction C Q)
    (src prep : PacketRequest m n k b → PacketRequest m n k b)
    (src_refines : ∀ R : PacketRequest m n k b, R.Refines (src R))
    (src_refines_prep : ∀ R : PacketRequest m n k b, (src R).Refines (prep R))
    (prep_controlsSame : ∀ R : PacketRequest m n k b, (prep R).ControlsSame R)
    (tr : OverlayTransitions src prep)
    (origins : OverlayHistory.ItemReceipt V src prep)
    (hworking : ∀ R, (plan_Q R).working = (src R).overlay (plan_C (prep R)).working)
    (hcomparisons : ∀ R, (plan_Q R).comparisons = (plan_C (prep R)).comparisons)
    (evalOfBase : ∀ {R O : PacketRequest m n k b} (hPO : (prep R).Refines O)
      {T : PacketTest F n b O},
      PacketEvaluation C T →
      PacketEvaluation Q
        (T.weaken (PacketRequest.overlay_refines_right ((src_refines_prep R).trans hPO))))
    (evalOfBase_lift : ∀ {R O : PacketRequest m n k b} (hPO : (prep R).Refines O)
      {T : PacketTest F n b O} (E : PacketEvaluation C T),
      (evalOfBase hPO E).lift = E.lift)
    (boundsOfHistory : ∀ (h : OverlayHistory V src prep),
      DifferentiatedPacketBounds (h.family src_refines_prep)
        (fun u => evalOfBase h.prep_refines ((V.state h.baseHistory).evaluation u)))
    (evalOfBase_cover : ∀ {R O : PacketRequest m n k b} (hPO : (prep R).Refines O)
      {T : PacketTest F n b O} (E : PacketEvaluation C T) (z : ℂ),
      T.CoverAt E.domain E.backgroundRawDomain z →
      (T.weaken (PacketRequest.overlay_refines_right ((src_refines_prep R).trans hPO))).CoverAt
        (evalOfBase hPO E).domain (evalOfBase hPO E).backgroundRawDomain z) :
    PacketAvailability Q plan_Q where
  History := OverlayHistory V src prep
  state h :=
    { request := h.workingRequest
      family := h.family src_refines_prep
      evaluation := fun u => evalOfBase h.prep_refines ((V.state h.baseHistory).evaluation u)
      bounds := boundsOfHistory h }
  free_rules h := V.free_rules h.baseHistory
  next h R' hr words := h.step prep_controlsSame tr R' hr (h.step_demandsKept src_refines_prep prep_controlsSame origins hr words)
  requested h R' hr words := h.step_requested src_refines src_refines_prep prep_controlsSame tr R' hr (h.step_demandsKept src_refines_prep prep_controlsSame origins hr words)
  compatible h R' hr words := h.step_compatible src_refines prep_controlsSame tr R' hr (h.step_demandsKept src_refines_prep prep_controlsSame origins hr words)
  initial_joins R := by
    rw [hworking R]
    exact (V.initial_joins (prep R)).trans (prep_controlsSame R).retainedJoins
  extension_joins h R' hr words := h.step_joins prep_controlsSame tr R' hr (h.step_demandsKept src_refines_prep prep_controlsSame origins hr words)
  clock_expression h :=
    (h.family src_refines_prep).logarithm_comparisons
      ⟨m - 1, by have hpos := Q.firstBand.isLt; omega⟩
  gap_expressions h j l hjl := (h.family src_refines_prep).gap_comparisons j l hjl
  same_path h R' hr words := h.step_same_path src_refines_prep prep_controlsSame tr R' hr (h.step_demandsKept src_refines_prep prep_controlsSame origins hr words)
  anchor h R' hr words := h.step_anchor src_refines_prep prep_controlsSame tr R' hr (h.step_demandsKept src_refines_prep prep_controlsSame origins hr words)
  lifts h R' hr words := by
    dsimp only
    rw [evalOfBase_lift, evalOfBase_lift]
    exact h.step_base_lifts prep_controlsSame tr R' hr (h.step_demandsKept src_refines_prep prep_controlsSame origins hr words)
  joins h R' hr words sign j hj :=
    h.step_base_joins src_refines_prep prep_controlsSame tr R' hr (h.step_demandsKept src_refines_prep prep_controlsSame origins hr words) sign j hj
  join_collars h R' hr words sign j hj hm :=
    h.step_base_join_collars src_refines_prep prep_controlsSame tr R' hr (h.step_demandsKept src_refines_prep prep_controlsSame origins hr words) sign j hj hm
  collar_window h R' hr words := h.step_collar_window prep_controlsSame tr R' hr (h.step_demandsKept src_refines_prep prep_controlsSame origins hr words)
  through_anchors R T := by
    have hsmall : (plan_Q R).working.ordinary.smaller ⊆
        (plan_C (prep R)).working.ordinary.smaller := by
      rw [hworking R]
      exact Set.Subset.rfl
    let T_base := T.ofRestrictionSmaller P hsmall
    obtain ⟨I_C, history_C, hh⟩ := V.through_anchors (prep R) T_base
    have href_over : ((src R).overlay (plan_C (prep R)).working).Refines
        (plan_C (prep R)).working :=
      PacketRequest.overlay_refines_right
        ((src_refines_prep R).trans (plan_C (prep R)).refines)
    have href_Q : (plan_Q R).working.Refines (plan_C (prep R)).working := by
      rw [hworking R]
      exact href_over
    have htaylor : (plan_Q R).working.taylorOrder =
        (plan_C (prep R)).working.taylorOrder := by
      rw [hworking R]
      rfl
    have hlabels : (plan_Q R).working.labels ⊆
        ((src R).overlay (plan_C (prep R)).working).labels := by
      rw [hworking R]
    have huses : ∀ u ∈ (plan_Q R).working.domainUses,
        u ∈ ((src R).overlay (plan_C (prep R)).working).domainUses := by
      rw [hworking R]
      exact fun _ hu => hu
    let evalQ : ∀ q, PacketEvaluation Q ((I_C.family.test q).weaken href_Q) := fun q =>
      (evalOfBase (plan_C (prep R)).refines (I_C.evaluation q)).ofWeakenLabels
        href_over href_Q hlabels huses (by rw [hworking R])
    have hevalQ_lift : ∀ q sign,
        (evalQ q).lift sign T_base.firstBand =
          (I_C.evaluation q).lift sign T_base.firstBand := by
      intro q sign
      change (evalOfBase (plan_C (prep R)).refines (I_C.evaluation q)).lift sign T_base.firstBand = _
      rw [evalOfBase_lift]
    let I₀ : IndependentAnchorTests T (plan_C (prep R)).comparisons :=
      I_C.ofEvaluation href_Q htaylor rfl rfl rfl evalQ hevalQ_lift
        (I_C.coverage_transport href_Q evalQ fun q z hc =>
          (evalOfBase_cover (plan_C (prep R)).refines (I_C.evaluation q) z hc).ofFewerDemands
            ((I_C.family.test q).ownerRegion_weaken_mono href_Q href_over (by rw [hworking R]))
            hlabels huses)
    let I : IndependentAnchorTests T (plan_Q R).comparisons :=
      { I₀ with comparisons := (hcomparisons R).symm ▸ I₀.comparisons }
    let history : ℕ → OverlayHistory V src prep := fun q =>
      { request := R
        baseHistory := history_C q
        prep_refines := by
          rw [(hh q).1]
          exact (plan_C (prep R)).refines
        joins_eq := by
          rw [(hh q).1]
          exact (V.initial_joins (prep R)).trans (prep_controlsSame R).retainedJoins }
    refine ⟨I, history, fun q => ⟨?_, ?_, ?_⟩⟩
    · change (src R).overlay (V.state (history_C q)).request = (plan_Q R).working
      rw [(hh q).1, hworking R]
    · exact PacketTest.weaken_heq (hh q).1
        (by
          change (src R).overlay (V.state (history_C q)).request = (plan_Q R).working
          rw [(hh q).1, hworking R])
        (hh q).2.1
        ((history q).workingRequest_refines_base src_refines_prep)
        href_Q
    · dsimp only [I, I₀, IndependentAnchorTests.ofEvaluation, evalQ]
      rw [evalOfBase_lift, (hh q).2.2, PacketEvaluation.ofWeakenLabels_lift, evalOfBase_lift]

/-- Special case of `PacketAvailability.ofOverlay` when `M : PreparedPacketEvaluationMap C Q`
provides the evaluation transport via `M.evaluateOverlay`.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
def PacketAvailability.ofPreparedEvaluationMap
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C Q : PacketCore Tag F n b}
    {plan_C : ∀ R, PlannedPacketRequest C R}
    {plan_Q : ∀ R, PlannedPacketRequest Q R}
    (V : PacketAvailability C plan_C)
    (P : PacketRestriction C Q)
    (M : PreparedPacketEvaluationMap C Q)
    (src : PacketRequest m n k b → PacketRequest m n k b)
    (src_refines : ∀ R : PacketRequest m n k b, R.Refines (src R))
    (prep_controlsSame : ∀ R : PacketRequest m n k b, (M.prepare (src R)).ControlsSame R)
    (src_transitions : ∀ R, PacketRequest.KeepsJoinedTransitions R (src R))
    (origins : OverlayHistory.ItemReceipt V src (fun R => M.prepare (src R)))
    (hworking : ∀ R, (plan_Q R).working = (src R).overlay (plan_C (M.prepare (src R))).working)
    (hcomparisons : ∀ R, (plan_Q R).comparisons = (plan_C (M.prepare (src R))).comparisons)
    (boundsOfHistory : ∀ (h : OverlayHistory V src (fun R => M.prepare (src R))),
      DifferentiatedPacketBounds (h.family (fun R => M.refines (src R)))
        (fun u => M.evaluateOverlay h.prep_refines ((V.state h.baseHistory).evaluation u)))
    (hM : PreparedCoverageTransport M.prepare M.refines M.evaluateOn) :
    PacketAvailability Q plan_Q :=
  PacketAvailability.ofOverlay V P src (fun R => M.prepare (src R))
    src_refines (fun R => M.refines (src R)) prep_controlsSame
    (OverlayTransitions.ofMap M src_transitions) origins hworking hcomparisons
    (fun {_ _} hPO {_} E => M.evaluateOverlay hPO E)
    (fun {_ _} hPO {_} E => M.evaluateOverlay_lift hPO E)
    boundsOfHistory
    (fun {_ _} hPO {_} E _ hc => coverAt_preparedOverlayEvaluation hM hPO E hc)

/-- Any `PacketLateralCentralFormula C Q f` and evaluation `E : PacketEvaluation Q T`
on a request `W` containing a root domain use `v ∈ W.domainUses`
(`v.backgroundNode = none` and `v.label.1.val = 0`) forces some lateral branch
`sign : Bool` such that every atom `a ∈ (f sign).atoms` has a local representative
at `T.input z` with tag `E.lift v.sign Q.firstBand` at every point `z` of `v`'s
region on band `v.owner`. In particular, if `v.owner ≠ Q.firstBand` and `f sign`
contains a first-band logarithm atom `PacketAtom.logarithm s C.firstBand i`, this
forces first-band logarithm coverage on the non-first band room `v.owner`.
See 04-calculus.tex:95–100,185–196,223–241. -/
theorem PacketLateralCentralFormula.rootDomainUse_forces_atom_representativeAt
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C Q : PacketCore Tag F n b} {f : Bool → PacketFormula C}
    (F_central : PacketLateralCentralFormula C Q f)
    {W : PacketRequest m n k b} {T : PacketTest F n b W}
    (E : PacketEvaluation Q T) (v : PacketDomainUse m)
    (hv : v ∈ W.domainUses) (hbg : v.backgroundNode = none)
    (h0 : v.label.1.val = 0) (hle : v.owner.val ≤ v.label.1.val)
    (z : ℂ)
    (hz : z ∈ T.admittedRegion E.coverageThreshold v.sign v.owner v.region) :
    ∃ sign : Bool, ∀ a ∈ (f sign).atoms,
      Nonempty (RepresentativeAt a.function (E.lift v.sign Q.firstBand) (T.input z)) := by
  have hdom := E.requested_domains v hv
  simp only [hbg] at hdom
  have hzD : z ∈ E.domain v.sign v.label :=
    hdom (Or.inl ((Nat.eq_zero_of_le_zero (h0 ▸ hle)).trans h0.symm)) hz
  have hlabel_root : v.label = PacketLabel.root m := by
    revert h0
    rcases v.label with ⟨⟨d, hd⟩, α⟩
    rintro (rfl : d = 0)
    unfold PacketLabel.root
    apply Sigma.ext (by rfl)
    apply heq_of_eq
    funext i
    exact Fin.elim0 i
  have hroot_band : (⟨Q.firstBand.castSucc, 0⟩ : PacketLabel m) = PacketLabel.root m := by
    have hfb := Q.firstBand_zero
    revert hfb
    rcases Q.firstBand with ⟨d, hd⟩
    rintro (rfl : d = 0)
    unfold PacketLabel.root
    apply Sigma.ext (by rfl)
    apply heq_of_eq
    funext i
    exact Fin.elim0 i
  rw [hlabel_root] at hzD
  obtain ⟨U_z, r_raw, _, hzU_z, htag_raw_r, hloc_raw⟩ :=
    (E.raw v.sign (PacketLabel.root m)).locally_represented z hzD
  have hin_raw : T.input z ∈ (Q.raw v.sign (PacketLabel.root m)).domain r_raw :=
    (hloc_raw z ⟨hzU_z, hzD⟩).1
  have htag_raw : (E.raw v.sign (PacketLabel.root m)).lift = E.lift v.sign Q.firstBand := by
    rw [← hroot_band]
    exact E.raw_lift v.sign Q.firstBand 0
  obtain ⟨rc⟩ := Q.root_coverage v.sign r_raw (T.input z) hin_raw
  obtain ⟨sign, U, val, _, hxU, _, hatoms, _, _⟩ :=
    F_central.local_formula rc.representative (T.input z) rc.contains
  refine ⟨sign, fun a ha => ?_⟩
  obtain ⟨r_atom, htag_atom, hdom_atom, _⟩ := hatoms a ha
  exact ⟨⟨r_atom, hdom_atom hxU,
    htag_atom.trans (rc.same_lift.trans (htag_raw_r.trans htag_raw))⟩⟩

/-- Special case of `PacketLateralCentralFormula.rootDomainUse_forces_atom_representativeAt`
for a sign-independent `PacketCentralFormula C Q f`.
See 04-calculus.tex:95–100,185–196,223–241. -/
theorem PacketCentralFormula.rootDomainUse_forces_atom_representativeAt
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C Q : PacketCore Tag F n b} {f : PacketFormula C}
    (F_central : PacketCentralFormula C Q f)
    {W : PacketRequest m n k b} {T : PacketTest F n b W}
    (E : PacketEvaluation Q T) (v : PacketDomainUse m)
    (hv : v ∈ W.domainUses) (hbg : v.backgroundNode = none)
    (h0 : v.label.1.val = 0) (hle : v.owner.val ≤ v.label.1.val)
    (z : ℂ)
    (hz : z ∈ T.admittedRegion E.coverageThreshold v.sign v.owner v.region)
    (a : PacketAtom C) (ha : a ∈ f.atoms) :
    Nonempty (RepresentativeAt a.function (E.lift v.sign Q.firstBand) (T.input z)) := by
  obtain ⟨_, h⟩ := F_central.toLateral.rootDomainUse_forces_atom_representativeAt E v hv hbg h0 hle z hz
  exact h a ha

/-- Combine a finite family of source requests over a base request `R` by
iterated `laterRequestJoin`, preserving all numerical and order controls of `R`. -/
def commonControlSourceRequest {m n k : ℕ} {b : Space n}
    (R : PacketRequest m n k b) :
    {t : ℕ} → (Fin t → PacketRequest m n k b) → PacketRequest m n k b
  | 0, _ => R
  | _ + 1, requests =>
      laterRequestJoin (requests (Fin.last _))
        (commonControlSourceRequest R (fun j => requests (Fin.castSucc j)))

theorem commonControlSourceRequest_controlsSame {m n k t : ℕ} {b : Space n}
    (R : PacketRequest m n k b)
    (requests : Fin t → PacketRequest m n k b) :
    (commonControlSourceRequest R requests).ControlsSame R := by
  induction t with
  | zero => exact PacketRequest.ControlsSame.refl R
  | succ t ih =>
    exact (laterRequestJoin_controlsSame_right (requests (Fin.last t))
      (commonControlSourceRequest R (fun j => requests (Fin.castSucc j)))).trans
      (ih (fun j => requests (Fin.castSucc j)))

theorem commonControlSourceRequest_refines_base {m n k t : ℕ} {b : Space n}
    (R : PacketRequest m n k b)
    (requests : Fin t → PacketRequest m n k b) :
    R.Refines (commonControlSourceRequest R requests) := by
  induction t with
  | zero => exact R.refines_refl
  | succ t ih =>
    exact (ih (fun j => requests (Fin.castSucc j))).trans
      (laterRequestJoin_refines_right (requests (Fin.last t))
        (commonControlSourceRequest R (fun j => requests (Fin.castSucc j))))

theorem commonControlSourceRequest_refines_member {m n k t : ℕ} {b : Space n}
    (R : PacketRequest m n k b)
    (requests : Fin t → PacketRequest m n k b)
    (hctrl : ∀ i : Fin t, (requests i).ControlsSame R)
    (i : Fin t) :
    (requests i).Refines (commonControlSourceRequest R requests) := by
  induction t with
  | zero => exact Fin.elim0 i
  | succ t ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have h_ih_ctrl :
          (requests (Fin.last t)).ControlsSame
            (commonControlSourceRequest R (fun j => requests (Fin.castSucc j))) :=
        (hctrl (Fin.last t)).trans
          (commonControlSourceRequest_controlsSame R
            (fun j => requests (Fin.castSucc j))).symm
      exact laterRequestJoin_refines_left_of_controlsSame h_ih_ctrl
    · exact (ih (fun l => requests (Fin.castSucc l))
        (fun l => hctrl (Fin.castSucc l)) j).trans
        (laterRequestJoin_refines_right (requests (Fin.last t))
          (commonControlSourceRequest R (fun l => requests (Fin.castSucc l))))

/-- Overlay an output-core pre-plan `P₀ : PlannedPacketRequest Q R` onto a
base-core plan `P_C : PlannedPacketRequest C prep_R` whenever `P₀.working`
refines `P_C.working` and `prep_R` shares `R`'s numerical/order controls.
Retains `P₀`'s truncations, child uses, and own-band closure definitionally,
while inheriting `P_C`'s ordinary room, numerical/order controls, and
comparisons.
See 03-separation.tex:91–112 and 04-calculus.tex:46–77,95–109. -/
def PlannedPacketRequest.ofOverlay
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C Q : PacketCore Tag F n b} {R prep_R : PacketRequest m n k b}
    (P₀ : PlannedPacketRequest Q R)
    (P_C : PlannedPacketRequest C prep_R)
    (h_ref : P₀.working.Refines P_C.working)
    (h_ctrl : prep_R.ControlsSame R) :
    PlannedPacketRequest Q R where
  working := P₀.working.overlay P_C.working
  refines := PacketRequest.overlay_refines_left P₀.refines h_ref
  comparisons := P_C.comparisons
  comparisons_clockFree := P_C.comparisons_clockFree
  buffer_requests p hp := by
    change p ∈ P_C.working.angularBufferPowers
    apply P_C.buffer_requests
    rw [h_ctrl.angularBufferPowers]
    exact hp
  safe_interval := by
    change P_C.working.safeIntervalLength ≤ R.safeIntervalLength
    exact P_C.safe_interval.trans (le_of_eq h_ctrl.safeIntervalLength)
  collar_window := by
    change R.collarWindowConstant ≤ P_C.working.collarWindowConstant
    exact (le_of_eq h_ctrl.collarWindowConstant.symm).trans P_C.collar_window
  truncation := P₀.truncation
  truncation_terms := P₀.truncation_terms
  child_use := P₀.child_use
  backgroundTruncation := P₀.backgroundTruncation
  backgroundTruncation_terms := P₀.backgroundTruncation_terms
  background_child_use := P₀.background_child_use

@[simp] theorem PlannedPacketRequest.ofOverlay_working
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C Q : PacketCore Tag F n b} {R prep_R : PacketRequest m n k b}
    (P₀ : PlannedPacketRequest Q R)
    (P_C : PlannedPacketRequest C prep_R)
    (h_ref : P₀.working.Refines P_C.working)
    (h_ctrl : prep_R.ControlsSame R) :
    (P₀.ofOverlay P_C h_ref h_ctrl).working = P₀.working.overlay P_C.working :=
  rfl

@[simp] theorem PlannedPacketRequest.ofOverlay_comparisons
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C Q : PacketCore Tag F n b} {R prep_R : PacketRequest m n k b}
    (P₀ : PlannedPacketRequest Q R)
    (P_C : PlannedPacketRequest C prep_R)
    (h_ref : P₀.working.Refines P_C.working)
    (h_ctrl : prep_R.ControlsSame R) :
    (P₀.ofOverlay P_C h_ref h_ctrl).comparisons = P_C.comparisons :=
  rfl

theorem PlannedPacketRequest.ofOverlay_ordinary_room
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C Q : PacketCore Tag F n b} {R prep_R : PacketRequest m n k b}
    (P₀ : PlannedPacketRequest Q R)
    (P_C : PlannedPacketRequest C prep_R)
    (h_ref : P₀.working.Refines P_C.working)
    (h_ctrl : prep_R.ControlsSame R)
    (h_ord : ∀ t : Space n,
      (fun j => (t j : ℂ)) ∈ P₀.working.ordinary.larger → t ∈ Q.ordinaryDomain)
    (t : Space n)
    (ht : (fun j => (t j : ℂ)) ∈ (P₀.ofOverlay P_C h_ref h_ctrl).working.ordinary.larger) :
    t ∈ Q.ordinaryDomain := by
  rcases h_ref with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h_large, _⟩
  exact h_ord t (h_large ht)

/-- Independent anchor tests for a planned request constructed via
`PlannedPacketRequest.ofOverlay` and `M : PreparedPacketEvaluationMap C Q`.
See 03-separation.tex:91–112 and 04-calculus.tex:46–77,95–109. -/
theorem PlannedPacketRequest.ofOverlay_independent_tests
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C Q : PacketCore Tag F n b}
    (D : PacketData C)
    (P : PacketRestriction C Q)
    (M : PreparedPacketEvaluationMap C Q)
    (P₀ : ∀ R : PacketRequest m n k b, PlannedPacketRequest Q R)
    (prep_controlsSame : ∀ R : PacketRequest m n k b, (M.prepare (P₀ R).working).ControlsSame R)
    (hM : PreparedCoverageTransport M.prepare M.refines M.evaluateOn)
    (R : PacketRequest m n k b)
    (targets : PacketTargets Q
      ((P₀ R).ofOverlay (D.plan (M.prepare (P₀ R).working))
        ((M.refines (P₀ R).working).trans (D.plan (M.prepare (P₀ R).working)).refines)
        (prep_controlsSame R)).working) :
    Nonempty (IndependentAnchorTests targets
      ((P₀ R).ofOverlay (D.plan (M.prepare (P₀ R).working))
        ((M.refines (P₀ R).working).trans (D.plan (M.prepare (P₀ R).working)).refines)
        (prep_controlsSame R)).comparisons) := by
  let S := (P₀ R).working
  let P_C := D.plan (M.prepare S)
  have hsmall : (S.overlay P_C.working).ordinary.smaller ⊆ P_C.working.ordinary.smaller :=
    Set.Subset.rfl
  obtain ⟨I⟩ := D.independent_tests (M.prepare S) (targets.ofRestrictionSmaller P hsmall)
  exact ⟨I.ofOverlayEvaluationMap P M P_C.refines hM⟩

/-- Availability for a planned request family constructed via
`PlannedPacketRequest.ofOverlay` and `M : PreparedPacketEvaluationMap C Q`.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
def PlannedPacketRequest.ofOverlay_availability
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C Q : PacketCore Tag F n b}
    {plan_C : ∀ R, PlannedPacketRequest C R}
    (V : PacketAvailability C plan_C)
    (P : PacketRestriction C Q)
    (M : PreparedPacketEvaluationMap C Q)
    (P₀ : ∀ R : PacketRequest m n k b, PlannedPacketRequest Q R)
    (prep_controlsSame : ∀ R : PacketRequest m n k b, (M.prepare (P₀ R).working).ControlsSame R)
    (src_transitions : ∀ R, PacketRequest.KeepsJoinedTransitions R (P₀ R).working)
    (origins : OverlayHistory.ItemReceipt V (fun R => (P₀ R).working)
      (fun R => M.prepare (P₀ R).working))
    (boundsOfHistory : ∀ (h : OverlayHistory V (fun R => (P₀ R).working)
      (fun R => M.prepare (P₀ R).working)),
      DifferentiatedPacketBounds (h.family (fun R => M.refines (P₀ R).working))
        (fun u => M.evaluateOverlay h.prep_refines ((V.state h.baseHistory).evaluation u)))
    (hM : PreparedCoverageTransport M.prepare M.refines M.evaluateOn) :
    PacketAvailability Q (fun R =>
      (P₀ R).ofOverlay (plan_C (M.prepare (P₀ R).working))
        ((M.refines (P₀ R).working).trans (plan_C (M.prepare (P₀ R).working)).refines)
        (prep_controlsSame R)) :=
  PacketAvailability.ofPreparedEvaluationMap V P M
    (fun R => (P₀ R).working)
    (fun R => (P₀ R).refines)
    prep_controlsSame src_transitions origins
    (fun _ => rfl)
    (fun _ => rfl)
    boundsOfHistory hM

end Hilbert16.Blueprint
