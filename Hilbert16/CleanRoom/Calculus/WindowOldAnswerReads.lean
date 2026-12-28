import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.MemberReads
import Hilbert16.CleanRoom.Calculus.OldAnswerReads
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.PlainFamily
import Hilbert16.CleanRoom.Calculus.PreparedFreeClockOrder
import Hilbert16.CleanRoom.Calculus.RestrictionBoundsBack
import Hilbert16.CleanRoom.Calculus.SelectedListTrialReply
import Hilbert16.CleanRoom.Calculus.SymbolReads
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialSheetReads
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowServingReads
import Hilbert16.CleanRoom.Calculus.WindowSheetMarks
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.Calculus.WindowTrialSheetReads
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrictRefl
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
/-! # What an old answer pays on the trials through the sheets

The trials through the sheets of a graph are one family of old tests which the old chart carries in the angular rooms. An old answer
replies on it, with the seeds of its members read from the seed of the frame. The same tests with the common part of their threshold
are such a family as well, so all thresholds of the reply are common comparisons. From the reply every member pays on the trials its
raw functions, those of its backgrounds, its transitions and its zero prefixes, at the marks of the free paths.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–158,223–241,280–306,795–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.OrdinaryPacketPackages (ProductRoom)
open Hilbert16.IndependentDerivatives (SymbolBackstepStable)

section Served

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {c : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b c ι} {N : ℕ}
  {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko} {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}

/-- The old list law serves the actual selected sheet trials. -/
theorem WindowSheetService.trialListReply (A₀ : ListAnswers (V.restrict frameCut) old g) {a : A₀.Answer}
    (X : WindowSheetService G V mark branch J ρ (A₀.working a).controls A N)
    (tuned : ∀ i, ExplicitRulesTo (A.test i).path ((A.test i).workingAnchor - c.backstep)) :
    A₀.RepliesOnTrials a X.serving.actual := by
  have carried : V.carrier.Carries X.serving.actual := V.carrier_carries.mpr
    ⟨fun i => X.serving.explicitRules i (tuned (X.member i))
      (fun l => Hilbert16.CleanRoom.FreePath.monotoneOn_freeReferenceLog _ (tuned (X.member i)).tuned.follows l),
      fun i => (X.serving.side_power i).le, X.serving.references, X.serving.taylor⟩
  intro w index on seed lifts δ positive
  exact A₀.reply a index on X.Index X.serving.actual X.serving.angular carried seed lifts δ positive

/-- Read the numerical estimates from a reply on the marked sheet trials. -/
theorem WindowSheetService.old_paid_of_marked_reply
    {W : ListRequest m (n + q) k v (Fin.append b u)}
    (X : WindowSheetService G V mark branch J ρ W.controls A N) {w : ℕ}
    (index : Fin (w + 1) → Fin v) (e : Fin (w + 1)) {Q : PacketRequest m (n + q) k (Fin.append b u)}
    (refines : Q.Refines (W.member (index e))) {d : ℕ}
    (words : ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ Q.derivatives)
    {cuts : ∀ i, WorkingCuts (old (index i)).core ((W.select index).member i)}
    {good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space ((n + q) + k))}
    (reply : ListReply (W.select index) X.serving.actual (fun i => old (index i)) cuts
      (listSeeds (W := W.select index) (fun i => old (index i))
        (V.restrict frameCut).background (V.restrict frameCut).logarithm X.serving.seed)
      (fun i => g (index i)) good) :
    ∃ (H : RateThreshold m) (K p M : ℝ) (next : X.Index → Bool → Fin m → Tag), CommonFar X.serving.actual H ∧ 0 < K ∧ 0 < p ∧
      (∀ i sign (j : Fin m) (h : j.val + 1 < m), next i sign j = X.old i sign ⟨j.val + 1, h⟩) ∧
      RawsPaid X.serving.actual X.old (old (index e)).core.toPacketAtlas Q.labels d H (g (index e) Q) K p ∧
      (∀ l (Y : Finset (Bool × PacketLabel m)),
        (∀ sign (j : Fin m) (α : Space j.val), (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ Y → bandUse l sign j α ∈ Q.domainUses) →
        RawsPaid X.serving.actual X.old (S.context.backgroundAtlas l) Y d H (g (index e) Q) K p) ∧
      StepsPaid X.serving.actual X.old next (fun sign j => S.context.logarithm sign j j) (old (index e)).core.toPacketAtlas false
        (W.member (index e)).transitions d H K ∧
      (∀ l (Z : List (TransitionRequest m)), (∀ t ∈ Z, t ∈ (W.member (index e)).transitions) →
        (∀ t ∈ Z, t.prefixValues ≠ 0 → bandUse l t.sign t.band t.prefixValues ∈ (W.member (index e)).domainUses) →
        StepsPaid X.serving.actual X.old next (fun sign j => S.context.logarithm sign j j) (S.context.backgroundAtlas l) false Z d H K) ∧
      ∀ l, FlatPaid X.serving.actual X.old (S.context.backgroundAtlas l) d H M K p := by
  obtain ⟨H, K, p, M, next, common, K0, p0, follows, raws, backs, steps, backSteps, flat⟩ :=
    ListReply.member_paid reply X.serving.threshold_rateGap
      (mark := X.old) (fun _ i => X.serving.lifts i) e refines words
  rw [frameCut.backgroundAtlas] at backs flat
  rw [frameCut.logarithm] at steps
  rw [frameCut.backgroundAtlas, frameCut.logarithm] at backSteps
  exact ⟨H, K, p, M, next, common, K0, p0, follows, raws, backs, steps, backSteps, flat⟩

/-- An old answer replies on the trials through the sheets, and each selected member pays there at a smaller request its raw
functions, those of its backgrounds at their uses, its transitions and the zero prefixes of its backgrounds, at the marks of the free
paths, with one common threshold and one constant.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–158,223–241,280–306,795–855`. -/
theorem WindowSheetService.old_paid_of_trial_reply (A₀ : ListAnswers (V.restrict frameCut) old g) {a : A₀.Answer}
    (X : WindowSheetService G V mark branch J ρ (A₀.working a).controls A N) (reply : A₀.RepliesOnTrials a X.serving.actual) {w : ℕ}
    (index : Fin (w + 1) → Fin v) (on : A₀.On a (range index)) (e : Fin (w + 1)) {Q : PacketRequest m (n + q) k (Fin.append b u)}
    (refines : Q.Refines ((A₀.working a).member (index e))) {d : ℕ}
    (words : ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ Q.derivatives) :
    ∃ (H : RateThreshold m) (K p M : ℝ) (next : X.Index → Bool → Fin m → Tag), CommonFar X.serving.actual H ∧ 0 < K ∧ 0 < p ∧
      (∀ i sign (j : Fin m) (h : j.val + 1 < m), next i sign j = X.old i sign ⟨j.val + 1, h⟩) ∧
      RawsPaid X.serving.actual X.old (old (index e)).core.toPacketAtlas Q.labels d H (g (index e) Q) K p ∧
      (∀ l (Y : Finset (Bool × PacketLabel m)),
        (∀ sign (j : Fin m) (α : Space j.val), (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ Y → bandUse l sign j α ∈ Q.domainUses) →
        RawsPaid X.serving.actual X.old (S.context.backgroundAtlas l) Y d H (g (index e) Q) K p) ∧
      StepsPaid X.serving.actual X.old next (fun sign j => S.context.logarithm sign j j) (old (index e)).core.toPacketAtlas false
        ((A₀.working a).member (index e)).transitions d H K ∧
      (∀ l (Z : List (TransitionRequest m)), (∀ t ∈ Z, t ∈ ((A₀.working a).member (index e)).transitions) →
        (∀ t ∈ Z, t.prefixValues ≠ 0 → bandUse l t.sign t.band t.prefixValues ∈ ((A₀.working a).member (index e)).domainUses) →
        StepsPaid X.serving.actual X.old next (fun sign j => S.context.logarithm sign j j) (S.context.backgroundAtlas l) false Z d H K) ∧
      ∀ l, FlatPaid X.serving.actual X.old (S.context.backgroundAtlas l) d H M K p :=
  X.old_paid_of_marked_reply (frameCut := frameCut) index e refines words
    (reply index on (listSeeds (W := (A₀.working a).select index) (fun i => old (index i))
      (V.restrict frameCut).background (V.restrict frameCut).logarithm X.serving.seed) (fun _ _ _ => rfl) 1 one_pos)

/-- An old answer replies on the trials through the sheets, and each selected member pays there at a smaller request its raw
functions, those of its backgrounds at their uses, its transitions and the zero prefixes of its backgrounds, at the marks of the free
paths, with one common threshold and one constant.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–158,223–241,280–306,795–855`. -/
theorem WindowSheetService.old_paid (A₀ : ListAnswers (V.restrict frameCut) old g) {a : A₀.Answer}
    (X : WindowSheetService G V mark branch J ρ (A₀.working a).controls A N) (tuned : ∀ i, ExplicitRulesTo (A.test i).path ((A.test i).workingAnchor - c.backstep)) {w : ℕ}
    (index : Fin (w + 1) → Fin v) (on : A₀.On a (range index)) (e : Fin (w + 1)) {Q : PacketRequest m (n + q) k (Fin.append b u)}
    (refines : Q.Refines ((A₀.working a).member (index e))) {d : ℕ}
    (words : ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ Q.derivatives) :
    ∃ (H : RateThreshold m) (K p M : ℝ) (next : X.Index → Bool → Fin m → Tag), CommonFar X.serving.actual H ∧ 0 < K ∧ 0 < p ∧
      (∀ i sign (j : Fin m) (h : j.val + 1 < m), next i sign j = X.old i sign ⟨j.val + 1, h⟩) ∧
      RawsPaid X.serving.actual X.old (old (index e)).core.toPacketAtlas Q.labels d H (g (index e) Q) K p ∧
      (∀ l (Y : Finset (Bool × PacketLabel m)),
        (∀ sign (j : Fin m) (α : Space j.val), (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ Y → bandUse l sign j α ∈ Q.domainUses) →
        RawsPaid X.serving.actual X.old (S.context.backgroundAtlas l) Y d H (g (index e) Q) K p) ∧
      StepsPaid X.serving.actual X.old next (fun sign j => S.context.logarithm sign j j) (old (index e)).core.toPacketAtlas false
        ((A₀.working a).member (index e)).transitions d H K ∧
      (∀ l (Z : List (TransitionRequest m)), (∀ t ∈ Z, t ∈ ((A₀.working a).member (index e)).transitions) →
        (∀ t ∈ Z, t.prefixValues ≠ 0 → bandUse l t.sign t.band t.prefixValues ∈ ((A₀.working a).member (index e)).domainUses) →
        StepsPaid X.serving.actual X.old next (fun sign j => S.context.logarithm sign j j) (S.context.backgroundAtlas l) false Z d H K) ∧
      ∀ l, FlatPaid X.serving.actual X.old (S.context.backgroundAtlas l) d H M K p :=
  X.old_paid_of_trial_reply A₀ (X.trialListReply A₀ tuned) index on e refines words

/-- Read the numerical estimates from a reply on the marked sheet trials. -/
theorem WindowSheetService.symbols_paid_of_marked_reply
    {W : ListRequest m (n + q) k v (Fin.append b u)}
    (X : WindowSheetService G V mark branch J ρ W.controls A N) {w : ℕ}
    (index : Fin (w + 1) → Fin v) (e : Fin (w + 1)) (D : ProductRoom S.context)
    (core : (old (index e)).core = D.core)
    {cuts : ∀ i, WorkingCuts (old (index i)).core ((W.select index).member i)}
    {good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space ((n + q) + k))}
    (reply : ListReply (W.select index) X.serving.actual (fun i => old (index i)) cuts
      (listSeeds (W := W.select index) (fun i => old (index i))
        (V.restrict frameCut).background (V.restrict frameCut).logarithm X.serving.seed)
      (fun i => g (index i)) good) :
    ∃ next : X.Index → Bool → Fin m → Tag, (∀ i sign (j : Fin m) (h : j.val + 1 < m), next i sign j = X.old i sign ⟨j.val + 1, h⟩) ∧
      ∀ {p : Fin m} {slot : ComplexDerivativeSlot ((n + q) + k)} (T : OwningDerivativeSymbol S.context p slot), SymbolBackstepStable T →
      ∀ {R' Q : PacketRequest m (n + q) k (Fin.append b u)} (hR : TailRequest p R') (hQ : TailRequest p Q), Q.GrowthExtension R' →
        TailUsesGuarded R' → (T.demand R' hR).Refines (W.member (index e)) →
        (T.demand Q hQ).Refines (W.member (index e)) →
        T.sideNeed R' (g (index e) (T.demand R' hR)) ≤ R'.minimumSideWeight →
        ∀ {d : ℕ}, (∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ Q.derivatives) →
        ∃ (H : RateThreshold m) (K' p' : ℝ), CommonFar X.serving.actual H ∧ 0 ≤ K' ∧ 0 < p' ∧
          RawsPaid X.serving.actual X.old T.atlas Q.labels d H (T.growth Q (g (index e) (T.demand Q hQ))) K' p' ∧
          StepsPaid X.serving.actual X.old next (fun sign j => S.context.logarithm sign j j) T.atlas false R'.transitions d H K' := by
  obtain ⟨E, B, lifts, grows⟩ := ListReply.member_bounds reply
    (mark := X.old) (fun _ i => X.serving.lifts i) e
  obtain ⟨next, follows, paid⟩ := symbols_paid_of_restricted (A := X.serving.actual.withItems ((W.select index).items e))
    D core X.serving.threshold_rateGap B lifts grows
  refine ⟨next, follows, fun {_ _} T stable {_ _} hR hQ extension guarded pays pays₀ side {_} words => ?_⟩
  obtain ⟨H, K', p', commonH, K0, p0, raws, steps⟩ := paid T stable hR hQ extension guarded pays pays₀ side words
  exact ⟨H, K', p', commonH, K0, p0, raws.of_items, steps.of_items⟩

/-- An old answer pays on the trials through the sheets, at one next determination, the raw functions and the transitions of every
owning derivative symbol of the context at every pair of tail requests whose demands a member of the context refines.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–158,223–241,280–313,356–402,795–855`. -/
theorem WindowSheetService.symbols_paid_of_trial_reply (A₀ : ListAnswers (V.restrict frameCut) old g) {a : A₀.Answer}
    (X : WindowSheetService G V mark branch J ρ (A₀.working a).controls A N) (reply : A₀.RepliesOnTrials a X.serving.actual) {w : ℕ}
    (index : Fin (w + 1) → Fin v) (on : A₀.On a (range index)) (e : Fin (w + 1)) (D : ProductRoom S.context)
    (core : (old (index e)).core = D.core) :
    ∃ next : X.Index → Bool → Fin m → Tag, (∀ i sign (j : Fin m) (h : j.val + 1 < m), next i sign j = X.old i sign ⟨j.val + 1, h⟩) ∧
      ∀ {p : Fin m} {slot : ComplexDerivativeSlot ((n + q) + k)} (T : OwningDerivativeSymbol S.context p slot), SymbolBackstepStable T →
      ∀ {R' Q : PacketRequest m (n + q) k (Fin.append b u)} (hR : TailRequest p R') (hQ : TailRequest p Q), Q.GrowthExtension R' →
        TailUsesGuarded R' → (T.demand R' hR).Refines ((A₀.working a).member (index e)) →
        (T.demand Q hQ).Refines ((A₀.working a).member (index e)) →
        T.sideNeed R' (g (index e) (T.demand R' hR)) ≤ R'.minimumSideWeight →
        ∀ {d : ℕ}, (∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ Q.derivatives) →
        ∃ (H : RateThreshold m) (K' p' : ℝ), CommonFar X.serving.actual H ∧ 0 ≤ K' ∧ 0 < p' ∧
          RawsPaid X.serving.actual X.old T.atlas Q.labels d H (T.growth Q (g (index e) (T.demand Q hQ))) K' p' ∧
          StepsPaid X.serving.actual X.old next (fun sign j => S.context.logarithm sign j j) T.atlas false R'.transitions d H K' :=
  X.symbols_paid_of_marked_reply (frameCut := frameCut) index e D core
    (reply index on (listSeeds (W := (A₀.working a).select index) (fun i => old (index i))
      (V.restrict frameCut).background (V.restrict frameCut).logarithm X.serving.seed) (fun _ _ _ => rfl) 1 one_pos)

/-- An old answer pays on the trials through the sheets, at one next determination, the raw functions and the transitions of every
owning derivative symbol of the context at every pair of tail requests whose demands a member of the context refines.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–158,223–241,280–313,356–402,795–855`. -/
theorem WindowSheetService.symbols_paid (A₀ : ListAnswers (V.restrict frameCut) old g) {a : A₀.Answer}
    (X : WindowSheetService G V mark branch J ρ (A₀.working a).controls A N) (tuned : ∀ i, ExplicitRulesTo (A.test i).path ((A.test i).workingAnchor - c.backstep)) {w : ℕ}
    (index : Fin (w + 1) → Fin v) (on : A₀.On a (range index)) (e : Fin (w + 1)) (D : ProductRoom S.context)
    (core : (old (index e)).core = D.core) :
    ∃ next : X.Index → Bool → Fin m → Tag, (∀ i sign (j : Fin m) (h : j.val + 1 < m), next i sign j = X.old i sign ⟨j.val + 1, h⟩) ∧
      ∀ {p : Fin m} {slot : ComplexDerivativeSlot ((n + q) + k)} (T : OwningDerivativeSymbol S.context p slot), SymbolBackstepStable T →
      ∀ {R' Q : PacketRequest m (n + q) k (Fin.append b u)} (hR : TailRequest p R') (hQ : TailRequest p Q), Q.GrowthExtension R' →
        TailUsesGuarded R' → (T.demand R' hR).Refines ((A₀.working a).member (index e)) →
        (T.demand Q hQ).Refines ((A₀.working a).member (index e)) →
        T.sideNeed R' (g (index e) (T.demand R' hR)) ≤ R'.minimumSideWeight →
        ∀ {d : ℕ}, (∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ Q.derivatives) →
        ∃ (H : RateThreshold m) (K' p' : ℝ), CommonFar X.serving.actual H ∧ 0 ≤ K' ∧ 0 < p' ∧
          RawsPaid X.serving.actual X.old T.atlas Q.labels d H (T.growth Q (g (index e) (T.demand Q hQ))) K' p' ∧
          StepsPaid X.serving.actual X.old next (fun sign j => S.context.logarithm sign j j) T.atlas false R'.transitions d H K' :=
  X.symbols_paid_of_trial_reply A₀ (X.trialListReply A₀ tuned) index on e D core

/-- The context member of an old answer, a restricted copy of the context, pays on the trials through the sheets the raw functions and
the transitions of an owning derivative symbol of the context, at the marks of the free paths.
Source: `03-separation.tex:91–112,132–205,1380–1392`; `04-calculus.tex:46–77,95–127,280–313,356–402,795–855`. -/
theorem WindowSheetService.symbol_paid (A₀ : ListAnswers (V.restrict frameCut) old g) {a : A₀.Answer}
    (X : WindowSheetService G V mark branch J ρ (A₀.working a).controls A N) {w : ℕ}
    (index : Fin (w + 1) → Fin v) (on : A₀.On a (range index)) (e : Fin (w + 1)) (D : ProductRoom S.context)
    (core : (old (index e)).core = D.core) {p : Fin m} {slot : ComplexDerivativeSlot ((n + q) + k)}
    (T : OwningDerivativeSymbol S.context p slot) (stable : SymbolBackstepStable T) {R' Q : PacketRequest m (n + q) k (Fin.append b u)}
    (hR : TailRequest p R') (hQ : TailRequest p Q) (extension : Q.GrowthExtension R') (guarded : TailUsesGuarded R')
    (pays : (T.demand R' hR).Refines ((A₀.working a).member (index e)))
    (pays₀ : (T.demand Q hQ).Refines ((A₀.working a).member (index e)))
    (side : T.sideNeed R' (g (index e) (T.demand R' hR)) ≤ R'.minimumSideWeight) {d : ℕ}
    (words : ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ Q.derivatives)
    (trialReply : A₀.RepliesOnTrials a X.serving.actual) :
    ∃ (H : RateThreshold m) (K' p' : ℝ) (next : X.Index → Bool → Fin m → Tag), CommonFar X.serving.actual H ∧ 0 ≤ K' ∧ 0 < p' ∧
      (∀ i sign (j : Fin m) (h : j.val + 1 < m), next i sign j = X.old i sign ⟨j.val + 1, h⟩) ∧
      RawsPaid X.serving.actual X.old T.atlas Q.labels d H (T.growth Q (g (index e) (T.demand Q hQ))) K' p' ∧
      StepsPaid X.serving.actual X.old next (fun sign j => S.context.logarithm sign j j) T.atlas false R'.transitions d H K' := by
  obtain ⟨next, follows, read⟩ := X.symbols_paid_of_trial_reply A₀ trialReply index on e D core
  obtain ⟨H, K, p, common, K0, p0, raw, steps⟩ := read T stable hR hQ extension guarded pays pays₀ side words
  exact ⟨H, K, p, next, common, K0, p0, follows, raw, steps⟩

/-- The selected old members have numerical replies on the given
sheet trials, with seeds at the common marks. -/
def WindowSheetService.MarkedMemberReplies
    (frameCut : PacketRestriction S.context Ko) (old : Fin v → FrameAtom Ko)
    (g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ)
    {W : ListRequest m (n + q) k v (Fin.append b u)}
    (X : WindowSheetService G V mark branch J ρ W.controls A N) : Prop :=
  ∀ x : Fin v,
    let index : Fin 1 → Fin v := fun _ => x
    ∃ (cuts : ∀ i, WorkingCuts (old (index i)).core ((W.select index).member i))
      (good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space ((n + q) + k))),
      ListReply (W.select index) X.serving.actual (fun i => old (index i)) cuts
        (listSeeds (W := W.select index) (fun i => old (index i))
          (V.restrict frameCut).background (V.restrict frameCut).logarithm X.serving.seed)
        (fun i => g (index i)) good

/-- A joint reply supplies the marked replies of its members. -/
theorem WindowSheetService.markedMemberReplies_of_trialReply
    (A₀ : ListAnswers (V.restrict frameCut) old g) {a : A₀.Answer} (onU : A₀.On a univ)
    (X : WindowSheetService G V mark branch J ρ (A₀.working a).controls A N)
    (reply : A₀.RepliesOnTrials a X.serving.actual) :
    X.MarkedMemberReplies frameCut old g (W := A₀.working a) := by
  intro x
  let index : Fin 1 → Fin v := fun _ => x
  have on := A₀.on_subset a univ (range index) (subset_univ _) onU
  let seeds := listSeeds (W := (A₀.working a).select index) (fun i => old (index i))
    (V.restrict frameCut).background (V.restrict frameCut).logarithm X.serving.seed
  exact ⟨_, _, reply index on seeds (fun _ _ _ => rfl) 1 one_pos⟩

/-- Read the marked numerical estimates of this member. -/
theorem WindowSheetService.old_paid_of_marked_member
    {W : ListRequest m (n + q) k v (Fin.append b u)}
    (X : WindowSheetService G V mark branch J ρ W.controls A N)
    {x : Fin v} {Q : PacketRequest m (n + q) k (Fin.append b u)}
    (refines : Q.Refines (W.member x)) {d : ℕ}
    (words : ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ Q.derivatives)
    (reply : X.MarkedMemberReplies frameCut old g (W := W)) :
    ∃ (H : RateThreshold m) (K p M : ℝ) (next : X.Index → Bool → Fin m → Tag), CommonFar X.serving.actual H ∧ 0 < K ∧ 0 < p ∧
      (∀ i sign (j : Fin m) (h : j.val + 1 < m), next i sign j = X.old i sign ⟨j.val + 1, h⟩) ∧
      RawsPaid X.serving.actual X.old (old x).core.toPacketAtlas Q.labels d H (g x Q) K p ∧
      (∀ l (Y : Finset (Bool × PacketLabel m)),
        (∀ sign (j : Fin m) (α : Space j.val), (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ Y → bandUse l sign j α ∈ Q.domainUses) →
        RawsPaid X.serving.actual X.old (S.context.backgroundAtlas l) Y d H (g x Q) K p) ∧
      StepsPaid X.serving.actual X.old next (fun sign j => S.context.logarithm sign j j) (old x).core.toPacketAtlas false
        (W.member x).transitions d H K ∧
      (∀ l (Z : List (TransitionRequest m)), (∀ t ∈ Z, t ∈ (W.member x).transitions) →
        (∀ t ∈ Z, t.prefixValues ≠ 0 → bandUse l t.sign t.band t.prefixValues ∈ (W.member x).domainUses) →
        StepsPaid X.serving.actual X.old next (fun sign j => S.context.logarithm sign j j) (S.context.backgroundAtlas l) false Z d H K) ∧
      ∀ l, FlatPaid X.serving.actual X.old (S.context.backgroundAtlas l) d H M K p := by
  obtain ⟨cuts, good, paid⟩ := reply x
  exact X.old_paid_of_marked_reply (W := W) (frameCut := frameCut) (fun _ : Fin 1 => x) 0 refines words paid

/-- Read the marked numerical estimates of this member. -/
theorem WindowSheetService.symbols_paid_of_marked_member
    {W : ListRequest m (n + q) k v (Fin.append b u)}
    (X : WindowSheetService G V mark branch J ρ W.controls A N)
    {x : Fin v} (D : ProductRoom S.context)
    (core : (old x).core = D.core)
    (reply : X.MarkedMemberReplies frameCut old g (W := W)) :
    ∃ next : X.Index → Bool → Fin m → Tag, (∀ i sign (j : Fin m) (h : j.val + 1 < m), next i sign j = X.old i sign ⟨j.val + 1, h⟩) ∧
      ∀ {p : Fin m} {slot : ComplexDerivativeSlot ((n + q) + k)} (T : OwningDerivativeSymbol S.context p slot), SymbolBackstepStable T →
      ∀ {R' Q : PacketRequest m (n + q) k (Fin.append b u)} (hR : TailRequest p R') (hQ : TailRequest p Q), Q.GrowthExtension R' →
        TailUsesGuarded R' → (T.demand R' hR).Refines (W.member x) →
        (T.demand Q hQ).Refines (W.member x) →
        T.sideNeed R' (g x (T.demand R' hR)) ≤ R'.minimumSideWeight →
        ∀ {d : ℕ}, (∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ Q.derivatives) →
        ∃ (H : RateThreshold m) (K' p' : ℝ), CommonFar X.serving.actual H ∧ 0 ≤ K' ∧ 0 < p' ∧
          RawsPaid X.serving.actual X.old T.atlas Q.labels d H (T.growth Q (g x (T.demand Q hQ))) K' p' ∧
          StepsPaid X.serving.actual X.old next (fun sign j => S.context.logarithm sign j j) T.atlas false R'.transitions d H K' := by
  obtain ⟨cuts, good, paid⟩ := reply x
  exact X.symbols_paid_of_marked_reply (W := W) (frameCut := frameCut) (fun _ : Fin 1 => x) 0 D core paid

end Served

#print axioms WindowSheetService.old_paid_of_marked_member
#print axioms WindowSheetService.symbols_paid_of_marked_member
#print axioms WindowSheetService.markedMemberReplies_of_trialReply
#print axioms ListReply.member_paid
#print axioms WindowSheetService.trialListReply
#print axioms WindowSheetService.old_paid_of_marked_reply
#print axioms WindowSheetService.old_paid_of_trial_reply
#print axioms WindowSheetService.old_paid
#print axioms symbol_paid_of_restricted
#print axioms WindowSheetService.symbol_paid
#print axioms WindowSheetService.symbols_paid_of_marked_reply
#print axioms WindowSheetService.symbols_paid_of_trial_reply
#print axioms WindowSheetService.symbols_paid

end Hilbert16.CleanRoom.Series
