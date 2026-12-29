import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.MemberReads
import Hilbert16.CleanRoom.Calculus.WindowTrialSheetReads
import Hilbert16.CleanRoom.Calculus.SelectedListTrialReply
/-! # What an old answer pays on the trials through the sheets

The trials through the sheets of a graph are one family of old tests which the old chart carries in the angular rooms. An old answer
replies on it, with the seeds of its members read from the seed of the frame. The same tests with the common part of their threshold
are such a family as well, so all thresholds of the reply are common comparisons. From the reply every member pays on the trials its
raw functions, those of its backgrounds, its transitions and its zero prefixes, at the marks of the free paths.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–158,223–241,280–306,795–855`. -/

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

end Hilbert16.CleanRoom.Series
