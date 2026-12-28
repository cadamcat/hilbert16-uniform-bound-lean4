import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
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
import Hilbert16.CleanRoom.Calculus.MemberReads
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.OldAnswerReads
import Hilbert16.CleanRoom.Calculus.OldAtlasPayments
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.SelectedListTrialReply
import Hilbert16.CleanRoom.Calculus.SheetPlaceReads
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedJoins
import Hilbert16.CleanRoom.Calculus.SourcePayments
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowAtlasPayments
import Hilbert16.CleanRoom.Calculus.WindowAtlasReads
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowOldAnswerReads
import Hilbert16.CleanRoom.Calculus.WindowSheetMarks
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.SymbolTransport
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # What one old answer pays for the atlas of a member

An old answer replies on the trials through the sheets. Its members pay there their raw functions at the labels of smaller requests:
a member and its backgrounds the main source, the equation members the equations, and the context member the owning derivative symbols
of the context at their tail requests. At requests which contain the labels read from some old items, this is what the old answer pays
for the atlas of a member or of one of its backgrounds.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127,280–313,356–402,795–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.OrdinaryPacketPackages (ProductRoom)
open Hilbert16.RetestCompatibility.DerivativePassive (retainedSymbols_sources)

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {c : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b c ι} {N : ℕ}
  {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko} {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}

namespace WindowSheetService

/-- A member of an old answer pays on the trials through the sheets its raw functions at the labels of a smaller request.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–158,795–855`. -/
theorem main_paid_of_marked_members
    {W : ListRequest m (n + q) k v (Fin.append b u)}
    (X : WindowSheetService G V mark branch J ρ W.controls A N)  {x : Fin v}
    {Q : PacketRequest m (n + q) k (Fin.append b u)} (refines : Q.Refines (W.member x)) {d : ℕ}
    (words : ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ Q.derivatives)
    {Y : Finset (Bool × PacketLabel m)} (labels : Y ⊆ Q.labels)
    (trialReply : X.MarkedMemberReplies frameCut old g (W := W)) :
    ∃ (H : RateThreshold m) (K p : ℝ), CommonFar X.serving.actual H ∧ 0 ≤ K ∧ 0 < p ∧
      RawsPaid X.serving.actual X.old (old x).core.toPacketAtlas Y d H (g x Q) K p := by
  obtain ⟨H, K, p, _M, _next, common, K0, p0, _follows, raws, _rest⟩ :=
    X.old_paid_of_marked_member refines words trialReply
  exact ⟨H, K, p, common, K0.le, p0, raws.mono labels le_rfl (fun _ _ h => h) le_rfl K0.le le_rfl le_rfl⟩

/-- A member of an old answer pays on the trials through the sheets its raw functions at the labels of a smaller request.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–158,795–855`. -/
theorem main_paid (A₀ : ListAnswers (V.restrict frameCut) old g) {a : A₀.Answer} (onU : A₀.On a univ)
    (X : WindowSheetService G V mark branch J ρ (A₀.working a).controls A N)  {x : Fin v}
    {Q : PacketRequest m (n + q) k (Fin.append b u)} (refines : Q.Refines ((A₀.working a).member x)) {d : ℕ}
    (words : ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ Q.derivatives)
    {Y : Finset (Bool × PacketLabel m)} (labels : Y ⊆ Q.labels)
    (trialReply : A₀.RepliesOnTrials a X.serving.actual) :
    ∃ (H : RateThreshold m) (K p : ℝ), CommonFar X.serving.actual H ∧ 0 ≤ K ∧ 0 < p ∧
      RawsPaid X.serving.actual X.old (old x).core.toPacketAtlas Y d H (g x Q) K p := by
  obtain ⟨H, K, p, _M, _next, common, K0, p0, _follows, raws, _rest⟩ :=
    X.old_paid_of_trial_reply A₀ trialReply (fun _ : Fin 1 => x) (A₀.on_subset a univ _ (subset_univ _) onU) 0 refines words
  exact ⟨H, K, p, common, K0.le, p0, raws.mono labels le_rfl (fun _ _ h => h) le_rfl K0.le le_rfl le_rfl⟩

/-- A member of an old answer pays on the trials through the sheets the raw functions of a background at the labels whose band uses
a smaller request asks. Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–158,223–241,795–855`. -/
theorem background_paid_of_marked_members
    {W : ListRequest m (n + q) k v (Fin.append b u)}
    (X : WindowSheetService G V mark branch J ρ W.controls A N)  {x : Fin v}
    {Q : PacketRequest m (n + q) k (Fin.append b u)} (refines : Q.Refines (W.member x)) {d : ℕ}
    (words : ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ Q.derivatives) (l : Fin m)
    {Y : Finset (Bool × PacketLabel m)}
    (uses : ∀ sign (j : Fin m) (α : Space j.val), (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ Y → bandUse l sign j α ∈ Q.domainUses)
    (trialReply : X.MarkedMemberReplies frameCut old g (W := W)) :
    ∃ (H : RateThreshold m) (K p : ℝ), CommonFar X.serving.actual H ∧ 0 ≤ K ∧ 0 < p ∧
      RawsPaid X.serving.actual X.old (S.context.backgroundAtlas l) Y d H (g x Q) K p := by
  obtain ⟨H, K, p, _M, _next, common, K0, p0, _follows, _raws, backs, _rest⟩ :=
    X.old_paid_of_marked_member refines words trialReply
  exact ⟨H, K, p, common, K0.le, p0, backs l Y uses⟩

/-- A member of an old answer pays on the trials through the sheets the raw functions of a background at the labels whose band uses
a smaller request asks. Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–158,223–241,795–855`. -/
theorem background_paid (A₀ : ListAnswers (V.restrict frameCut) old g) {a : A₀.Answer} (onU : A₀.On a univ)
    (X : WindowSheetService G V mark branch J ρ (A₀.working a).controls A N)  {x : Fin v}
    {Q : PacketRequest m (n + q) k (Fin.append b u)} (refines : Q.Refines ((A₀.working a).member x)) {d : ℕ}
    (words : ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ Q.derivatives) (l : Fin m)
    {Y : Finset (Bool × PacketLabel m)}
    (uses : ∀ sign (j : Fin m) (α : Space j.val), (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ Y → bandUse l sign j α ∈ Q.domainUses)
    (trialReply : A₀.RepliesOnTrials a X.serving.actual) :
    ∃ (H : RateThreshold m) (K p : ℝ), CommonFar X.serving.actual H ∧ 0 ≤ K ∧ 0 < p ∧
      RawsPaid X.serving.actual X.old (S.context.backgroundAtlas l) Y d H (g x Q) K p := by
  obtain ⟨H, K, p, _M, _next, common, K0, p0, _follows, _raws, backs, _rest⟩ :=
    X.old_paid_of_trial_reply A₀ trialReply (fun _ : Fin 1 => x) (A₀.on_subset a univ _ (subset_univ _) onU) 0 refines words
  exact ⟨H, K, p, common, K0.le, p0, backs l Y uses⟩

/-- The equation members of an old answer pay on the trials through the sheets the raw functions of the equations at the labels of
smaller requests. Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–158,795–855,968–977`. -/
theorem equations_paid_of_marked_members
    {W : ListRequest m (n + q) k v (Fin.append b u)}
    (X : WindowSheetService G V mark branch J ρ W.controls A N)
    {equation : Fin q → Fin v} (atlas : ∀ r, (old (equation r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (Q : Fin q → PacketRequest m (n + q) k (Fin.append b u)) (refines : ∀ r, (Q r).Refines (W.member (equation r)))
    {d : ℕ} (words : ∀ r, ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ (Q r).derivatives) (r : Fin q)
    (trialReply : X.MarkedMemberReplies frameCut old g (W := W)) :
    ∃ (H : RateThreshold m) (K p : ℝ), CommonFar X.serving.actual H ∧ 0 ≤ K ∧ 0 < p ∧
      RawsPaid X.serving.actual X.old (P.equation r).toPacketAtlas (Q r).labels d H (g (equation r) (Q r)) K p := by
  obtain ⟨H, K, p, common, K0, p0, raws⟩ := X.main_paid_of_marked_members (refines r) (words r) subset_rfl trialReply
  refine ⟨H, K, p, common, K0, p0, ?_⟩
  rw [← atlas r]
  exact raws

/-- The equation members of an old answer pay on the trials through the sheets the raw functions of the equations at the labels of
smaller requests. Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–158,795–855,968–977`. -/
theorem equations_paid (A₀ : ListAnswers (V.restrict frameCut) old g) {a : A₀.Answer} (onU : A₀.On a univ)
    (X : WindowSheetService G V mark branch J ρ (A₀.working a).controls A N)
    {equation : Fin q → Fin v} (atlas : ∀ r, (old (equation r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (Q : Fin q → PacketRequest m (n + q) k (Fin.append b u)) (refines : ∀ r, (Q r).Refines ((A₀.working a).member (equation r)))
    {d : ℕ} (words : ∀ r, ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ (Q r).derivatives) (r : Fin q)
    (trialReply : A₀.RepliesOnTrials a X.serving.actual) :
    ∃ (H : RateThreshold m) (K p : ℝ), CommonFar X.serving.actual H ∧ 0 ≤ K ∧ 0 < p ∧
      RawsPaid X.serving.actual X.old (P.equation r).toPacketAtlas (Q r).labels d H (g (equation r) (Q r)) K p := by
  obtain ⟨H, K, p, common, K0, p0, raws⟩ := X.main_paid A₀ onU (refines r) (words r) subset_rfl trialReply
  refine ⟨H, K, p, common, K0, p0, ?_⟩
  rw [← atlas r]
  exact raws

/-- What an old answer pays for an atlas, from its main source, the equation members and the context member, at requests which contain
the labels read from some old items: smaller requests of the equation members, and tail requests of the owning derivative symbols of the
context whose demands the context member contains. The flat backgrounds and the next determinations come from a member.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127,280–313,356–402,795–855`. -/
theorem exists_atlasPaid_of_requests_of_marked_members
    {W : ListRequest m (n + q) k v (Fin.append b u)}
    (X : WindowSheetService G V mark branch J ρ W.controls A (N + 1))
    {Aₓ : PacketAtlas Tag F (n + q) (Fin.append b u)} {clean : Bool} {t : Finset (OldItem m q)} {d : ℕ} (le : N ≤ d)
    (eqItems : ∀ r, OldItem.raw (.equation r) 0 ∈ t) {κb : ℝ}
    (main : ∃ (H : RateThreshold m) (κ K p : ℝ), |κ| ≤ κb ∧ CommonFar X.serving.actual H ∧ 0 ≤ K ∧ 0 < p ∧
      RawsPaid X.serving.actual X.old Aₓ (itemLabels (contextSymbols S) Aₓ clean t .main) d H κ K p)
    {x : Fin v} {Qx : PacketRequest m (n + q) k (Fin.append b u)} (refx : Qx.Refines (W.member x))
    (wordsx : ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ Qx.derivatives)
    {equation : Fin q → Fin v} (atlas : ∀ r, (old (equation r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (Qe : Fin q → PacketRequest m (n + q) k (Fin.append b u)) (refe : ∀ r, (Qe r).Refines (W.member (equation r)))
    (wordse : ∀ r, ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ (Qe r).derivatives)
    (labelse : ∀ r, itemLabels (contextSymbols S) Aₓ clean t (.equation r) ⊆ (Qe r).labels)
    (boundE : ∀ r, |g (equation r) (Qe r)| ≤ κb) {ctx : Fin v} (D : ProductRoom S.context) (core : (old ctx).core = D.core)
    (tails : ∀ (j : Fin m) (i : Fin q) (im : Bool), ∃ (r : ℕ) (R' Q : Fin r → PacketRequest m (n + q) k (Fin.append b u))
      (hR : ∀ p, TailRequest j (R' p)) (hQ : ∀ p, TailRequest j (Q p)), (∀ p, (Q p).GrowthExtension (R' p) ∧ TailUsesGuarded (R' p) ∧
      ((contextSymbols S j (unknownDerivativeSlot n k i im)).demand (R' p) (hR p)).Refines (W.member ctx) ∧
      ((contextSymbols S j (unknownDerivativeSlot n k i im)).demand (Q p) (hQ p)).Refines (W.member ctx) ∧
      (contextSymbols S j (unknownDerivativeSlot n k i im)).sideNeed (R' p)
        (g ctx ((contextSymbols S j (unknownDerivativeSlot n k i im)).demand (R' p) (hR p))) ≤ (R' p).minimumSideWeight ∧
      (∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ (Q p).derivatives) ∧
      |(contextSymbols S j (unknownDerivativeSlot n k i im)).growth (Q p)
        (g ctx ((contextSymbols S j (unknownDerivativeSlot n k i im)).demand (Q p) (hQ p)))| ≤ κb) ∧
      ∀ y ∈ itemLabels (contextSymbols S) Aₓ clean t (.symbol j i im), ∃ p, y ∈ (Q p).labels)
    (trialReply : X.MarkedMemberReplies frameCut old g (W := W)) :
    ∃ (H : RateThreshold m) (κ K p M K₀ p₀ : ℝ) (next : X.Index → Bool → Fin m → Tag),
      κ ≤ Nat.card (Source m q) * κb ∧ WindowAtlasPaid (contextSymbols S) Aₓ clean X t d H κ K p M K₀ p₀ next := by
  classical
  obtain ⟨Hf, K₀, p₀, M, next, commonF, K₀0, p₀0, follows, _raws, _backs, _steps, _backSteps, flat⟩ :=
    X.old_paid_of_marked_member refx wordsx trialReply
  have each : ∀ s : Source m q, ∃ (H : RateThreshold m) (κ K p : ℝ), |κ| ≤ κb ∧ CommonFar X.serving.actual H ∧ 0 ≤ K ∧ 0 < p ∧
      RawsPaid X.serving.actual X.old (packetAtlas (contextSymbols S) Aₓ s) (itemLabels (contextSymbols S) Aₓ clean t s) d H κ K p := by
    intro s
    cases s with
    | main => exact main
    | equation r =>
      obtain ⟨H, K, p, common, K0, p0, raws⟩ := X.equations_paid_of_marked_members atlas Qe refe wordse r trialReply
      exact ⟨H, _, K, p, boundE r, common, K0, p0, raws.mono (labelse r) le_rfl (fun _ _ h => h) le_rfl K0 le_rfl le_rfl⟩
    | symbol j i im =>
      obtain ⟨r, R', Q, hR, hQ, each', cover⟩ := tails j i im
      have paidP : ∀ p, ∃ (H : RateThreshold m) (K' p' : ℝ), CommonFar X.serving.actual H ∧ 0 ≤ K' ∧ 0 < p' ∧
          RawsPaid X.serving.actual X.old (packetAtlas (contextSymbols S) Aₓ (.symbol j i im)) (Q p).labels d H κb K' p' := by
        intro p
        obtain ⟨extension, guarded, pays, pays₀, side, words, bnd⟩ := each' p
        obtain ⟨nx, followsNx, read⟩ := X.symbols_paid_of_marked_member D core trialReply
        obtain ⟨H, K', p', common, K0, p0, raws, _steps⟩ :=
          read
            (contextSymbols S j (unknownDerivativeSlot n k i im))
            (retainedSymbols_sources S.context S.contextData j (unknownDerivativeSlot n k i im)).choose_spec.2.2
            (hR p) (hQ p) extension guarded pays pays₀ side words
        exact ⟨H, K', p', common, K0, p0, raws.mono subset_rfl le_rfl (fun _ _ h => h) ((le_abs_self _).trans bnd) K0 le_rfl le_rfl⟩
      choose Hs Ks ps commons Ks0 ps0 raws using paidP
      obtain ⟨H, common, ready⟩ := exists_common_threshold_of_finite X.serving.actual Hs commons
      obtain ⟨p₀, p₀0, hp₀⟩ := exists_pos_le_of_fin ps ps0
      have κb0 : 0 ≤ κb := by
        obtain ⟨_, κ₀, _, _, hκ₀, _⟩ := main
        exact (abs_nonneg κ₀).trans hκ₀
      refine ⟨H, κb, ∑ p, |Ks p|, p₀, (abs_of_nonneg κb0).le, common, Finset.sum_nonneg fun _ _ => abs_nonneg _, p₀0, ?_⟩
      exact RawsPaid.of_cover raws cover (fun p _ _ h => ready h p) (fun _ => le_rfl) Ks0
        (fun p => (le_abs_self _).trans (Finset.single_le_sum (f := fun p => |Ks p|) (fun _ _ => abs_nonneg _) (Finset.mem_univ p)))
        hp₀
  choose Hs κ K p bnd common K0 p0 paid using each
  obtain ⟨H, κ', K', p', -, bound, paid'⟩ := exists_window_atlasPaid X le eqItems Hs κ K p common K0 p0 paid commonF flat K₀0.le p₀0 follows
  exact ⟨H, κ', K', p', M, K₀, p₀, next, bound κb bnd, paid'⟩

/-- What an old answer pays for an atlas, from its main source, the equation members and the context member, at requests which contain
the labels read from some old items: smaller requests of the equation members, and tail requests of the owning derivative symbols of the
context whose demands the context member contains. The flat backgrounds and the next determinations come from a member.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127,280–313,356–402,795–855`. -/
theorem exists_atlasPaid_of_requests (A₀ : ListAnswers (V.restrict frameCut) old g) {a : A₀.Answer} (onU : A₀.On a univ)
    (X : WindowSheetService G V mark branch J ρ (A₀.working a).controls A (N + 1))
    {Aₓ : PacketAtlas Tag F (n + q) (Fin.append b u)} {clean : Bool} {t : Finset (OldItem m q)} {d : ℕ} (le : N ≤ d)
    (eqItems : ∀ r, OldItem.raw (.equation r) 0 ∈ t) {κb : ℝ}
    (main : ∃ (H : RateThreshold m) (κ K p : ℝ), |κ| ≤ κb ∧ CommonFar X.serving.actual H ∧ 0 ≤ K ∧ 0 < p ∧
      RawsPaid X.serving.actual X.old Aₓ (itemLabels (contextSymbols S) Aₓ clean t .main) d H κ K p)
    {x : Fin v} {Qx : PacketRequest m (n + q) k (Fin.append b u)} (refx : Qx.Refines ((A₀.working a).member x))
    (wordsx : ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ Qx.derivatives)
    {equation : Fin q → Fin v} (atlas : ∀ r, (old (equation r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (Qe : Fin q → PacketRequest m (n + q) k (Fin.append b u)) (refe : ∀ r, (Qe r).Refines ((A₀.working a).member (equation r)))
    (wordse : ∀ r, ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ (Qe r).derivatives)
    (labelse : ∀ r, itemLabels (contextSymbols S) Aₓ clean t (.equation r) ⊆ (Qe r).labels)
    (boundE : ∀ r, |g (equation r) (Qe r)| ≤ κb) {ctx : Fin v} (D : ProductRoom S.context) (core : (old ctx).core = D.core)
    (tails : ∀ (j : Fin m) (i : Fin q) (im : Bool), ∃ (r : ℕ) (R' Q : Fin r → PacketRequest m (n + q) k (Fin.append b u))
      (hR : ∀ p, TailRequest j (R' p)) (hQ : ∀ p, TailRequest j (Q p)), (∀ p, (Q p).GrowthExtension (R' p) ∧ TailUsesGuarded (R' p) ∧
      ((contextSymbols S j (unknownDerivativeSlot n k i im)).demand (R' p) (hR p)).Refines ((A₀.working a).member ctx) ∧
      ((contextSymbols S j (unknownDerivativeSlot n k i im)).demand (Q p) (hQ p)).Refines ((A₀.working a).member ctx) ∧
      (contextSymbols S j (unknownDerivativeSlot n k i im)).sideNeed (R' p)
        (g ctx ((contextSymbols S j (unknownDerivativeSlot n k i im)).demand (R' p) (hR p))) ≤ (R' p).minimumSideWeight ∧
      (∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ (Q p).derivatives) ∧
      |(contextSymbols S j (unknownDerivativeSlot n k i im)).growth (Q p)
        (g ctx ((contextSymbols S j (unknownDerivativeSlot n k i im)).demand (Q p) (hQ p)))| ≤ κb) ∧
      ∀ y ∈ itemLabels (contextSymbols S) Aₓ clean t (.symbol j i im), ∃ p, y ∈ (Q p).labels)
    (trialReply : A₀.RepliesOnTrials a X.serving.actual) :
    ∃ (H : RateThreshold m) (κ K p M K₀ p₀ : ℝ) (next : X.Index → Bool → Fin m → Tag),
      κ ≤ Nat.card (Source m q) * κb ∧ WindowAtlasPaid (contextSymbols S) Aₓ clean X t d H κ K p M K₀ p₀ next := by
  classical
  obtain ⟨Hf, K₀, p₀, M, next, commonF, K₀0, p₀0, follows, _raws, _backs, _steps, _backSteps, flat⟩ :=
    X.old_paid_of_trial_reply A₀ trialReply (fun _ : Fin 1 => x) (A₀.on_subset a univ _ (subset_univ _) onU) 0 refx wordsx
  have each : ∀ s : Source m q, ∃ (H : RateThreshold m) (κ K p : ℝ), |κ| ≤ κb ∧ CommonFar X.serving.actual H ∧ 0 ≤ K ∧ 0 < p ∧
      RawsPaid X.serving.actual X.old (packetAtlas (contextSymbols S) Aₓ s) (itemLabels (contextSymbols S) Aₓ clean t s) d H κ K p := by
    intro s
    cases s with
    | main => exact main
    | equation r =>
      obtain ⟨H, K, p, common, K0, p0, raws⟩ := X.equations_paid A₀ onU atlas Qe refe wordse r trialReply
      exact ⟨H, _, K, p, boundE r, common, K0, p0, raws.mono (labelse r) le_rfl (fun _ _ h => h) le_rfl K0 le_rfl le_rfl⟩
    | symbol j i im =>
      obtain ⟨r, R', Q, hR, hQ, each', cover⟩ := tails j i im
      have paidP : ∀ p, ∃ (H : RateThreshold m) (K' p' : ℝ), CommonFar X.serving.actual H ∧ 0 ≤ K' ∧ 0 < p' ∧
          RawsPaid X.serving.actual X.old (packetAtlas (contextSymbols S) Aₓ (.symbol j i im)) (Q p).labels d H κb K' p' := by
        intro p
        obtain ⟨extension, guarded, pays, pays₀, side, words, bnd⟩ := each' p
        obtain ⟨H, K', p', _next, common, K0, p0, _follows, raws, _steps⟩ :=
          X.symbol_paid A₀ (fun _ : Fin 1 => ctx) (A₀.on_subset a univ _ (subset_univ _) onU) 0 D core
            (contextSymbols S j (unknownDerivativeSlot n k i im))
            (retainedSymbols_sources S.context S.contextData j (unknownDerivativeSlot n k i im)).choose_spec.2.2
            (hR p) (hQ p) extension guarded pays pays₀ side words trialReply
        exact ⟨H, K', p', common, K0, p0, raws.mono subset_rfl le_rfl (fun _ _ h => h) ((le_abs_self _).trans bnd) K0 le_rfl le_rfl⟩
      choose Hs Ks ps commons Ks0 ps0 raws using paidP
      obtain ⟨H, common, ready⟩ := exists_common_threshold_of_finite X.serving.actual Hs commons
      obtain ⟨p₀, p₀0, hp₀⟩ := exists_pos_le_of_fin ps ps0
      have κb0 : 0 ≤ κb := by
        obtain ⟨_, κ₀, _, _, hκ₀, _⟩ := main
        exact (abs_nonneg κ₀).trans hκ₀
      refine ⟨H, κb, ∑ p, |Ks p|, p₀, (abs_of_nonneg κb0).le, common, Finset.sum_nonneg fun _ _ => abs_nonneg _, p₀0, ?_⟩
      exact RawsPaid.of_cover raws cover (fun p _ _ h => ready h p) (fun _ => le_rfl) Ks0
        (fun p => (le_abs_self _).trans (Finset.single_le_sum (f := fun p => |Ks p|) (fun _ _ => abs_nonneg _) (Finset.mem_univ p)))
        hp₀
  choose Hs κ K p bnd common K0 p0 paid using each
  obtain ⟨H, κ', K', p', -, bound, paid'⟩ := exists_window_atlasPaid X le eqItems Hs κ K p common K0 p0 paid commonF flat K₀0.le p₀0 follows
  exact ⟨H, κ', K', p', M, K₀, p₀, next, bound κb bnd, paid'⟩

end WindowSheetService

section Common

variable {symbols : OwningDerivativeSymbols S.context} {O : PacketRequest m (n + q) k (Fin.append b u)}

/-- What the old answer pays for an atlas is paid at larger constants, at a stronger threshold and with other next determinations
which follow the trials. -/
theorem WindowAtlasPaid.weaken {A₀ : PacketAtlas Tag F (n + q) (Fin.append b u)} {clean : Bool} {X : WindowSheetService G V mark branch J ρ O A (N + 1)}
    {t : Finset (OldItem m q)} {d : ℕ} {H H' : RateThreshold m} {κ K p M K₀ p₀ κ' K' p' M' K₀' p₀' : ℝ}
    {next next' : X.Index → Bool → Fin m → Tag} (h : WindowAtlasPaid symbols A₀ clean X t d H κ K p M K₀ p₀ next)
    (common : CommonFar X.serving.actual H')
    (weaker : ∀ i x, H'.Ready (X.serving.actual.test i).path x → H.Ready (X.serving.actual.test i).path x)
    (hκ : κ ≤ κ') (hK : K ≤ K') (p0 : 0 < p') (hp : p' ≤ p) (hM : M ≤ M') (hK₀ : K₀ ≤ K₀') (p₀0 : 0 < p₀') (hp₀ : p₀' ≤ p₀)
    (follows : ∀ a sign (j : Fin m) (h : j.val + 1 < m), next' a sign j = X.old a sign ⟨j.val + 1, h⟩) :
    WindowAtlasPaid symbols A₀ clean X t d H' κ' K' p' M' K₀' p₀' next' where
  le := h.le
  κ0 := h.κ0.trans hκ
  K0 := h.K0.trans_le hK
  p0 := p0
  paid := fun a => (h.paid a).mono subset_rfl le_rfl weaker hκ h.K0.le hK hp
  common := common
  equations := h.equations
  flat := fun l => FlatPaid.mono (h.flat l) le_rfl weaker hM h.K₀0 hK₀ hp₀
  K₀0 := h.K₀0.trans hK₀
  p₀0 := p₀0
  follows := follows

/-- Combine a finite family of atlas payments at the specified common raw
and flat defect floors. Source: `03-separation.tex:115–205`; `04-calculus.tex:59–71,95–127`. -/
theorem exists_common_window_atlasPaid_at_floors {α : Type} [Finite α]
    (X : WindowSheetService G V mark branch J ρ O A (N + 1)) {t : Finset (OldItem m q)}
    {d : ℕ} (atlas : α → PacketAtlas Tag F (n + q) (Fin.append b u)) (cleans : α → Bool) {κb : ℝ}
    {floor flatFloor : ℝ} (positive : 0 < floor) (flatPositive : 0 < flatFloor)
    (paid : ∀ s, ∃ (H : RateThreshold m) (κ K p M K₀ p₀ : ℝ) (next : X.Index → Bool → Fin m → Tag),
      |κ| ≤ κb ∧ floor ≤ p ∧ flatFloor ≤ p₀ ∧ WindowAtlasPaid symbols (atlas s) (cleans s) X t d H κ K p M K₀ p₀ next)
    {next : X.Index → Bool → Fin m → Tag} (follows : ∀ a sign (j : Fin m) (h : j.val + 1 < m), next a sign j = X.old a sign ⟨j.val + 1, h⟩) :
    ∃ (H : RateThreshold m) (κ K M K₀ : ℝ), κ ≤ Nat.card α * κb ∧
      ∀ s, WindowAtlasPaid symbols (atlas s) (cleans s) X t d H κ K floor M K₀ flatFloor next := by
  classical
  haveI := Fintype.ofFinite α
  choose Hs κ K p M K₀ p₀ nx bnd rawLe flatLe h using paid
  obtain ⟨H, common, ready⟩ := exists_common_threshold_of_finite X.serving.actual Hs (fun s => (h s).common)
  have sum (f : α → ℝ) (s : α) : f s ≤ ∑ s, |f s| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun s => |f s|) (fun s _ => abs_nonneg _) (Finset.mem_univ s))
  have bound : ∑ s, |κ s| ≤ Nat.card α * κb := by
    refine (Finset.sum_le_sum fun s _ => bnd s).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  exact ⟨H, ∑ s, |κ s|, ∑ s, |K s|, ∑ s, |M s|, ∑ s, |K₀ s|, bound,
    fun s => (h s).weaken common (fun i x r => ready r s) (sum κ s) (sum K s) positive (rawLe s)
      (sum M s) (sum K₀ s) flatPositive (flatLe s) follows⟩

/-- What the old answer pays for finitely many atlases is paid at one threshold, one set of constants and common next determinations.
Source: `03-separation.tex:115–205`; `04-calculus.tex:59–71,95–127`. -/
theorem exists_common_window_atlasPaid {α : Type} [Finite α] (X : WindowSheetService G V mark branch J ρ O A (N + 1)) {t : Finset (OldItem m q)}
    {d : ℕ} (atlas : α → PacketAtlas Tag F (n + q) (Fin.append b u)) (cleans : α → Bool) {κb : ℝ}
    (paid : ∀ s, ∃ (H : RateThreshold m) (κ K p M K₀ p₀ : ℝ) (next : X.Index → Bool → Fin m → Tag),
      |κ| ≤ κb ∧ WindowAtlasPaid symbols (atlas s) (cleans s) X t d H κ K p M K₀ p₀ next)
    {next : X.Index → Bool → Fin m → Tag} (follows : ∀ a sign (j : Fin m) (h : j.val + 1 < m), next a sign j = X.old a sign ⟨j.val + 1, h⟩) :
    ∃ (H : RateThreshold m) (κ K p M K₀ p₀ : ℝ), κ ≤ Nat.card α * κb ∧ ∀ s, WindowAtlasPaid symbols (atlas s) (cleans s) X t d H κ K p M K₀ p₀ next := by
  choose H κ K p M K₀ p₀ nx bound estimates using paid
  obtain ⟨floor, positive, floor_le⟩ := exists_positive_floor p (fun s => (estimates s).p0)
  obtain ⟨flatFloor, flatPositive, flat_le⟩ := exists_positive_floor p₀ (fun s => (estimates s).p₀0)
  obtain ⟨H', κ', K', M', K₀', bound', estimates'⟩ :=
    exists_common_window_atlasPaid_at_floors X atlas cleans positive flatPositive
      (fun s => ⟨H s, κ s, K s, p s, M s, K₀ s, p₀ s, nx s, bound s, floor_le s, flat_le s, estimates s⟩) follows
  exact ⟨H', κ', K', floor, M', K₀', flatFloor, bound', estimates'⟩

end Common

#print axioms WindowSheetService.main_paid
#print axioms WindowSheetService.background_paid
#print axioms WindowSheetService.exists_atlasPaid_of_requests
#print axioms exists_common_window_atlasPaid
#print axioms WindowSheetService.main_paid_of_marked_members
#print axioms WindowSheetService.background_paid_of_marked_members
#print axioms WindowSheetService.equations_paid_of_marked_members
#print axioms WindowSheetService.exists_atlasPaid_of_requests_of_marked_members
#print axioms exists_common_window_atlasPaid_at_floors
#print axioms exists_common_window_atlasPaid

end Hilbert16.CleanRoom.Series
