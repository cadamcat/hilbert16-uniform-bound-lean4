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
import Hilbert16.CleanRoom.Calculus.AtlasReads
import Hilbert16.CleanRoom.Calculus.MemberReads
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.OldAtlasPayments
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.SelectedListTrialReply
import Hilbert16.CleanRoom.Calculus.SheetPlaceReads
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedMemberAtlas
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowAtlasReads
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowOldAnswerReads
import Hilbert16.CleanRoom.Calculus.WindowOldAtlasPayments
import Hilbert16.CleanRoom.Calculus.WindowSheetMarks
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.Retest.PrefixSupport
/-! # What an old answer pays for the atlases of one member

An old answer pays on the trials through the sheets the raw functions of the atlas of one member and of each of its backgrounds at the
labels which some old items read: the main source at the old member of the same index, the backgrounds by the uses of their bands at
it, the equations at their members and the owning symbols at the context member, all with one threshold and one set of constants.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–158,223–241,280–313,356–402,795–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open Hilbert16.Retest (FlagExponent)
open Hilbert16.OrdinaryPacketPackages (ProductRoom)

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {c : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b c ι} {N : ℕ}
  {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko} {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}

namespace WindowSheetService

open SheetService (memberAtlas memberClean)

/-- What an old answer pays for the atlas of one member and for those of its backgrounds, with one threshold, one set of constants and
the next determinations of the trials. The old member of the same index holds the labels of the main source and the uses of the bands
of the backgrounds, the equation members the labels of the equations, and the context member the demands of tail requests which hold
the labels of the owning symbols. The read uses the growth constants of the
specified smaller requests. Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–158,223–241,280–313,356–402,795–855`. -/
theorem exists_member_atlasPaid_of_marked_members
    {W : ListRequest m (n + q) k v (Fin.append b u)}
    (X : WindowSheetService G V mark branch J ρ W.controls A (N + 1))
    {C : PacketCore Tag F (n + q) (Fin.append b u)} {clean : Bool} {x : Fin v} (core : (old x).core = C)
    (backAtlas : ∀ l, C.backgroundAtlas l = S.context.backgroundAtlas l) {t : Finset (OldItem m q)} {d : ℕ} (le : N ≤ d)
    (eqItems : ∀ r, OldItem.raw (.equation r) 0 ∈ t) {κb : ℝ}
    {Qx : PacketRequest m (n + q) k (Fin.append b u)} (refx : Qx.Refines (W.member x))
    (boundx : |g x Qx| ≤ κb)
    (wordsx : ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ Qx.derivatives)
    (mainLabels : itemLabels (contextSymbols S) C.toPacketAtlas clean t .main ⊆ Qx.labels)
    (backUses : ∀ l sign (j : Fin m) (α : Space j.val),
      (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ itemLabels (contextSymbols S) (C.backgroundAtlas l) true t .main →
        bandUse l sign j α ∈ Qx.domainUses)
    {equation : Fin q → Fin v} (atlas : ∀ r, (old (equation r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (Qe : Fin q → PacketRequest m (n + q) k (Fin.append b u)) (refe : ∀ r, (Qe r).Refines (W.member (equation r)))
    (wordse : ∀ r, ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ (Qe r).derivatives)
    (labelse : ∀ s r, itemLabels (contextSymbols S) (memberAtlas C s) (memberClean clean s) t (.equation r) ⊆ (Qe r).labels)
    (boundE : ∀ r, |g (equation r) (Qe r)| ≤ κb) {ctx : Fin v} (D : ProductRoom S.context) (ctxCore : (old ctx).core = D.core)
    (tails : ∀ s (j : Fin m) (i : Fin q) (im : Bool), ∃ (r : ℕ) (R' Q : Fin r → PacketRequest m (n + q) k (Fin.append b u))
      (hR : ∀ p, TailRequest j (R' p)) (hQ : ∀ p, TailRequest j (Q p)), (∀ p, (Q p).GrowthExtension (R' p) ∧ TailUsesGuarded (R' p) ∧
      ((contextSymbols S j (unknownDerivativeSlot n k i im)).demand (R' p) (hR p)).Refines (W.member ctx) ∧
      ((contextSymbols S j (unknownDerivativeSlot n k i im)).demand (Q p) (hQ p)).Refines (W.member ctx) ∧
      (contextSymbols S j (unknownDerivativeSlot n k i im)).sideNeed (R' p)
        (g ctx ((contextSymbols S j (unknownDerivativeSlot n k i im)).demand (R' p) (hR p))) ≤ (R' p).minimumSideWeight ∧
      (∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ (Q p).derivatives) ∧
      |(contextSymbols S j (unknownDerivativeSlot n k i im)).growth (Q p)
        (g ctx ((contextSymbols S j (unknownDerivativeSlot n k i im)).demand (Q p) (hQ p)))| ≤ κb) ∧
      ∀ y ∈ itemLabels (contextSymbols S) (memberAtlas C s) (memberClean clean s) t (.symbol j i im), ∃ p, y ∈ (Q p).labels)
    (trialReply : X.MarkedMemberReplies frameCut old g (W := W)) :
    ∃ (H : RateThreshold m) (κ K p M K₀ p₀ : ℝ) (next : X.Index → Bool → Fin m → Tag),
      κ ≤ Nat.card (Option (Fin m)) * (Nat.card (Source m q) * κb) ∧
      ∀ s, WindowAtlasPaid (contextSymbols S) (memberAtlas C s) (memberClean clean s) X t d H κ K p M K₀ p₀ next := by
  classical
  obtain ⟨_, _, _, _, next, _, _, _, follows, _⟩ :=
    X.old_paid_of_marked_member refx wordsx trialReply
  have each (s : Option (Fin m)) : ∃ (H : RateThreshold m) (κ K p M K₀ p₀ : ℝ) (next : X.Index → Bool → Fin m → Tag),
      |κ| ≤ Nat.card (Source m q) * κb ∧
        WindowAtlasPaid (contextSymbols S) (memberAtlas C s) (memberClean clean s) X t d H κ K p M K₀ p₀ next := by
    have rest := fun (main : ∃ (H : RateThreshold m) (κ K p : ℝ), |κ| ≤ κb ∧ CommonFar X.serving.actual H ∧ 0 ≤ K ∧ 0 < p ∧
        RawsPaid X.serving.actual X.old (memberAtlas C s)
          (itemLabels (contextSymbols S) (memberAtlas C s) (memberClean clean s) t .main) d H κ K p) =>
      X.exists_atlasPaid_of_requests_of_marked_members le eqItems main refx wordsx atlas Qe refe wordse (labelse s) boundE D ctxCore (tails s) trialReply
    obtain ⟨H, κ, K, p, M, K₀, p₀, nx, hκ, paid⟩ := rest (by
      cases s with
      | none =>
        obtain ⟨H, K, p, common, K0, p0, raws⟩ := X.main_paid_of_marked_members refx wordsx subset_rfl trialReply
        rw [core] at raws
        exact ⟨H, _, K, p, boundx, common, K0, p0, raws.mono mainLabels le_rfl (fun _ _ h => h) le_rfl K0 le_rfl le_rfl⟩
      | some l =>
        obtain ⟨H, K, p, common, K0, p0, raws⟩ := X.background_paid_of_marked_members refx wordsx l (backUses l) trialReply
        rw [← backAtlas l] at raws
        exact ⟨H, _, K, p, boundx, common, K0, p0, raws⟩)
    exact ⟨H, κ, K, p, M, K₀, p₀, nx, (abs_of_nonneg paid.κ0).trans_le hκ, paid⟩
  obtain ⟨H, κ, K, p, M, K₀, p₀, bound, paid⟩ :=
    exists_common_window_atlasPaid X (fun s => memberAtlas C s) (fun s => memberClean clean s) each follows
  exact ⟨H, κ, K, p, M, K₀, p₀, next, bound, paid⟩

/-- What an old answer pays for the atlas of one member and for those of its backgrounds, with one threshold, one set of constants and
the next determinations of the trials. The old member of the same index holds the labels of the main source and the uses of the bands
of the backgrounds, the equation members the labels of the equations, and the context member the demands of tail requests which hold
the labels of the owning symbols. The read uses the growth constants of the
specified smaller requests. Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–158,223–241,280–313,356–402,795–855`. -/
theorem exists_member_atlasPaid (A₀ : ListAnswers (V.restrict frameCut) old g) {a : A₀.Answer} (onU : A₀.On a univ)
    (X : WindowSheetService G V mark branch J ρ (A₀.working a).controls A (N + 1))
    {C : PacketCore Tag F (n + q) (Fin.append b u)} {clean : Bool} {x : Fin v} (core : (old x).core = C)
    (backAtlas : ∀ l, C.backgroundAtlas l = S.context.backgroundAtlas l) {t : Finset (OldItem m q)} {d : ℕ} (le : N ≤ d)
    (eqItems : ∀ r, OldItem.raw (.equation r) 0 ∈ t) {κb : ℝ}
    {Qx : PacketRequest m (n + q) k (Fin.append b u)} (refx : Qx.Refines ((A₀.working a).member x))
    (boundx : |g x Qx| ≤ κb)
    (wordsx : ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ Qx.derivatives)
    (mainLabels : itemLabels (contextSymbols S) C.toPacketAtlas clean t .main ⊆ Qx.labels)
    (backUses : ∀ l sign (j : Fin m) (α : Space j.val),
      (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ itemLabels (contextSymbols S) (C.backgroundAtlas l) true t .main →
        bandUse l sign j α ∈ Qx.domainUses)
    {equation : Fin q → Fin v} (atlas : ∀ r, (old (equation r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (Qe : Fin q → PacketRequest m (n + q) k (Fin.append b u)) (refe : ∀ r, (Qe r).Refines ((A₀.working a).member (equation r)))
    (wordse : ∀ r, ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ (Qe r).derivatives)
    (labelse : ∀ s r, itemLabels (contextSymbols S) (memberAtlas C s) (memberClean clean s) t (.equation r) ⊆ (Qe r).labels)
    (boundE : ∀ r, |g (equation r) (Qe r)| ≤ κb) {ctx : Fin v} (D : ProductRoom S.context) (ctxCore : (old ctx).core = D.core)
    (tails : ∀ s (j : Fin m) (i : Fin q) (im : Bool), ∃ (r : ℕ) (R' Q : Fin r → PacketRequest m (n + q) k (Fin.append b u))
      (hR : ∀ p, TailRequest j (R' p)) (hQ : ∀ p, TailRequest j (Q p)), (∀ p, (Q p).GrowthExtension (R' p) ∧ TailUsesGuarded (R' p) ∧
      ((contextSymbols S j (unknownDerivativeSlot n k i im)).demand (R' p) (hR p)).Refines ((A₀.working a).member ctx) ∧
      ((contextSymbols S j (unknownDerivativeSlot n k i im)).demand (Q p) (hQ p)).Refines ((A₀.working a).member ctx) ∧
      (contextSymbols S j (unknownDerivativeSlot n k i im)).sideNeed (R' p)
        (g ctx ((contextSymbols S j (unknownDerivativeSlot n k i im)).demand (R' p) (hR p))) ≤ (R' p).minimumSideWeight ∧
      (∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ (Q p).derivatives) ∧
      |(contextSymbols S j (unknownDerivativeSlot n k i im)).growth (Q p)
        (g ctx ((contextSymbols S j (unknownDerivativeSlot n k i im)).demand (Q p) (hQ p)))| ≤ κb) ∧
      ∀ y ∈ itemLabels (contextSymbols S) (memberAtlas C s) (memberClean clean s) t (.symbol j i im), ∃ p, y ∈ (Q p).labels)
    (trialReply : A₀.RepliesOnTrials a X.serving.actual) :
    ∃ (H : RateThreshold m) (κ K p M K₀ p₀ : ℝ) (next : X.Index → Bool → Fin m → Tag),
      κ ≤ Nat.card (Option (Fin m)) * (Nat.card (Source m q) * κb) ∧
      ∀ s, WindowAtlasPaid (contextSymbols S) (memberAtlas C s) (memberClean clean s) X t d H κ K p M K₀ p₀ next := by
  classical
  obtain ⟨_, _, _, _, next, _, _, _, follows, _⟩ :=
    X.old_paid_of_trial_reply A₀ trialReply (fun _ : Fin 1 => x) (A₀.on_subset a univ _ (subset_univ _) onU) 0 refx wordsx
  have each (s : Option (Fin m)) : ∃ (H : RateThreshold m) (κ K p M K₀ p₀ : ℝ) (next : X.Index → Bool → Fin m → Tag),
      |κ| ≤ Nat.card (Source m q) * κb ∧
        WindowAtlasPaid (contextSymbols S) (memberAtlas C s) (memberClean clean s) X t d H κ K p M K₀ p₀ next := by
    have rest := fun (main : ∃ (H : RateThreshold m) (κ K p : ℝ), |κ| ≤ κb ∧ CommonFar X.serving.actual H ∧ 0 ≤ K ∧ 0 < p ∧
        RawsPaid X.serving.actual X.old (memberAtlas C s)
          (itemLabels (contextSymbols S) (memberAtlas C s) (memberClean clean s) t .main) d H κ K p) =>
      X.exists_atlasPaid_of_requests A₀ onU le eqItems main refx wordsx atlas Qe refe wordse (labelse s) boundE D ctxCore (tails s) trialReply
    obtain ⟨H, κ, K, p, M, K₀, p₀, nx, hκ, paid⟩ := rest (by
      cases s with
      | none =>
        obtain ⟨H, K, p, common, K0, p0, raws⟩ := X.main_paid A₀ onU refx wordsx subset_rfl trialReply
        rw [core] at raws
        exact ⟨H, _, K, p, boundx, common, K0, p0, raws.mono mainLabels le_rfl (fun _ _ h => h) le_rfl K0 le_rfl le_rfl⟩
      | some l =>
        obtain ⟨H, K, p, common, K0, p0, raws⟩ := X.background_paid A₀ onU refx wordsx l (backUses l) trialReply
        rw [← backAtlas l] at raws
        exact ⟨H, _, K, p, boundx, common, K0, p0, raws⟩)
    exact ⟨H, κ, K, p, M, K₀, p₀, nx, (abs_of_nonneg paid.κ0).trans_le hκ, paid⟩
  obtain ⟨H, κ, K, p, M, K₀, p₀, bound, paid⟩ :=
    exists_common_window_atlasPaid X (fun s => memberAtlas C s) (fun s => memberClean clean s) each follows
  exact ⟨H, κ, K, p, M, K₀, p₀, next, bound, paid⟩

end WindowSheetService

#print axioms WindowSheetService.exists_member_atlasPaid
#print axioms WindowSheetService.exists_member_atlasPaid_of_marked_members

end Hilbert16.CleanRoom.Series
