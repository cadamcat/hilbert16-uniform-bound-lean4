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
import Hilbert16.CleanRoom.Calculus.OldAnswerReads
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.PreparedTrialSourceFloor
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.SheetPlaceReads
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SourcePayments
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowAtlasPayments
import Hilbert16.CleanRoom.Calculus.WindowAtlasReads
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowMarkedFloorReads
import Hilbert16.CleanRoom.Calculus.WindowOldAtlasPayments
import Hilbert16.CleanRoom.Calculus.WindowSheetMarks
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.Calculus.WindowSolvedSymbolFloor
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.SymbolTransport
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.Retest.PrefixSupport
/-! # The finite atlas of a marked member at its announced source floor -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.OrdinaryPacketPackages (ProductRoom)
open SheetService (memberAtlas memberClean)

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {c : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b c ι} {N : ℕ}
  {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko}
  {old : Fin v → FrameAtom Ko} {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}

/-- The marked old reply pays the member atlas and each background
atlas at the square of the supplied source floor times the common symbol
factor. The flat prefixes use the square of the original floor.
Source: `04-calculus.tex:42–77,95–158,280–306,356–432,795–855`. -/
theorem WindowSheetService.exists_member_atlasPaid_of_marked_members_atFloor
    {W : ListRequest m (n + q) k v (Fin.append b u)}
    (X : WindowSheetService G V mark branch J ρ W.controls A (N + 1))
    {C : PacketCore Tag F (n + q) (Fin.append b u)} {clean : Bool} {x : Fin v} (core : (old x).core = C)
    (backAtlas : ∀ l, C.backgroundAtlas l = S.context.backgroundAtlas l)
    {t : Finset (OldItem m q)} {d : ℕ} (le : N ≤ d) (eqItems : ∀ r, OldItem.raw (.equation r) 0 ∈ t) {κb : ℝ}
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
    {r : ℕ} (model : Fin m → Fin q → Bool → Fin r → PacketRequest m (n + q) k (Fin.append b u))
    {factor floor : ℝ} (factorPositive : 0 < factor) (factorLe : factor ≤ 1) (floorPositive : 0 < floor)
    (factorPays : ContextSymbolFactorAt S model factor)
    (tails : ∀ (j : Fin m) (i : Fin q) (im : Bool), ∃ (R' Q : Fin r → PacketRequest m (n + q) k (Fin.append b u))
      (hR : ∀ p, TailRequest j (R' p)) (hQ : ∀ p, TailRequest j (Q p)),
      (∀ p, (model j i im p).SameBeforeCeiling (R' p) ∧ (Q p).GrowthExtension (R' p) ∧ TailUsesGuarded (R' p) ∧
        ((contextSymbols S j (unknownDerivativeSlot n k i im)).demand (R' p) (hR p)).Refines (W.member ctx) ∧
        ((contextSymbols S j (unknownDerivativeSlot n k i im)).demand (Q p) (hQ p)).Refines (W.member ctx) ∧
        (contextSymbols S j (unknownDerivativeSlot n k i im)).sideNeed (R' p)
          (g ctx ((contextSymbols S j (unknownDerivativeSlot n k i im)).demand (R' p) (hR p))) ≤ (R' p).minimumSideWeight ∧
        (∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ (Q p).derivatives) ∧
        |(contextSymbols S j (unknownDerivativeSlot n k i im)).growth (Q p)
          (g ctx ((contextSymbols S j (unknownDerivativeSlot n k i im)).demand (Q p) (hQ p)))| ≤ κb) ∧
      ∀ s y, y ∈ itemLabels (contextSymbols S) (memberAtlas C s) (memberClean clean s) t (.symbol j i im) →
        ∃ p, y ∈ (Q p).labels)
    (reply : X.MarkedMemberRepliesAtFloor frameCut old g (W := W) floor) :
    ∃ (H : RateThreshold m) (κ K M K₀ : ℝ) (next : X.Index → Bool → Fin m → Tag),
      κ ≤ Nat.card (Option (Fin m)) * (Nat.card (Source m q) * κb) ∧
      ∀ s, WindowAtlasPaid (contextSymbols S) (memberAtlas C s) (memberClean clean s) X t d H κ K
        ((factor * floor) * (factor * floor)) M K₀ (floor * floor) next := by
  classical
  let rawFloor := (factor * floor) * (factor * floor)
  have rawPositive : 0 < rawFloor := mul_pos (mul_pos factorPositive floorPositive) (mul_pos factorPositive floorPositive)
  have flatPositive : 0 < floor * floor := mul_pos floorPositive floorPositive
  have productLe : factor * floor ≤ floor := (mul_le_mul_of_nonneg_right factorLe floorPositive.le).trans_eq (one_mul _)
  have rawLe : rawFloor ≤ floor * floor :=
    mul_le_mul productLe productLe (mul_nonneg factorPositive.le floorPositive.le) floorPositive.le
  have κb0 : 0 ≤ κb := (abs_nonneg _).trans boundx
  obtain ⟨Hf, K₀, M, next, commonF, K₀0, follows, main, backgrounds, _, _, flat⟩ :=
    X.old_paid_of_marked_member_atFloor reply floorPositive refx wordsx
  have symbolPaid (j : Fin m) (i : Fin q) (im : Bool) :
      ∃ (H : RateThreshold m) (K : ℝ), CommonFar X.serving.actual H ∧ 0 ≤ K ∧
        ∀ s, RawsPaid X.serving.actual X.old (packetAtlas (contextSymbols S) (memberAtlas C s) (.symbol j i im))
          (itemLabels (contextSymbols S) (memberAtlas C s) (memberClean clean s) t (.symbol j i im)) d H κb K rawFloor := by
    obtain ⟨R', Q, hR, hQ, each, cover⟩ := tails j i im
    obtain ⟨theta, sources, stable, factorBound⟩ := factorPays j i im
    let sym := contextSymbols S j (unknownDerivativeSlot n k i im)
    have paid (p : Fin r) : ∃ (H : RateThreshold m) (K : ℝ), CommonFar X.serving.actual H ∧ 0 ≤ K ∧
        RawsPaid X.serving.actual X.old sym.atlas (Q p).labels d H κb K rawFloor := by
      obtain ⟨same, extension, guarded, pays, pays₀, side, words, growthLe⟩ := each p
      obtain ⟨H, K, _, common, K0, _, raws, _⟩ :=
        X.symbol_paid_of_marked_member_atFloor reply floorPositive D ctxCore sym stable sources
          same factorPositive (factorBound p) (hR p) (hQ p) extension guarded pays pays₀ side words
      exact ⟨H, K, common, K0, raws.mono subset_rfl le_rfl (fun _ _ h => h) ((le_abs_self _).trans growthLe) K0 le_rfl le_rfl⟩
    choose Hs Ks common K0 raws using paid
    obtain ⟨H, commonH, ready⟩ := exists_common_threshold_of_finite X.serving.actual Hs common
    refine ⟨H, ∑ p, |Ks p|, commonH, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun s => ?_⟩
    exact RawsPaid.of_cover raws (cover s) (fun p _ _ h => ready h p) (fun _ => le_rfl) K0
      (fun p => (le_abs_self _).trans (Finset.single_le_sum (f := fun p => |Ks p|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ p))) (fun _ => le_rfl)
  have sourcePaid (s : Option (Fin m)) (a : Source m q) :
      ∃ (H : RateThreshold m) (κ K : ℝ), |κ| ≤ κb ∧ CommonFar X.serving.actual H ∧ 0 ≤ K ∧
        RawsPaid X.serving.actual X.old (packetAtlas (contextSymbols S) (memberAtlas C s) a)
          (itemLabels (contextSymbols S) (memberAtlas C s) (memberClean clean s) t a) d H κ K rawFloor := by
    cases a with
    | main =>
      refine ⟨Hf, g x Qx, K₀, boundx, commonF, K₀0.le, ?_⟩
      cases s with
      | none =>
        rw [core] at main
        exact main.mono mainLabels le_rfl (fun _ _ h => h) le_rfl K₀0.le le_rfl rawLe
      | some l =>
        have raws := backgrounds l _ (backUses l)
        rw [← backAtlas l] at raws
        exact raws.mono subset_rfl le_rfl (fun _ _ h => h) le_rfl K₀0.le le_rfl rawLe
    | equation r =>
      obtain ⟨H, K, _, _, common, K0, _, raws, _⟩ :=
        X.old_paid_of_marked_member_atFloor reply floorPositive (refe r) (wordse r)
      rw [atlas r] at raws
      exact ⟨H, _, K, boundE r, common, K0.le,
        raws.mono (labelse s r) le_rfl (fun _ _ h => h) le_rfl K0.le le_rfl rawLe⟩
    | symbol j i im =>
      obtain ⟨H, K, common, K0, raw⟩ := symbolPaid j i im
      exact ⟨H, κb, K, (abs_of_nonneg κb0).le, common, K0, raw s⟩
  obtain ⟨H, κ, K, M', K₀', bound, paid⟩ := exists_common_window_atlasPaid_at_floors X
    (memberAtlas C) (memberClean clean) rawPositive flatPositive (κb := Nat.card (Source m q) * κb) (fun s => by
      choose Hs κ K bound common K0 raws using sourcePaid s
      obtain ⟨H, κ', K', _, bound', paid⟩ := exists_window_atlasPaid_at_floor X le eqItems Hs κ K (fun _ => rawFloor)
        common K0 rawPositive (fun _ => le_rfl) raws commonF flat K₀0.le flatPositive follows
      exact ⟨H, κ', K', rawFloor, M, K₀, floor * floor, next, (abs_of_nonneg paid.κ0).trans_le (bound' κb bound),
        le_rfl, le_rfl, paid⟩) follows
  exact ⟨H, κ, K, M', K₀', next, bound, paid⟩

#print axioms WindowSheetService.exists_member_atlasPaid_of_marked_members_atFloor

end Hilbert16.CleanRoom.Series
