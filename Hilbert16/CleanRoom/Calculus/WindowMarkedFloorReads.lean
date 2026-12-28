import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.MemberReads
import Hilbert16.CleanRoom.Calculus.OldAnswerReads
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.PreparedTrialSourceFloor
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.SolvedColumnTails
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowSheetMarks
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.SymbolTransport
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
/-! # Raw and symbol estimates at the source floor of a marked trial -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth Hilbert16.IndependentDerivatives
open Hilbert16.OrdinaryPacketPackages (ProductRoom)

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {room : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch room.problem}
  {G : LiftedImplicitGraph S room branch} {V : ServedChart S.context}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {column : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {c : PacketRequest m n k b}
  {ι : Type} {A : ControlledPacketTests F b c ι} {N : ℕ}
  {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko}
  {old : Fin v → FrameAtom Ko} {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  {W : ListRequest m (n + q) k v (Fin.append b u)}
  {X : WindowSheetService G V mark column J ρ W.controls A N} {floor : ℝ}

/-- Read the old raw, background and flat estimates at the square of the
announced floor. The transitions use the original marks and truncations.
Source: `04-calculus.tex:42–77,95–158,280–306,795–855`. -/
theorem WindowSheetService.old_paid_of_marked_member_atFloor
    (reply : X.MarkedMemberRepliesAtFloor frameCut old g (W := W) floor) (positive : 0 < floor)
    {x : Fin v} {Q : PacketRequest m (n + q) k (Fin.append b u)} (refines : Q.Refines (W.member x)) {d : ℕ}
    (words : ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ Q.derivatives) :
    ∃ (H : RateThreshold m) (K M : ℝ) (next : X.Index → Bool → Fin m → Tag),
      CommonFar X.serving.actual H ∧ 0 < K ∧
      (∀ i sign (j : Fin m) (h : j.val + 1 < m), next i sign j = X.old i sign ⟨j.val + 1, h⟩) ∧
      RawsPaid X.serving.actual X.old (old x).core.toPacketAtlas Q.labels d H (g x Q) K (floor * floor) ∧
      (∀ l (Y : Finset (Bool × PacketLabel m)),
        (∀ sign (j : Fin m) (α : Space j.val),
          (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ Y → bandUse l sign j α ∈ Q.domainUses) →
        RawsPaid X.serving.actual X.old (S.context.backgroundAtlas l) Y d H (g x Q) K (floor * floor)) ∧
      StepsPaid X.serving.actual X.old next (fun sign j => S.context.logarithm sign j j) (old x).core.toPacketAtlas
        false (W.member x).transitions d H K ∧
      (∀ l (Z : List (TransitionRequest m)), (∀ t ∈ Z, t ∈ (W.member x).transitions) →
        (∀ t ∈ Z, t.prefixValues ≠ 0 → bandUse l t.sign t.band t.prefixValues ∈ (W.member x).domainUses) →
        StepsPaid X.serving.actual X.old next (fun sign j => S.context.logarithm sign j j)
          (S.context.backgroundAtlas l) false Z d H K) ∧
      ∀ l, FlatPaid X.serving.actual X.old (S.context.backgroundAtlas l) d H M K (floor * floor) := by
  obtain ⟨_, _, estimates, paid, lifts, _, _, _, growth, _⟩ := reply x
  obtain ⟨H, K, M, next, common, K0, follows, raws, backs, steps, backSteps, flat⟩ :=
    estimates.member_paid_at_sourceFloor (G := fun _ => g x) X.serving.threshold_rateGap 0
      (mark := X.old) (fun i => (lifts 0 i).trans (X.serving.lifts i)) positive paid refines
      (growth 0 Q refines) words
  rw [frameCut.backgroundAtlas] at backs flat
  rw [frameCut.logarithm] at steps
  rw [frameCut.backgroundAtlas, frameCut.logarithm] at backSteps
  exact ⟨H, K, M, next, common, K0, follows, raws, backs, steps, backSteps, flat⟩

/-- The context's owning symbol reads the same marked trial estimates
with the factor of its pre-ceiling request class.
Source: `04-calculus.tex:42–77,356–432,795–855`. -/
theorem WindowSheetService.symbol_paid_of_marked_member_atFloor
    (reply : X.MarkedMemberRepliesAtFloor frameCut old g (W := W) floor) (positive : 0 < floor)
    {x : Fin v} (D : ProductRoom S.context) (core : (old x).core = D.core)
    {p : Fin m} {slot : ComplexDerivativeSlot ((n + q) + k)} (T : OwningDerivativeSymbol S.context p slot)
    (stable : SymbolBackstepStable T)
    {theta : PacketRequest m (n + q) k (Fin.append b u) → ℝ} (sources : OwningSymbolFactorTransport T theta)
    {model R Q : PacketRequest m (n + q) k (Fin.append b u)} (sameClass : model.SameBeforeCeiling R)
    {factor : ℝ} (factorPositive : 0 < factor)
    (factorBound : ∀ X, model.SameBeforeCeiling X → factor ≤ theta X)
    (hR : TailRequest p R) (hQ : TailRequest p Q) (extension : Q.GrowthExtension R) (guarded : TailUsesGuarded R)
    (pays : (T.demand R hR).Refines (W.member x)) (pays₀ : (T.demand Q hQ).Refines (W.member x))
    (side : T.sideNeed R (g x (T.demand R hR)) ≤ R.minimumSideWeight)
    {d : ℕ} (words : ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ Q.derivatives) :
    ∃ (H : RateThreshold m) (K' : ℝ) (next : X.Index → Bool → Fin m → Tag),
      CommonFar X.serving.actual H ∧ 0 ≤ K' ∧
      (∀ i sign (j : Fin m) (h : j.val + 1 < m), next i sign j = X.old i sign ⟨j.val + 1, h⟩) ∧
      RawsPaid X.serving.actual X.old T.atlas Q.labels d H (T.growth Q (g x (T.demand Q hQ))) K'
        ((factor * floor) * (factor * floor)) ∧
      StepsPaid X.serving.actual X.old next (fun sign j => S.context.logarithm sign j j) T.atlas
        false R.transitions d H K' := by
  obtain ⟨_, _, estimates, paid, lifts, _, _, _, growth, _⟩ := reply x
  obtain ⟨H, K', next, common, K'0, follows, raws, steps⟩ := symbol_paid_at_sourceFloor_of_restricted
    (A := X.serving.actual.withItems (W.items x)) D core X.serving.threshold_rateGap (estimates.bounds 0)
    (mark := X.old) (fun i => (lifts 0 i).trans (X.serving.lifts i)) (growth 0)
    stable sources sameClass factorPositive factorBound positive paid hR hQ extension guarded pays pays₀ side words
  exact ⟨H, K', next, common, K'0, follows, raws.of_items, steps.of_items⟩

#print axioms WindowSheetService.old_paid_of_marked_member_atFloor
#print axioms WindowSheetService.symbol_paid_of_marked_member_atFloor

end Hilbert16.CleanRoom.Series
