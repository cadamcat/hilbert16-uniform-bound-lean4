import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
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
import Hilbert16.CleanRoom.Calculus.MatchedQuietSheet
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RootCore
import Hilbert16.CleanRoom.Calculus.SheetPlaceReads
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedColumnSourceCover
import Hilbert16.CleanRoom.Calculus.SolvedLabelGrowth
import Hilbert16.CleanRoom.Calculus.SolvedReads
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The finite source reply on a safe sheet column

The old answer contains the requests of the member, the equations
and the context. The same safe column pays the old raw functions
of all these occurrences and the finite covering tails of the context.
Source: `03-separation.tex:149–205`;
`04-calculus.tex:101–127,223–241,280–313,356–402,1077–1086`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OwningSymbols Hilbert16.CleanRoom.JointGrowth
open Hilbert16.OrdinaryPacketPackages (ProductRoom)
open SheetService (memberAtlas memberClean)

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {Co : PacketCore Tag F (n + q) (Fin.append b u)} {W : ListRequest m (n + q) k v (Fin.append b u)}
  {ι : Type} {A : ControlledPacketTests F (Fin.append b u) W.controls ι} {L : Fin v → FrameAtom Co}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  {e ctx : Fin v} {clean : Bool} {t : Finset (OldItem m q)} {d : ℕ} {c C : ℝ}

/-- The exact old list reply pays the requested sources of a
member with one price, including all its background atlases. -/
theorem exists_quiet_member_of_old_column (J : OwnEstimates W A L)
    (growth : ∀ Q, Q.Refines (W.member ctx) → PacketLabelGrowth (A.withItems (W.items ctx)) (J.evaluation ctx) Q (g ctx Q))
    (common : CommonFar A A.threshold) (D : ProductRoom S.context) (context : (L ctx).core = D.core)
    (words : ∀ (x : Fin v) (w : List (ComplexDerivativeSlot ((n + q) + k))), w.length ≤ d → w ∈ (W.member x).derivatives)
    (equation : Fin q → Fin v) (atlas : ∀ r, (L (equation r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (main : itemLabels (contextSymbols S) (rootCore (L e).core).toPacketAtlas clean t .main ⊆ (W.member e).labels)
    (backs : ∀ l sign (j : Fin m) (α : Space j.val),
      (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ itemLabels (contextSymbols S) ((L e).core.backgroundAtlas l) true t .main →
        bandUse l sign j α ∈ (W.member e).domainUses)
    (eqs : ∀ s r, itemLabels (contextSymbols S) (memberAtlas (rootCore (L e).core) s)
      (memberClean clean s) t (.equation r) ⊆ (W.member (equation r)).labels)
    {r : ℕ} (long short : Fin m → Fin q → Bool → Fin r → PacketRequest m (n + q) k (Fin.append b u))
    (hLong : ∀ p x im a, TailRequest p (long p x im a))
    (paid : ∀ p x im a, let T := contextSymbols S p (unknownDerivativeSlot n k x im)
      (short p x im a).GrowthExtension (long p x im a) ∧ TailUsesGuarded (long p x im a) ∧
        (T.demand (long p x im a) (hLong p x im a)).Refines (W.member ctx) ∧
        T.sideNeed (long p x im a) (g ctx (T.demand (long p x im a) (hLong p x im a))) ≤ (long p x im a).minimumSideWeight ∧
        ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → w ∈ (short p x im a).derivatives)
    (cover : ∀ s p x im y, y ∈ itemLabels (contextSymbols S) (memberAtlas (rootCore (L e).core) s)
      (memberClean clean s) t (.symbol p x im) → ∃ a, y ∈ (short p x im a).labels) :
    ∃ (H : RateThreshold m) (K : ℝ), CommonFar A H ∧ 0 < K ∧
      ∀ i u, (∀ e, SafeColumn (J.evaluation e i) (J.bounds e).threshold (J.bounds e).constant u) →
        ∀ sign j z, 0 < j.val → z ∈ ((A.test i).geometry.room sign j).belowSide → (A.test i).InWindow H z.re →
          (∀ e, (A.test i).InWindow (J.bounds e).threshold z.re) → ColumnPoint (A.test i) u sign j z →
          ∀ s {Q : PacketRequest m n k b} (T : PacketTest F n b Q) (mark : Bool → Fin m → G.Lift)
            (sheet : VectorRepresentativeAt (G.atDepth sign j.castSucc) (mark sign j) (T.input z)),
            (∀ e, (J.evaluation e i).lift sign j = G.erase (mark sign j)) →
            (A.test i).input z = (G.atDepth sign j.castSucc).graphInput sheet.representative (T.input z) →
            (((A.test i).geometry.determination sign j).scale j z).re = ((T.geometry.determination sign j).scale j z).re →
            ∀ {size mass : ℝ}, 0 ≤ mass →
              SheetReadAt (contextSymbols S) (memberAtlas (rootCore (L e).core) s) (memberClean clean s) t d c C size mass sheet →
              QuietReadAt (memberAtlas (rootCore (L e).core) s) (memberClean clean s) T mark t d c K sign j z := by
  let key := Fin m × Fin q × Bool × Fin r
  let label (a : key) := (short a.1 a.2.1 a.2.2.1 a.2.2.2).labels
  obtain ⟨H, Ksym, commonH, positive, tails⟩ :=
    exists_column_raws_of_symbol_requests (A := A.withItems (W.items ctx)) D S.contextData context (J.bounds ctx)
      (fun a : key => a.1) (fun a => unknownDerivativeSlot n k a.2.1 a.2.2.1) label (fun i => (J.evaluation ctx i).lift)
      (fun _ => rfl) common d (fun a => by
        obtain ⟨extension, guarded, ask, side, words'⟩ := paid a.1 a.2.1 a.2.2.1 a.2.2.2
        exact ⟨_, _, hLong a.1 a.2.1 a.2.2.1 a.2.2.2, _, extension, guarded, ask, growth _ ask, side, words', fun _ h => h⟩)
  · let oldPrice : ℝ := ∑ e, |(J.bounds e).constant|
    let K := max (max C Ksym) oldPrice
    have le : C ≤ K := (le_max_left _ _).trans (le_max_left _ _)
    have bound : Ksym ≤ K := (le_max_right _ _).trans (le_max_left _ _)
    have price : oldPrice ≤ K := le_max_right _ _
    have K0 : 0 < K := positive.trans_le bound
    refine ⟨H, K, commonH, K0, ?_⟩
    intro i u safe sign j z nonroot below ready readyJ point s Q T mark sheet lift input scale size mass mass0 prior
    refine quietSheet_of_matched_column J sheet prior nonroot mass0 K0.le le price safe words below readyJ point lift input scale equation atlas ?_ ?_ ?_
    · intro ν item label'
      have listed := mem_itemLabels item (show Source.At j.val (.main : Source m q) from trivial) label'
      cases s with
      | none => exact main listed
      | some l => exact backs l sign j _ listed
    · intro x ν item label'
      exact eqs s x (mem_itemLabels item (show Source.At j.val (.equation x : Source m q) from trivial) label')
    · intro p x im ν item at' label'
      dsimp only
      intro prior'
      obtain ⟨a, read⟩ := cover s p x im _ (mem_itemLabels item at' label')
      have pay := (tails (p, x, im, a)).mono (H' := H) (fun _ _ h => h) bound
      rw [← lift ctx] at prior' ⊢
      exact pay i u (safe ctx) sign j _ z below ready point read prior'

#print axioms exists_quiet_member_of_old_column

end Hilbert16.CleanRoom.Series
