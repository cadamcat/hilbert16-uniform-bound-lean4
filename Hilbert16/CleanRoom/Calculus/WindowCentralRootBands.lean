import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.AtlasReads
import Hilbert16.CleanRoom.Calculus.CostLoss
import Hilbert16.CleanRoom.Calculus.FilledAtlas
import Hilbert16.CleanRoom.Calculus.GraphRules
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.OldTransitions
import Hilbert16.CleanRoom.Calculus.OwnSize
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RootAtlasPayments
import Hilbert16.CleanRoom.Calculus.RootCore
import Hilbert16.CleanRoom.Calculus.ScaleDisplacement
import Hilbert16.CleanRoom.Calculus.SheetPlaceReads
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedPoints
import Hilbert16.CleanRoom.Calculus.SolvedRootRepresentative
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialSheetReads
import Hilbert16.CleanRoom.Calculus.WindowAtlasReads
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowFringeReads
import Hilbert16.CleanRoom.Calculus.WindowRootAtlasReading
import Hilbert16.CleanRoom.Calculus.WindowServedBandReads
import Hilbert16.CleanRoom.Calculus.WindowSheetMarks
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The common central root in the differentiated window estimates -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.Retest (FlagExponent)

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift}
  {branch : Space (n + k) → Space q} {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ}
  {O : PacketRequest m (n + q) k (Fin.append b u)} {W : PacketRequest m n k b}
  {ι : Type} {A : ControlledPacketTests F b W ι} {N : ℕ}
  {Y : WindowSheetService G V mark branch J ρ O A (N + 1)}
  {A₀ : PacketAtlas Tag F (n + q) (Fin.append b u)} {clean : Bool}
  {t : Finset (OldItem m q)} {d : ℕ} {H : RateThreshold m}
  {κ K p M K₀ p₀ : ℝ} {next : Y.Index → Bool → Fin m → Tag}

/-- The old signed trial estimates also bound the common central
representative, by equality of the represented germs. All other
sources and all terminal coefficients keep their exact payment.
Source: `03-separation.tex:115–120,270–277`; `04-calculus.tex:95–109,233–241,905–922`.
-/
theorem WindowAtlasPaid.onRootAtlas
    (paid : WindowAtlasPaid (contextSymbols S) A₀ clean Y t d H κ K p M K₀ p₀ next)
    (positive : 0 < m) :
    WindowAtlasPaid (contextSymbols S) (rootAtlas A₀ positive) clean Y t d H κ K p M K₀ p₀ next := by
  refine ⟨paid.le, paid.κ0, paid.K0, paid.p0, ?_, paid.common, paid.equations, paid.flat, paid.K₀0, paid.p₀0, paid.follows⟩
  intro source
  cases source with
  | main =>
    intro i sign j α asked z hz clear
    have old := paid.paid .main i sign j α asked z hz clear
    rw [sourceAtlas_band] at old ⊢
    exact old.onRootAtlas positive
  | equation r => exact paid.paid (.equation r)
  | symbol l i im => exact paid.paid (.symbol l i im)

/-- The normalized main atlas is read on both lateral rooms of the
actual prepared family, including their first-band overlap. The
first marks and the single central representative pay the overlap.
Source: `03-separation.tex:115–120,270–277`; `04-calculus.tex:95–109,847–869,905–922`.
-/
theorem WindowSheetService.exists_central_bands_paid
    (Y : WindowSheetService G V mark branch J ρ O A (N + 1)) (rules : GraphRules G)
    (erased : ∀ φ sign j, G.erase (mark φ sign j) = V.mark φ sign j)
    (rooms : A.InAngularRooms) (order : m + 3 ≤ W.taylorOrder)
    {next : Y.Index → Bool → Fin m → Tag}
    (paid : WindowAtlasPaid (contextSymbols S) A₀ clean Y t d H κ K p M K₀ p₀ next)
    (main : OldItem.raw .main 0 ∈ t) {c₀ η : ℝ} (η0 : 0 < η) (regular : RegularBelow S J c₀ η)
    (positive : 0 < m) (firstMarks : ∀ φ sign sign' (j : Fin m), j.val = 0 → mark φ sign j = mark φ sign' j) :
    ∃ L, ∀ (K' : PacketCore G.Lift F n b) (seed : ∀ i, PacketFlagEvaluation K' (A.test i)),
      (∀ sign j l, K'.logarithm sign j l = (G.atDepth sign j.castSucc).pullback G.erase (S.context.logarithm sign j l)) →
      (∀ i sign (j : Fin m) z, z ∈ ((A.test i).geometry.room sign j).domain → Y.far.Ready (A.test i).path z.re →
        H.Ready (A.test i).path z.re → Far (A.test i).path L z.re →
        ∀ l, SameGermAt (K'.logarithm sign j l) ((seed i).lift sign j) (mark (A.test i).path.freeLog sign j) ((A.test i).input z)) →
      BandsRead (rootAtlas A₀ positive) clean A (fun i => mark (A.test i).path.freeLog) t N
        ⟨Y.far.comparisons ++ (H.comparisons ++ (farThreshold m L).comparisons)⟩
        c₀ (max 1 Y.size) (bandSize A κ) (fun i sign j z => K * defectSize ((A.test i).geometry.determination sign j) j p z) := by
  obtain ⟨lead, read⟩ := Y.exists_bands_paid rules erased rooms order (paid.onRootAtlas positive) main η0 regular firstMarks
  refine ⟨lead, fun K' seed logs germs => read K' seed logs germs ?_⟩
  intro i sign j first z here _
  exact windowRootAtlas_read_of_first_marks A₀ positive (A.test i) (mark (A.test i).path.freeLog)
    (firstMarks (A.test i).path.freeLog) sign j first z here

private theorem filled_root_raw (positive : 0 < m) (sign : Bool) (a : PacketLabel m) :
    (filled (rootAtlas A₀ positive)).raw sign a = (rootAtlas (filled A₀) positive).raw sign a := by
  change filledRaw (rootAtlas A₀ positive) sign a = rootRaw (filled A₀) sign a
  by_cases root : a.1 = 0
  · obtain rfl := label_root root
    rw [filledRaw_root, rootRaw_root _ _ root]
    exact rootRaw_root A₀ sign root
  · rw [rootRaw_of_ne _ _ root]
    change filledRaw (rootAtlas A₀ positive) sign a = filledRaw A₀ sign a
    by_cases leaf : a.1.val = m ∧ 0 < m
    · simp only [filledRaw, dif_pos leaf]
      rfl
    · simp only [filledRaw, dif_neg leaf]
      exact rootRaw_of_ne A₀ sign root

/-- At each old trial point, passing to the central function changes
only the depth-zero parent of a main-source transition. The germ, the
truncation, and its differentiated remainder are preserved.
Source: `03-separation.tex:115–120,270–277`; `04-calculus.tex:95–109,494–537`.
-/
theorem PointStepsRead.onRootAtlas {τ : Type} {T : ControlledPacketTests F (Fin.append b u) O τ}
    {point : τ → ℂ} {owner : τ → Bool × Fin m} {mark next : τ → Bool → Fin m → Tag}
    {sign : Bool} {j : Fin m} {Z : Finset (Source m q × FlagExponent m)} {β : ℝ}
    {box : Set (ComplexSpace ((n + q) + k))}
    (steps : PointStepsRead (contextSymbols S) A₀ clean T point owner mark next sign j Z β d H K box)
    (positive : 0 < m) :
    PointStepsRead (contextSymbols S) (rootAtlas A₀ positive) clean T point owner mark next sign j Z β d H K box := by
  intro i x hx active label owned z clear high ready input
  obtain ⟨source, ν⟩ := x
  cases source with
  | equation r => exact steps i _ hx active label owned clear high ready input
  | symbol a b c => exact steps i _ hx active label owned clear high ready input
  | main =>
    obtain ⟨cut, small, read⟩ := steps i _ hx active label owned clear high ready input
    refine ⟨cut, small, ?_⟩
    change StepAt ((filled (rootAtlas A₀ positive)).raw sign ⟨j.castSucc, prefixOf j.castSucc ν⟩)
      (fun a => (filled (rootAtlas A₀ positive)).raw sign (PacketLabel.child j (prefixOf j.castSucc ν) a)) _ _ _ _ _ _ _
    have child : (fun a => (filled (rootAtlas A₀ positive)).raw sign (PacketLabel.child j (prefixOf j.castSucc ν) a)) =
        fun a => (rootAtlas (filled A₀) positive).raw sign (PacketLabel.child j (prefixOf j.castSucc ν) a) :=
      funext fun a => filled_root_raw positive sign (PacketLabel.child j (prefixOf j.castSucc ν) a)
    rw [child, filled_root_raw positive]
    exact StepAt.onRootAtlas (V := filled A₀) read positive

/-- The window payment for the main atlas or an unchanged background
may use either root representative. -/
theorem WindowAtlasPaid.onCoreWithRoot {C : PacketCore Tag F (n + q) (Fin.append b u)} (useCentral : Bool)
    (s : Option (Fin m))
    (h : WindowAtlasPaid (contextSymbols S) (SheetService.memberAtlas C s) clean Y t d H κ K p M K₀ p₀ next) :
    WindowAtlasPaid (contextSymbols S) (SheetService.memberAtlas (coreWithRoot C useCentral) s) clean Y t d H κ K p M K₀ p₀ next := by
  cases s with
  | none =>
    cases useCentral with
    | false => rw [coreWithRoot_signed]; exact h
    | true =>
      rw [coreWithRoot_central]
      exact h.onRootAtlas (Nat.zero_lt_of_lt C.firstBand.isLt)
  | some l => exact h

/-- At the root, use the central germ for the main transition and
retain the original background transitions. -/
theorem PointStepsRead.onCoreWithRoot {C : PacketCore Tag F (n + q) (Fin.append b u)}
    {τ : Type} {T : ControlledPacketTests F (Fin.append b u) O τ} {point : τ → ℂ}
    {owner : τ → Bool × Fin m} {mark next : τ → Bool → Fin m → Tag} {sign : Bool} {j : Fin m}
    {Z : Finset (Source m q × FlagExponent m)} {β : ℝ} {box : Set (ComplexSpace ((n + q) + k))}
    (useCentral : Bool) (s : Option (Fin m))
    (h : PointStepsRead (contextSymbols S) (SheetService.memberAtlas C s) clean T point owner mark next sign j Z β d H K box) :
    PointStepsRead (contextSymbols S) (SheetService.memberAtlas (coreWithRoot C useCentral) s) clean
      T point owner mark next sign j Z β d H K box := by
  cases s with
  | none =>
    cases useCentral with
    | false => rw [coreWithRoot_signed]; exact h
    | true =>
      rw [coreWithRoot_central]
      exact h.onRootAtlas (Nat.zero_lt_of_lt C.firstBand.isLt)
  | some l => exact h

#print axioms PointStepsRead.onRootAtlas
#print axioms PointStepsRead.onCoreWithRoot
#print axioms WindowAtlasPaid.onCoreWithRoot
#print axioms WindowAtlasPaid.onRootAtlas
#print axioms WindowSheetService.exists_central_bands_paid

end Hilbert16.CleanRoom.Series
