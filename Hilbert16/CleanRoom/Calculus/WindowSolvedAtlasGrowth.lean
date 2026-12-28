import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AtlasReads
import Hilbert16.CleanRoom.Calculus.CostLoss
import Hilbert16.CleanRoom.Calculus.GraphRules
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.ScaleDisplacement
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.SheetMemberEstimates
import Hilbert16.CleanRoom.Calculus.SheetReplies
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.SolvedLabelGrowth
import Hilbert16.CleanRoom.Calculus.SolvedPoints
import Hilbert16.CleanRoom.Calculus.SourcePayments
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialSheetReads
import Hilbert16.CleanRoom.Calculus.WindowAtlasReads
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowServedBandReads
import Hilbert16.CleanRoom.Calculus.WindowSheetMemberEstimates
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.PrefixSupport
/-! # Growth on the paid sheets of a solved member

The exponent of the old source bounds is fixed by the growth requests.
The remaining bounds of the paid sheets affect only how far out the
solved growth estimate holds. Main and background reads share one
threshold, along with coverage and the germ comparison of the marks.
Source: `03-separation.tex:91–112,149–172`; `04-calculus.tex:95–109,288–304,905–977`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.ScaleLoss
open SheetService (memberAtlas memberClean)

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {O : PacketRequest m (n + q) k (Fin.append b u)}
  {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι} {N N' : ℕ}
  {D : PullRoom G} {Mark : Type} {path : G.Lift → Mark} {C : PacketCore Tag F (n + q) (Fin.append b u)} {clean : Bool}
  {hC : clean = true → C.tree.array.IsPositive}
  {inside : ∀ y ∈ D.realDomain, realOrdinaryGraphInput y (D.value y) ∈ C.realDomain}
  {marks : ∀ y ∈ D.realDomain, C.realLift (realOrdinaryGraphInput y (D.value y)) = G.erase (D.realLift y)}
  {tag : G.Lift} {direction : Fin (n + k)} {lists : ItemDomainLists m n b}

local notation "solved" => listedCore (seriesCore G D path C clean hC inside marks) tag direction lists

/-- Atlas payments at a fixed old exponent give the solved growth
price at the smaller request. -/
theorem WindowSheetService.label_growth_of_paid (X : WindowSheetService G V mark branch J ρ O A (N' + 1))
    (rules : GraphRules G) (erased : ∀ φ sign j, G.erase (mark φ sign j) = V.mark φ sign j)
    (rooms : A.InAngularRooms) (low : m + 3 ≤ W.taylorOrder)
    {Wi : PacketRequest m n k b} {E : ∀ i, PacketEvaluation solved ((A.withItems Wi).test i)}
    {Q : PacketRequest m n k b} (refines : Q.Refines (W.withItems Wi))
    {c₀ η : ℝ} (η0 : 0 < η) (regular : RegularBelow S J c₀ η)
    {Y Y' : Finset (Bool × PacketLabel m)} {t : Finset (OldItem m q)}
    (grow : LabelsGrow C.toPacketAtlas clean hC G c₀ Y t N N')
    (grow' : ∀ l, LabelsGrow (C.backgroundAtlas l) true (fun _ => C.background_positive l) G c₀ Y' t N N')
    (labels : LabelsOf Q Y Y') (words : ∀ w ∈ Q.derivatives, w.length ≤ N)
    {H Hg : RateThreshold m} (commonG : CommonFar A Hg) {κ K p M K₀ p₀ price : ℝ}
    {next : X.Index → Bool → Fin m → Tag} (paid : ∀ s, WindowAtlasPaid (contextSymbols S) (memberAtlas C s)
      (memberClean clean s) X t N' H κ K p M K₀ p₀ next)
    (base : OldItem.raw .main 0 ∈ t) (price1 : 1 ≤ price) (priceBound : 2 * κ ≤ price)
    (firstMarks : ∀ φ sign sign' (j : Fin m), j.val = 0 → mark φ sign j = mark φ sign' j)
    (logs : ∀ sign j l, (solved).logarithm sign j l = (G.atDepth sign j.castSucc).pullback G.erase (S.context.logarithm sign j l))
    (coverage : ∀ i (z : ℂ), ((A.withItems Wi).test i).InWindow Hg z.re →
      ((A.withItems Wi).test i).CoverAt (E i).domain (E i).backgroundRawDomain z)
    (germs : ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain → Hg.Ready (A.test i).path z.re →
      SameGerms solved sign j ((E i).lift sign j) (mark (A.test i).path.freeLog sign j) ((A.test i).input z))
    (root : ∀ s i sign (j : Fin m), j.val = 0 → ∀ z ∈ ((A.test i).geometry.room sign j).domain,
      Hg.Ready (A.test i).path z.re → RootReadAt (memberAtlas C s) (A.test i) (mark (A.test i).path.freeLog) sign j z) :
    ∃ H, CommonFar (A.withItems Wi) H ∧ PacketLabelGrowthAt (A.withItems Wi) E Q H (growthConstant N' price) := by
  classical
  let E₀ := fun i => flagOfItems (E i).flag
  have logRead : ∀ i sign (j : Fin m) z, z ∈ ((A.test i).geometry.room sign j).domain →
      Hg.Ready (A.test i).path z.re → ∀ l,
      SameGermAt ((solved).logarithm sign j l) ((E₀ i).lift sign j) (mark (A.test i).path.freeLog sign j) ((A.test i).input z) :=
    fun i sign j z here ready l => (germs i sign j z here ready).logarithm l
  let gate' : RateThreshold m := ⟨Hg.comparisons ++ H.comparisons⟩
  have common' : CommonFar A gate' := commonG.append (paid none).common
  have paid' (s : Option (Fin m)) := (paid s).mono (H' := gate') common'
    (fun _ _ h => ((RateThreshold.ready_append Hg H).mp h).2)
  have each (s : Option (Fin m)) := X.exists_bands_paid rules erased rooms low (paid' s) base η0 regular firstMarks
  choose far read using each
  let request (s : Option (Fin m)) : RateThreshold m :=
    ⟨X.far.comparisons ++ (gate'.comparisons ++ (farThreshold m (far s)).comparisons)⟩
  have common (s : Option (Fin m)) : CommonFar A (request s) :=
    X.common.append (common'.append (farThreshold_common A (far s)))
  obtain ⟨H₁, common₁, held⟩ := exists_common_threshold_of_finite A request common
  let gate : RateThreshold m := ⟨Hg.comparisons ++ H₁.comparisons⟩
  have gateG (i : ι) (x : ℝ) (h : gate.Ready (A.test i).path x) : Hg.Ready (A.test i).path x :=
    ((RateThreshold.ready_append Hg H₁).mp h).1
  have all (s : Option (Fin m)) : BandsRead (memberAtlas C s) (memberClean clean s) (A.withItems Wi)
      (fun i => mark (A.test i).path.freeLog) t N' gate c₀ (max 1 X.size) (bandSize (A.withItems Wi) κ) (bandMass (A.withItems Wi) K p) := by
    have reads := read s solved E₀ logs
    -- The sheet read uses the germ gate together with its own threshold.
    exact BandsRead.mono
      (reads (fun i sign j z here _ ready _ => logRead i sign j z here ((RateThreshold.ready_append Hg H).mp ready).1)
        (fun i sign j first z here ready => root s i sign j first z here ((RateThreshold.ready_append Hg H).mp ready).1))
      Finset.Subset.rfl le_rfl (fun i x h => held ((RateThreshold.ready_append Hg H₁).mp h).2 s) le_rfl
      (fun _ _ _ _ _ => le_rfl) (fun _ _ _ _ _ => le_rfl)
  have mass0 (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) : 0 ≤ bandMass A K p i sign j z :=
    mul_nonneg (paid none).K0.le (defectSize_nonneg _ _ _ _)
  exact label_growth_of_reads_at refines grow grow' labels words rooms (commonG.append common₁)
    (fun i z hit => coverage i z ⟨hit.1, gateG i _ hit.2⟩) price1 mass0 mass0
    (fun i => mark (A.test i).path.freeLog)
    (fun i sign j z here ready => germs i sign j z here.1 (gateG i _ ready))
    (fun i sign j z => bandSize_le_exp A (paid none).κ0 priceBound) (all none) (fun l => all (some l))

#print axioms WindowSheetService.label_growth_of_paid

end Hilbert16.CleanRoom.Series
