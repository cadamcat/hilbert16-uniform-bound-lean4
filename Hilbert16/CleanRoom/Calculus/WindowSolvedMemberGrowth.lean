import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AtlasReads
import Hilbert16.CleanRoom.Calculus.GraphRules
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.SelectedListTrialReply
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.SheetMemberEstimates
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.SolvedGrowthDemands
import Hilbert16.CleanRoom.Calculus.SolvedGrowthOrders
import Hilbert16.CleanRoom.Calculus.SolvedGrowthPrice
import Hilbert16.CleanRoom.Calculus.SolvedGrowthShapes
import Hilbert16.CleanRoom.Calculus.SolvedGrowthTailControls
import Hilbert16.CleanRoom.Calculus.SolvedGrowthTailPlan
import Hilbert16.CleanRoom.Calculus.SolvedLabelGrowth
import Hilbert16.CleanRoom.Calculus.SolvedLabelSets
import Hilbert16.CleanRoom.Calculus.SolvedMemberBounds
import Hilbert16.CleanRoom.Calculus.SolvedMemberChoices
import Hilbert16.CleanRoom.Calculus.SolvedMemberTails
import Hilbert16.CleanRoom.Calculus.SolvedOldDemand
import Hilbert16.CleanRoom.Calculus.SolvedPoints
import Hilbert16.CleanRoom.Calculus.SolvedRootRepresentative
import Hilbert16.CleanRoom.Calculus.SolvedTailRequests
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialSheetReads
import Hilbert16.CleanRoom.Calculus.WindowAtlasReads
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowOldAnswerReads
import Hilbert16.CleanRoom.Calculus.WindowServedBandReads
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.Calculus.WindowSolvedAtlasGrowth
import Hilbert16.CleanRoom.Calculus.WindowSolvedGrowthSources
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.RequestRooms.AngularRooms
/-! # The finite growth requests of a solved member

The estimates of the old source requests are read on the same trial
family. For a smaller request their prices and the order of the
re-expansion are fixed by its canonical growth shape.
Source: `03-separation.tex:91–112`; `04-calculus.tex:95–109,288–304,905–977`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
open Hilbert16.OrdinaryPacketPackages (ProductRoom)
open SheetService (memberAtlas memberClean)

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko}
  {old : Fin v → FrameAtom Ko} {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  {A₀ : ListAnswers (V.restrict frameCut) old g} {a : A₀.Answer}
  {C' : PacketCore G.Lift F n b} {X : SolvedMembers G old C'} {e : Fin v}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {ρ : ℝ} {c Wi : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b c ι}

namespace MemberSetting

variable (useCentral : Bool) (M : MemberSetting (X.withOperandRoot useCentral) e) (J : ComplexSpace q ≃L[ℝ] ComplexSpace q)
  (equation : Fin q → Fin v) (ctx : Fin v) (tails : MemberGrowthTails M J)

set_option quotPrecheck false in
local notation "solved" lists:max => ((X.withOperandRoot useCentral).atom (fun _ => lists) e).core

/-- Growth at the canonical smaller request, using the old answer's
prepared source demands. -/
theorem member_growthAtOldControls
    {Wold : ListRequest m (n + q) k v (Fin.append b u)} (roomIn : RoomInRequirements (Wold.member ctx)) (Q : PacketRequest m n k b) (refines : Q.Refines (c.withItems Wi))
    (trial : WindowSheetService G V mark branch J ρ Wold.controls A (M.growthOrder (growthItems Q).shapeRep + 1))
    (trialReply : trial.MarkedMemberReplies frameCut old g (W := Wold))
    (shape : ∀ x U U', U.SameGrowthShape U' → g x U = g x U')
    (atlasE : ∀ r, (old (equation r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (Dc : ProductRoom S.context) (ctxCore : (old ctx).core = Dc.core)
    {extra level : ℕ}
    (kept : ∀ x, DemandsIn ((M.memberKept J equation ctx (M.paidSymbolSet J) (M.paidSymbolSet_free J) (M.paidSymbolSet_band J)).request
      (growthItems Q).shapeRep (M.growthOrder (growthItems Q).shapeRep + extra) (concentricRoom (Fin.append b u) one_pos) x)
      (Wold.member x))
    (spec : ∀ p ∈ partsOf (M.oldItems J) (growthItems Q).shapeRep, ∀ j i im,
      (tails.pair p.1 p.2 (M.growthOrder (growthItems Q).shapeRep) j i im).demandLength ≤ extra ∧
      (tails.pair p.1 p.2 (M.growthOrder (growthItems Q).shapeRep) j i im).controlBound (g ctx) ≤ level)
    (jet : level ≤ Wold.controls.jetOrder) (taylor : level ≤ Wold.controls.taylorOrder)
    (side : (level : ℝ) ≤ Wold.controls.minimumSideWeight)
    (rules : GraphRules G) (erased : ∀ φ sign j, G.erase (mark φ sign j) = V.mark φ sign j)
    (rooms : A.InAngularRooms) (low : m + 3 ≤ c.taylorOrder) {η : ℝ} (η0 : 0 < η) (regular : RegularBelow S J M.c₀ η)
    (firstMarks : ∀ φ sign sign' (j : Fin m), j.val = 0 → mark φ sign j = mark φ sign' j)
    {lists : ItemDomainLists m n b} {E : ∀ i, PacketEvaluation (solved lists) ((A.withItems Wi).test i)}
    {Hg : RateThreshold m} (commonG : CommonFar A Hg)
    (coverage : ∀ i (z : ℂ), ((A.withItems Wi).test i).InWindow Hg z.re →
      ((A.withItems Wi).test i).CoverAt (E i).domain (E i).backgroundRawDomain z)
    (germs : ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain → Hg.Ready (A.test i).path z.re →
      SameGerms (solved lists) sign j ((E i).lift sign j) (mark (A.test i).path.freeLog sign j) ((A.test i).input z))
    (root : ∀ s i sign (j : Fin m), j.val = 0 → ∀ z ∈ ((A.test i).geometry.room sign j).domain,
      Hg.Ready (A.test i).path z.re → RootReadAt (memberAtlas (coreWithRoot (old e).core useCentral) s) (A.test i) (mark (A.test i).path.freeLog) sign j z) :
    ∃ H, CommonFar (A.withItems Wi) H ∧ PacketLabelGrowthAt (A.withItems Wi) E Q H
      (M.growthPrice J equation ctx (M.paidSymbolSet J) (M.paidSymbolSet_free J) (M.paidSymbolSet_band J) g tails.growthRequest Q) := by
  let Q₀ := (growthItems Q).shapeRep
  let items := { Q₀ with normalizations := ∅, ordinaryDomainRequirements := [] }
  let Q₁ := (c.withItems Wi).withItems items
  have asks : Q₁.Refines (c.withItems Wi) :=
    refines_with_working_controls (growthItems_canonical_demands ((refines_iff.mp refines).2))
  obtain ⟨H, κ, K, p, M₀, K₀, p₀, next, price, paid⟩ :=
    M.growth_atlasPaidAtOldControls useCentral J equation ctx tails Q₀ roomIn trial trialReply shape atlasE Dc ctxCore kept spec jet taylor side
  have grow := (M.growthOrder_main Q₀).mono (M.labels_subset (J := J) (c := Q₀) (Wi := Q₀) lists) le_rfl
  have grow' (l : Fin m) := (M.growthOrder_background Q₀ l).mono (M.back_labels_subset (J := J) (c := Q₀) (Wi := Q₀) lists l) le_rfl
  have labels : LabelsOf Q₁ (growthMainLabels (X.withOperandRoot useCentral) e Q₀) (growthBackLabels (X.withOperandRoot useCentral) e Q₀) :=
    (labelsOf_sets X.room X.path (coreWithRoot (old e).core useCentral) (X.clean e) (X.positive e) (X.inside e) (X.marks e)
      X.tag X.direction lists Q₁).2
  have words : ∀ w ∈ Q₁.derivatives, w.length ≤ Q₀.derivatives.sup List.length := fun _ h => Finset.le_sup h
  have logs := solved_logarithm X.room X.path (coreWithRoot (old e).core useCentral) (X.clean e) (X.positive e) (X.inside e) (X.marks e)
    X.tag X.direction lists M.logs
  have demands : Q.GrowthDemandRefines Q₁ := by
    obtain ⟨labels, uses, _, words⟩ := (growthItems Q).shapeRep_sameShape
    change Q.GrowthDemandRefines Q₀
    exact ⟨by rw [show Q₀.labels = Q.labels from labels],
      by rw [show Q₀.domainUses = (growthItems Q).domainUses from uses]; exact (growthItems_demands Q).1.uses,
      by rw [show Q₀.derivatives = Q.derivatives from words]⟩
  obtain ⟨gate, common, read⟩ :=
    trial.label_growth_of_paid rules erased rooms low asks η0 regular grow grow' labels words commonG paid M.main_zero
      (le_max_left _ _) ((mul_le_mul_of_nonneg_left price (by norm_num : (0 : ℝ) ≤ 2)).trans (le_max_right _ _))
      firstMarks logs coverage germs root
  exact ⟨gate, common, labelGrowthAt_of_demands demands read⟩

/-- Growth at the canonical smaller request, using the old answer's
prepared source demands. -/
theorem member_growthWithRoot (on : A₀.On a univ) (Q : PacketRequest m n k b) (refines : Q.Refines (c.withItems Wi))
    (trial : WindowSheetService G V mark branch J ρ (A₀.working a).controls A (M.growthOrder (growthItems Q).shapeRep + 1))
    (trialReply : A₀.RepliesOnTrials a trial.serving.actual)
    (shape : ∀ x U U', U.SameGrowthShape U' → g x U = g x U')
    (atlasE : ∀ r, (old (equation r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (Dc : ProductRoom S.context) (ctxCore : (old ctx).core = Dc.core)
    {extra level : ℕ}
    (kept : ∀ x, DemandsIn ((M.memberKept J equation ctx (M.paidSymbolSet J) (M.paidSymbolSet_free J) (M.paidSymbolSet_band J)).request
      (growthItems Q).shapeRep (M.growthOrder (growthItems Q).shapeRep + extra) (concentricRoom (Fin.append b u) one_pos) x)
      ((A₀.working a).member x))
    (spec : ∀ p ∈ partsOf (M.oldItems J) (growthItems Q).shapeRep, ∀ j i im,
      (tails.pair p.1 p.2 (M.growthOrder (growthItems Q).shapeRep) j i im).demandLength ≤ extra ∧
      (tails.pair p.1 p.2 (M.growthOrder (growthItems Q).shapeRep) j i im).controlBound (g ctx) ≤ level)
    (jet : level ≤ (A₀.working a).controls.jetOrder) (taylor : level ≤ (A₀.working a).controls.taylorOrder)
    (side : (level : ℝ) ≤ (A₀.working a).controls.minimumSideWeight)
    (rules : GraphRules G) (erased : ∀ φ sign j, G.erase (mark φ sign j) = V.mark φ sign j)
    (rooms : A.InAngularRooms) (low : m + 3 ≤ c.taylorOrder) {η : ℝ} (η0 : 0 < η) (regular : RegularBelow S J M.c₀ η)
    (firstMarks : ∀ φ sign sign' (j : Fin m), j.val = 0 → mark φ sign j = mark φ sign' j)
    {lists : ItemDomainLists m n b} {E : ∀ i, PacketEvaluation (solved lists) ((A.withItems Wi).test i)}
    {Hg : RateThreshold m} (commonG : CommonFar A Hg)
    (coverage : ∀ i (z : ℂ), ((A.withItems Wi).test i).InWindow Hg z.re →
      ((A.withItems Wi).test i).CoverAt (E i).domain (E i).backgroundRawDomain z)
    (germs : ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain → Hg.Ready (A.test i).path z.re →
      SameGerms (solved lists) sign j ((E i).lift sign j) (mark (A.test i).path.freeLog sign j) ((A.test i).input z))
    (root : ∀ s i sign (j : Fin m), j.val = 0 → ∀ z ∈ ((A.test i).geometry.room sign j).domain,
      Hg.Ready (A.test i).path z.re → RootReadAt (memberAtlas (coreWithRoot (old e).core useCentral) s) (A.test i) (mark (A.test i).path.freeLog) sign j z) :
    ∃ H, CommonFar (A.withItems Wi) H ∧ PacketLabelGrowthAt (A.withItems Wi) E Q H
      (M.growthPrice J equation ctx (M.paidSymbolSet J) (M.paidSymbolSet_free J) (M.paidSymbolSet_band J) g tails.growthRequest Q) := by
  let Q₀ := (growthItems Q).shapeRep
  let items := { Q₀ with normalizations := ∅, ordinaryDomainRequirements := [] }
  let Q₁ := (c.withItems Wi).withItems items
  have asks : Q₁.Refines (c.withItems Wi) :=
    refines_with_working_controls (growthItems_canonical_demands ((refines_iff.mp refines).2))
  obtain ⟨H, κ, K, p, M₀, K₀, p₀, next, price, paid⟩ :=
    M.growth_atlasPaidWithRoot useCentral J equation ctx tails Q₀ on trial trialReply shape atlasE Dc ctxCore kept spec jet taylor side
  have grow := (M.growthOrder_main Q₀).mono (M.labels_subset (J := J) (c := Q₀) (Wi := Q₀) lists) le_rfl
  have grow' (l : Fin m) := (M.growthOrder_background Q₀ l).mono (M.back_labels_subset (J := J) (c := Q₀) (Wi := Q₀) lists l) le_rfl
  have labels : LabelsOf Q₁ (growthMainLabels (X.withOperandRoot useCentral) e Q₀) (growthBackLabels (X.withOperandRoot useCentral) e Q₀) :=
    (labelsOf_sets X.room X.path (coreWithRoot (old e).core useCentral) (X.clean e) (X.positive e) (X.inside e) (X.marks e)
      X.tag X.direction lists Q₁).2
  have words : ∀ w ∈ Q₁.derivatives, w.length ≤ Q₀.derivatives.sup List.length := fun _ h => Finset.le_sup h
  have logs := solved_logarithm X.room X.path (coreWithRoot (old e).core useCentral) (X.clean e) (X.positive e) (X.inside e) (X.marks e)
    X.tag X.direction lists M.logs
  have demands : Q.GrowthDemandRefines Q₁ := by
    obtain ⟨labels, uses, _, words⟩ := (growthItems Q).shapeRep_sameShape
    change Q.GrowthDemandRefines Q₀
    exact ⟨by rw [show Q₀.labels = Q.labels from labels],
      by rw [show Q₀.domainUses = (growthItems Q).domainUses from uses]; exact (growthItems_demands Q).1.uses,
      by rw [show Q₀.derivatives = Q.derivatives from words]⟩
  obtain ⟨gate, common, read⟩ :=
    trial.label_growth_of_paid rules erased rooms low asks η0 regular grow grow' labels words commonG paid M.main_zero
      (le_max_left _ _) ((mul_le_mul_of_nonneg_left price (by norm_num : (0 : ℝ) ≤ 2)).trans (le_max_right _ _))
      firstMarks logs coverage germs root
  exact ⟨gate, common, labelGrowthAt_of_demands demands read⟩

end MemberSetting

namespace MemberSetting

variable (M : MemberSetting X e) (J : ComplexSpace q ≃L[ℝ] ComplexSpace q)
  (equation : Fin q → Fin v) (ctx : Fin v) (tails : MemberGrowthTails M J)

set_option quotPrecheck false in
local notation "solved" lists:max => (X.atom (fun _ => lists) e).core

/-- Growth at the canonical smaller request, using the old answer's
prepared source demands. -/
theorem member_growth (on : A₀.On a univ) (Q : PacketRequest m n k b) (refines : Q.Refines (c.withItems Wi))
    (trial : WindowSheetService G V mark branch J ρ (A₀.working a).controls A (M.growthOrder (growthItems Q).shapeRep + 1))
    (trialReply : A₀.RepliesOnTrials a trial.serving.actual)
    (shape : ∀ x U U', U.SameGrowthShape U' → g x U = g x U')
    (atlasE : ∀ r, (old (equation r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (Dc : ProductRoom S.context) (ctxCore : (old ctx).core = Dc.core)
    {extra level : ℕ}
    (kept : ∀ x, DemandsIn ((M.memberKept J equation ctx (M.paidSymbolSet J) (M.paidSymbolSet_free J) (M.paidSymbolSet_band J)).request
      (growthItems Q).shapeRep (M.growthOrder (growthItems Q).shapeRep + extra) (concentricRoom (Fin.append b u) one_pos) x)
      ((A₀.working a).member x))
    (spec : ∀ p ∈ partsOf (M.oldItems J) (growthItems Q).shapeRep, ∀ j i im,
      (tails.pair p.1 p.2 (M.growthOrder (growthItems Q).shapeRep) j i im).demandLength ≤ extra ∧
      (tails.pair p.1 p.2 (M.growthOrder (growthItems Q).shapeRep) j i im).controlBound (g ctx) ≤ level)
    (jet : level ≤ (A₀.working a).controls.jetOrder) (taylor : level ≤ (A₀.working a).controls.taylorOrder)
    (side : (level : ℝ) ≤ (A₀.working a).controls.minimumSideWeight)
    (rules : GraphRules G) (erased : ∀ φ sign j, G.erase (mark φ sign j) = V.mark φ sign j)
    (rooms : A.InAngularRooms) (low : m + 3 ≤ c.taylorOrder) {η : ℝ} (η0 : 0 < η) (regular : RegularBelow S J M.c₀ η)
    (firstMarks : ∀ φ sign sign' (j : Fin m), j.val = 0 → mark φ sign j = mark φ sign' j)
    {lists : ItemDomainLists m n b} {E : ∀ i, PacketEvaluation (solved lists) ((A.withItems Wi).test i)}
    {Hg : RateThreshold m} (commonG : CommonFar A Hg)
    (coverage : ∀ i (z : ℂ), ((A.withItems Wi).test i).InWindow Hg z.re →
      ((A.withItems Wi).test i).CoverAt (E i).domain (E i).backgroundRawDomain z)
    (germs : ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain → Hg.Ready (A.test i).path z.re →
      SameGerms (solved lists) sign j ((E i).lift sign j) (mark (A.test i).path.freeLog sign j) ((A.test i).input z))
    (root : ∀ s i sign (j : Fin m), j.val = 0 → ∀ z ∈ ((A.test i).geometry.room sign j).domain,
      Hg.Ready (A.test i).path z.re → RootReadAt (memberAtlas (old e).core s) (A.test i) (mark (A.test i).path.freeLog) sign j z) :
    ∃ H, CommonFar (A.withItems Wi) H ∧ PacketLabelGrowthAt (A.withItems Wi) E Q H
      (M.growthPrice J equation ctx (M.paidSymbolSet J) (M.paidSymbolSet_free J) (M.paidSymbolSet_band J) g tails.growthRequest Q) :=
  member_growthWithRoot false M J equation ctx tails on Q refines trial trialReply shape atlasE Dc ctxCore kept spec jet taylor side
    rules erased rooms low η0 regular firstMarks commonG coverage germs root

end MemberSetting

#print axioms MemberSetting.member_growth
#print axioms MemberSetting.member_growthWithRoot
#print axioms MemberSetting.member_growthAtOldControls

end Hilbert16.CleanRoom.Series
