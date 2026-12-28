import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AtlasReads
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.GraphRules
import Hilbert16.CleanRoom.Calculus.MemberColumnDemands
import Hilbert16.CleanRoom.Calculus.PreparedMemberReadAtMarks
import Hilbert16.CleanRoom.Calculus.PreparedMemberReads
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RawTerminal
import Hilbert16.CleanRoom.Calculus.RootCore
import Hilbert16.CleanRoom.Calculus.SelectedListTrialReply
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SheetPoints
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedCofinalColumns
import Hilbert16.CleanRoom.Calculus.SolvedColumnDetuning
import Hilbert16.CleanRoom.Calculus.SolvedColumnMarks
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.SolvedGrowthPrice
import Hilbert16.CleanRoom.Calculus.SolvedGrowthTailPlan
import Hilbert16.CleanRoom.Calculus.SolvedLabelGrowth
import Hilbert16.CleanRoom.Calculus.SolvedMarkedMembers
import Hilbert16.CleanRoom.Calculus.SolvedMemberAsks
import Hilbert16.CleanRoom.Calculus.SolvedMemberAssembly
import Hilbert16.CleanRoom.Calculus.SolvedMemberChoices
import Hilbert16.CleanRoom.Calculus.SolvedMemberPays
import Hilbert16.CleanRoom.Calculus.SolvedMemberPaysFor
import Hilbert16.CleanRoom.Calculus.SolvedMemberSteps
import Hilbert16.CleanRoom.Calculus.SolvedOldDemand
import Hilbert16.CleanRoom.Calculus.SolvedPoints
import Hilbert16.CleanRoom.Calculus.SolvedPreparedColumnReply
import Hilbert16.CleanRoom.Calculus.SolvedRootRepresentative
import Hilbert16.CleanRoom.Calculus.SolvedTailRequests
import Hilbert16.CleanRoom.Calculus.SourceSteps
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalBounds
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TrialControls
import Hilbert16.CleanRoom.Calculus.TrialPointSteps
import Hilbert16.CleanRoom.Calculus.TrialSheetReads
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowRootSheetReads
import Hilbert16.CleanRoom.Calculus.WindowServedBandReads
import Hilbert16.CleanRoom.Calculus.WindowSheetMarks
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.Calculus.WindowSolvedMemberAssembly
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The estimates on a fitted wide sheet

Each member uses the old reply on the literal reading family and the
finite cleaned replies on that same sheet. A common mark identifies
the seed germs. The paired column term reads the actual old sweeps.
Source: `03-separation.tex:91–124,149–172`;
`04-calculus.tex:42–77,223–241,494–537,839–855,1005–1086`.
-/
set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
open Hilbert16.OrdinaryPacketPackages (ProductRoom)

variable {Tag T₀ : Type} {m n n₀ k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q} {b₀ : Space n₀}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {Xw : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {C₀ : PacketCore T₀ F n₀ b₀} {Ko : PacketCore Tag F (n + q) (Fin.append b u)}
  {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ} {A₀ : ListAnswers (V.restrict frameCut) old g}
  {Gx : SheetGraph Xw L weight} {C' : PacketCore Gx.graph.Lift F n b} {X : SolvedMembers Gx.graph old C'}
  {V' : ServedChart C'} {g' : Fin v → PacketRequest m n k b → ℝ} {e : Fin v}

namespace MemberSetting

variable (M : MemberSetting (X.withOperandRoot true) e) (equation : Fin q → Fin v) (ctx : Fin v)

local notation "Jacobian" => limitJacobian P

local notation "needAt" => M.need Jacobian equation ctx
  (M.paidSymbolSet Jacobian) (M.paidSymbolSet_free Jacobian) (M.paidSymbolSet_band Jacobian)

local notation "pathMarks" => fun φ sign j => pathMark Gx.old S.context.firstBand φ sign j

local notation "safeAt" =>
  fun a c {_} A => oldSafeTimes A₀ Gx.wide.value (solvedColumnDetuning A₀ a) a c A

/-- The selected preparation supplies every old reading used in the
member reply on the actual wide graph branch. Whole-room rigidity
identifies the seed germs on the carried family. -/
theorem memberFittedPlanCentral (ρ : ℝ) (window : PacketRequest m n k b → ℝ)
    (anchors : PacketRegimeWitness C₀)
    (gShape : ∀ x Q Q', Q.SameGrowthShape Q' → g x Q = g x Q')
    (growthPrice : ∀ Q, g' e Q = M.growthPrice (limitJacobian P) equation ctx (M.paidSymbolSet (limitJacobian P))
      (M.paidSymbolSet_free (limitJacobian P)) (M.paidSymbolSet_band (limitJacobian P)) g (M.growthTails (limitJacobian P)).growthRequest Q)
    -- the sheets of the graph
    (rules : GraphRules Gx.graph) (erased : ∀ φ sign j, Gx.graph.erase (V'.mark φ sign j) = V.mark φ sign j)
    (markNames : V'.mark = pathMarks)
    (background : ∀ sign (j : Fin m), C'.background sign j j =
      (Gx.graph.atDepth sign j.castSucc).pullback Gx.graph.erase (S.context.background sign j j))
    (wideRoom : V'.chart.realDomain ⊆ Gx.wideChartCore.realDomain)
    (firstMarks : ∀ φ sign sign' (j : Fin m), j.val = 0 → V'.mark φ sign j = V'.mark φ sign' j)
    -- the equation members and the context member
    (atlasE : ∀ r, (old (equation r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (Dc : ProductRoom S.context) (ctxCore : (old ctx).core = Dc.core)
    {η : ℝ} (η0 : 0 < η) (regular : RegularBelow S Jacobian M.c₀ η)
    (ρ0 : 0 < ρ)
    (limitMargin : ∀ sign (w : ComplexSpace ((n + q) + k)),
      ordinaryPart (n + q) k w ∈ Metric.closedBall (Blueprint.complexify (Fin.append b u)) ρ →
        (∀ i, ordinaryPart (n + q) k w ∈ ((P.equation i).coefficient sign 0).domain) ∧
        ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - (limitJacobian P).symm.toContinuousLinearMap.comp
          ((fderiv ℝ (fun (y : ComplexSpace ((n + q) + k)) i => ((P.equation i).coefficient sign 0).value
            (ordinaryPart (n + q) k y)) w).comp (unknownInclusion n k q))‖ ≤ 1 / 2)
    (items : Fin v → PacketRequest m n k b) :
    ∃ (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ) (d : ℕ),
      (∀ x, (M.memberKept Jacobian equation ctx (M.paidSymbolSet Jacobian)
        (M.paidSymbolSet_free Jacobian) (M.paidSymbolSet_band Jacobian)).Holds (items e) x (need x)) ∧
      ∀ (fittedRooms : PacketRequest m n k b → ℕ → ℕ → A₀.Answer → Set (ComplexSpace n))
    (orders : PacketRequest m n k b → ℕ → ℕ → A₀.Answer → ℕ)
    (settled : PacketRequest m n k b → ℕ → ℕ → A₀.Answer → PacketRequest m n k b → Prop)
    (Admitted : PacketRequest m n k b → ℕ → ℕ → A₀.Answer → {c : PacketRequest m n k b} →
      {ι : Type} → ControlledPacketTests F b c ι → Prop)
    (serves : ∀ (Wi : PacketRequest m n k b) (d B : ℕ) (a : A₀.Answer), A₀.On a univ →
      (A₀.working a).controls.jetOrder ≤ B → (A₀.working a).controls.taylorOrder ≤ B →
      ∃ side : ℝ, ∀ c : PacketRequest m n k b, TrialControls Gx.graph (fittedRooms Wi d B a) (A₀.working a).controls side (orders Wi d B a) c → settled Wi d B a c →
        ∀ (ι : Type) (A : ControlledPacketTests F b c ι), A.InAngularRooms → V'.carrier.Carries A → Admitted Wi d B a A →
        ∃ Y : WindowSheetService Gx.graph V V'.mark Gx.wide.value Jacobian ρ (A₀.working a).controls A (d + 1),
          PreparedMemberReads (Y.withEqualMarks markNames) (X.clean e) e equation (needAt Wi d))
    (graphNear : ∀ Wi d B a, ∀ t ∈ fittedRooms Wi d B a, t ∈ Gx.graph.ordinary.complexDomain →
      Gx.graph.ordinary.complexInput t ∈ Metric.ball (Blueprint.complexify (Fin.append b u)) ρ),
        MemberPaysAtControlsFor (G := Gx.graph) A₀ V' Gx.wide.value g' safeAt (X.withOperandRoot true).atom
          e window items need level powers d fittedRooms orders settled Admitted False := by
  obtain ⟨need, level, powers, depth, holds, pay⟩ :=
    MemberSetting.memberPayPlanWithRoot true M Jacobian equation ctx ρ window False gShape growthPrice rules erased firstMarks atlasE Dc ctxCore
      η0 η0.le regular regular ρ0 limitMargin items
  refine ⟨need, level, powers, depth, holds, fun fittedRooms orders settled Admitted serves graphNear => ?_⟩
  refine pay fittedRooms orders settled Admitted
    (fun Wi a d {_ _ _} Y => PreparedMemberReads (Y.withEqualMarks markNames) (X.clean e) e equation (needAt Wi d))
    serves (fun _ _ _ {_ _ _} Y read => PreparedMemberReads.ordinaryAtMarks Y markNames read)
    (fun impossible => Bool.noConfusion impossible) ?_ graphNear ?_ ?_
  · intro Wi d a on c ι A Y read
    exact PreparedMemberReads.trimmedOriginalAtMarks Y markNames read (memberSymbolAsk (M.β Jacobian) (M.oldItems Jacobian) Wi)
  · intro Wi lists c ι A _ carried seed _
    exact Gx.solvedMemberGerms (X.withOperandRoot true) V' background markNames wideRoom (fun _ => lists) e A carried seed
  · intro Wi d a on request δ δ0 lists c ι A _ _ Y seed read Hp Hs commonPrior commonSheet K p K0 prior marked
    obtain ⟨H, price, common, positive, quiet⟩ :=
      PreparedMemberReads.quietWithinAtMarks Y markNames read anchors on erased atlasE Dc ctxCore
        request commonSheet commonPrior marked K0 prior (fun i => (seed i).lift) δ0
    exact ⟨H, price, common, positive, fun i u good sign j z below ready point off expensive =>
      quiet i u good sign j z below ready point off expensive⟩

/-- Use the fixed preparation of each selected finite request. -/
theorem memberPaysOn_of_fittedCentralWindow (ρ : ℝ) (window : PacketRequest m n k b → ℝ)
    (fittedRooms : PacketRequest m n k b → ℕ → ℕ → A₀.Answer → Set (ComplexSpace n))
    (orders : PacketRequest m n k b → ℕ → ℕ → A₀.Answer → ℕ)
    (settled : PacketRequest m n k b → ℕ → ℕ → A₀.Answer → PacketRequest m n k b → Prop) (anchors : PacketRegimeWitness C₀)
    (Admitted : PacketRequest m n k b → ℕ → ℕ → A₀.Answer → {c : PacketRequest m n k b} →
      {ι : Type} → ControlledPacketTests F b c ι → Prop)
    (gShape : ∀ x Q Q', Q.SameGrowthShape Q' → g x Q = g x Q')
    (growthPrice : ∀ Q, g' e Q = M.growthPrice (limitJacobian P) equation ctx (M.paidSymbolSet (limitJacobian P))
      (M.paidSymbolSet_free (limitJacobian P)) (M.paidSymbolSet_band (limitJacobian P)) g (M.growthTails (limitJacobian P)).growthRequest Q)
    -- the sheets of the graph
    (rules : GraphRules Gx.graph) (erased : ∀ φ sign j, Gx.graph.erase (V'.mark φ sign j) = V.mark φ sign j)
    (markNames : V'.mark = pathMarks)
    (background : ∀ sign (j : Fin m), C'.background sign j j =
      (Gx.graph.atDepth sign j.castSucc).pullback Gx.graph.erase (S.context.background sign j j))
    (wideRoom : V'.chart.realDomain ⊆ Gx.wideChartCore.realDomain)
    (serves : ∀ (Wi : PacketRequest m n k b) (d B : ℕ) (a : A₀.Answer), A₀.On a univ →
      (A₀.working a).controls.jetOrder ≤ B → (A₀.working a).controls.taylorOrder ≤ B →
      ∃ side : ℝ, ∀ c : PacketRequest m n k b, TrialControls Gx.graph (fittedRooms Wi d B a) (A₀.working a).controls side (orders Wi d B a) c → settled Wi d B a c →
        ∀ (ι : Type) (A : ControlledPacketTests F b c ι), A.InAngularRooms → V'.carrier.Carries A → Admitted Wi d B a A →
        ∃ Y : WindowSheetService Gx.graph V V'.mark Gx.wide.value Jacobian ρ (A₀.working a).controls A (d + 1),
          PreparedMemberReads (Y.withEqualMarks markNames) (X.clean e) e equation (needAt Wi d))
    (firstMarks : ∀ φ sign sign' (j : Fin m), j.val = 0 → V'.mark φ sign j = V'.mark φ sign' j)
    -- the equation members and the context member
    (atlasE : ∀ r, (old (equation r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (Dc : ProductRoom S.context) (ctxCore : (old ctx).core = Dc.core)
    {η : ℝ} (η0 : 0 < η) (regular : RegularBelow S Jacobian M.c₀ η)
    (ρ0 : 0 < ρ) (graphNear : ∀ Wi d B a, ∀ t ∈ fittedRooms Wi d B a, t ∈ Gx.graph.ordinary.complexDomain →
      Gx.graph.ordinary.complexInput t ∈ Metric.ball (Blueprint.complexify (Fin.append b u)) ρ)
    (limitMargin : ∀ sign (w : ComplexSpace ((n + q) + k)),
      ordinaryPart (n + q) k w ∈ Metric.closedBall (Blueprint.complexify (Fin.append b u)) ρ →
        (∀ i, ordinaryPart (n + q) k w ∈ ((P.equation i).coefficient sign 0).domain) ∧
        ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - (limitJacobian P).symm.toContinuousLinearMap.comp
          ((fderiv ℝ (fun (y : ComplexSpace ((n + q) + k)) i => ((P.equation i).coefficient sign 0).value
            (ordinaryPart (n + q) k y)) w).comp (unknownInclusion n k q))‖ ≤ 1 / 2)
    : MemberPaysOnWithControlsFor (G := Gx.graph) A₀ V' Gx.wide.value g' safeAt (X.withOperandRoot true).atom e
      (M.memberKept Jacobian equation ctx (M.paidSymbolSet Jacobian)
        (M.paidSymbolSet_free Jacobian) (M.paidSymbolSet_band Jacobian)) window fittedRooms orders settled Admitted False := by
  intro items
  obtain ⟨need, level, powers, depth, holds, pay⟩ :=
    M.memberFittedPlanCentral equation ctx ρ window anchors gShape growthPrice rules erased markNames background wideRoom
      firstMarks atlasE Dc ctxCore η0 regular ρ0 limitMargin items
  exact ⟨need, level, powers, depth, holds, pay fittedRooms orders settled Admitted serves graphNear⟩

end MemberSetting

#print axioms MemberSetting.memberFittedPlanCentral
#print axioms MemberSetting.memberPaysOn_of_fittedCentralWindow

end Hilbert16.CleanRoom.Series
