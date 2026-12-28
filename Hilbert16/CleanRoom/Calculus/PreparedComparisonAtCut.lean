import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularReadLeads
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.FirstBandRoots
import Hilbert16.CleanRoom.Calculus.GraphProductRoom
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedBeforeFringe
import Hilbert16.CleanRoom.Calculus.PreparedRoomSheetPlan
import Hilbert16.CleanRoom.Calculus.RecordedComparisonBackstep
import Hilbert16.CleanRoom.Calculus.RecordedComparisonRealColumns
import Hilbert16.CleanRoom.Calculus.RecordedPathComparison
import Hilbert16.CleanRoom.Calculus.RoomFamilySheets
import Hilbert16.CleanRoom.Calculus.SheetComparisonRequestRoom
import Hilbert16.CleanRoom.Calculus.SheetFamily
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.RequestRooms.AngularRooms
/-! # Comparison on a prepared reading family
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77,223–241,675–687,795–1004`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SheetGraph

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {W : WideChart S.context} {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- Select the working request and its reserve before receiving the
reading family. The selected family is served on its whole reading range
when its earlier reference retains its seams and its side powers fit. -/
theorem exists_preparedComparisonAtCut_onFamily_at_rate (G : SheetGraph X L weight) (weight0 : 0 ≤ weight)
    (reads : ∀ c, ChartReadLeads (S.tuple.core c) W.chart G.power G.old)
    {broad identify : ℕ} (broad0 : G.order + 3 ≤ broad) (identify0 : broad ≤ identify)
    (accuracy r T : ℕ) :
    ∃ (ceiling : Fin m → ℝ), (∀ j, 0 < ceiling j) ∧ ∃ reserve : ℝ, 0 ≤ reserve ∧
      ∀ demand : PacketRequest m n k b, OrdinaryRequirementsAtGerm demand →
        (∀ word ∈ demand.derivatives, word.length ≤ T) →
        (∀ j, demand.maximumJoinEpsilon j ≤ ceiling j) →
        ∃ (Q : PacketRequest m n k b) (N : ℕ),
          ComparisonRequestPrepared G.graph identify demand Q accuracy N r ∧ Q.backstep = demand.backstep ∧
          ∀ (ι : Type) (A : ControlledPacketTests F b Q ι), AdmittedFamily G.branch A →
            (∀ i, (A.test i).geometry.sidePower ≤ G.outer) →
            ∀ {nonnegative : 0 ≤ reserve} (earlier : PreparedBeforeData A reserve nonnegative),
            earlier.RetainsFringe →
            ∃ (far : RateThreshold m) (radius C c : ℝ) (small : ℝ → VanishingModulus),
              CommonFar A far ∧ 0 < radius ∧ 0 < C ∧ 0 < c ∧
              ∀ c' : ℝ, c' ≤ c → ComparisonFamilyServed G.graph broad N r A far
                (fun i => G.comparisonMarking.band (A.test i))
                (fun i => G.comparisonMarking.terminal (A.test i)) radius C c' small := by
  let N := identify + accuracy + G.centre.broad + r + 1
  let M := N + T
  have two : 2 ≤ G.sidePower := (G.outer_large.trans G.outer_side).le
  obtain ⟨cap, cap0, reserve, reserve0, roomSheets⟩ :=
    exists_preparedRoomSheetPlan X S.contextData.regime G.room G.wide reads G.serve
      (J := G.order) le_rfl G.sharp G.scheme G.exponent G.fine G.centred
      (broad := broad) (N := N) broad0 (by dsimp [N]; omega) (by dsimp [N]; omega)
      (M := M) (by dsimp [M, N]; omega) weight0 G.outer_side G.side_top two G.outer_power
      Finset.univ (productSet G.box (farFree F G.level)) G.wideTagged
  let ceiling (j : Fin m) : ℝ := cap j / 4
  have ceiling0 (j : Fin m) : 0 < ceiling j := div_pos (cap0 j) four_pos
  have capped (j : Fin m) : 4 * ceiling j ≤ cap j := by dsimp [ceiling]; linarith
  obtain ⟨U, realJets, openU, baseU, _, realColumns⟩ :=
    G.exists_comparisonRealColumns X.reads S.contextData.regime N
  refine ⟨ceiling, ceiling0, reserve, reserve0, fun demand germ lengths angles => ?_⟩
  obtain ⟨V, side, join, jets, ρ, openV, baseV, join0, ρ0, sheets⟩ :=
    roomSheets demand.backstep ceiling0 capped
  let orders := max jets realJets
  obtain ⟨room, prepared, inBox, limit, jet, taylor, sideQ⟩ := G.exists_preparedComparisonRoom
    demand germ (N := N) (r := r) (accuracy := accuracy) (identify := identify)
    (by dsimp [N]; omega) (by dsimp [N]; omega) orders side (openV.inter openU) ⟨baseV, baseU⟩ ρ0
  let Q := workingRequestIn demand room side (max (N + r + 2) orders) (max N orders)
  refine ⟨Q, N, prepared, rfl, fun ι A admitted powers nonnegative earlier fringe => ?_⟩
  obtain ⟨angular, _, controlled, references, free, tuned, slow, _, _⟩ := admitted
  have fam : G.Family A := ⟨tuned, references, free, angular, controlled, powers⟩
  have fitV : G.InBox Q V := fun x hx => ⟨(inBox x hx).1.1, (inBox x hx).2⟩
  have fitU (x : Space n) (hx : Blueprint.complexify x ∈ Q.ordinary.larger) : x ∈ U :=
    (inBox x hx).1.2
  obtain ⟨radius, C, c, rad0, C0, c0, recorded⟩ := sheets A earlier le_rfl sideQ
    (fun j => (angles j).trans ((join0 j).2 (Finset.mem_univ _)))
    ((le_max_left _ _).trans jet) ((le_max_left _ _).trans taylor) tuned controlled slow powers fringe
  obtain ⟨D, small, farR, D0, commonR, cols⟩ := realColumns A
    ((le_max_right _ _).trans jet) ((le_max_right _ _).trans taylor) tuned fitU
  have words : ∀ word ∈ Q.derivatives, word.length ≤ M := fun word mem =>
    (lengths word mem).trans (Nat.le_add_left _ _)
  have enough : N + r + 2 ≤ Q.jetOrder := prepared.2.2.1.2.2.1
  obtain ⟨far, K, common, K0, served⟩ :=
    fam.comparisonServed_of_roomSheets_at_rate (r := r) fitV recorded (H := ⟨[]⟩)
      (fun _ h => False.elim (List.not_mem_nil h)) comparisonSheetCoverage_at_cut C0 D0 commonR cols
      words (by dsimp [N]; omega) (Nat.le_add_right _ _)
      (by omega) prepared.2.2.1.2.2.2 limit
  exact ⟨far, radius, K, c, small, common, rad0, K0, c0, served⟩

/-- Select the working request and its reserve before receiving the
reading family. The selected family is served on its whole reading range
when its earlier reference retains its seams and its side powers fit. -/
theorem exists_preparedComparisonAtCut_onFamily (G : SheetGraph X L weight) (weight0 : 0 ≤ weight)
    (reads : ∀ c, ChartReadLeads (S.tuple.core c) W.chart G.power G.old)
    {broad identify : ℕ} (broad0 : G.order + 3 ≤ broad) (identify0 : broad ≤ identify)
    (accuracy r T : ℕ) :
    ∃ (ceiling : Fin m → ℝ), (∀ j, 0 < ceiling j) ∧ ∃ reserve : ℝ, 0 ≤ reserve ∧
      ∀ demand : PacketRequest m n k b, OrdinaryRequirementsAtGerm demand →
        (∀ word ∈ demand.derivatives, word.length ≤ T) →
        (∀ j, demand.maximumJoinEpsilon j ≤ ceiling j) →
        ∃ (Q : PacketRequest m n k b) (N : ℕ),
          ComparisonRequestPrepared G.graph identify demand Q accuracy N r ∧ Q.backstep = demand.backstep ∧
          ∀ (ι : Type) (A : ControlledPacketTests F b Q ι), AdmittedFamily G.branch A →
            (∀ i, (A.test i).geometry.sidePower ≤ G.outer) →
            ∀ {nonnegative : 0 ≤ reserve} (earlier : PreparedBeforeData A reserve nonnegative),
            earlier.RetainsFringe →
            ∃ (far : RateThreshold m) (radius C c : ℝ) (small : ℝ → VanishingModulus),
              CommonFar A far ∧ 0 < radius ∧ 0 < C ∧ 0 < c ∧
              ComparisonFamilyServed G.graph broad N r A far
                (fun i => G.comparisonMarking.band (A.test i))
                (fun i => G.comparisonMarking.terminal (A.test i)) radius C c small := by
  obtain ⟨ceiling, positive, reserve, nonnegative, plan⟩ :=
    G.exists_preparedComparisonAtCut_onFamily_at_rate weight0 reads broad0 identify0 accuracy r T
  refine ⟨ceiling, positive, reserve, nonnegative, fun demand germ lengths angles => ?_⟩
  obtain ⟨Q, N, prepared, back, serve⟩ := plan demand germ lengths angles
  refine ⟨Q, N, prepared, back, fun ι A admitted powers reserve0 earlier fringe => ?_⟩
  obtain ⟨far, radius, C, c, small, common, radius0, C0, c0, served⟩ :=
    serve ι A admitted powers earlier fringe
  exact ⟨far, radius, C, c, small, common, radius0, C0, c0, served c le_rfl⟩

/-- The selected reading family itself supplies the graph evaluation. -/
theorem exists_preparedComparisonAtCut (G : SheetGraph X L weight) (weight0 : 0 ≤ weight)
    (reads : ∀ c, ChartReadLeads (S.tuple.core c) W.chart G.power G.old)
    {broad identify : ℕ} (broad0 : G.order + 3 ≤ broad) (identify0 : broad ≤ identify)
    (accuracy r T : ℕ) :
    ∃ (ceiling : Fin m → ℝ), (∀ j, 0 < ceiling j) ∧ ∃ reserve : ℝ, 0 ≤ reserve ∧
      ∀ demand : PacketRequest m n k b, OrdinaryRequirementsAtGerm demand →
        (∀ word ∈ demand.derivatives, word.length ≤ T) →
        (∀ j, demand.maximumJoinEpsilon j ≤ ceiling j) →
        ∃ (Q : PacketRequest m n k b) (N : ℕ),
          ComparisonRequestPrepared G.graph identify demand Q accuracy N r ∧ Q.backstep = demand.backstep ∧
          ∀ (ι : Type) (A : ControlledPacketTests F b Q ι), AdmittedFamily G.branch A →
            (∀ i, (A.test i).geometry.sidePower ≤ G.outer) →
            ∀ {nonnegative : 0 ≤ reserve} (earlier : PreparedBeforeData A reserve nonnegative),
            earlier.RetainsFringe →
            ∃ (far : RateThreshold m) (radius C c : ℝ) (small : ℝ → VanishingModulus)
              (eval : GraphEvaluationFamily G.actual.problem.sourceDomain S.context.freeDomain A far),
              CommonFar A far ∧ 0 < radius ∧ 0 < C ∧ 0 < c ∧
              ComparisonFamilyServed G.graph broad N r eval.actual far
                (fun i => G.comparisonMarking.band (A.test i))
                (fun i => G.comparisonMarking.terminal (A.test i)) radius C c small := by
  obtain ⟨ceiling, ceiling0, reserve, reserve0, chooseRequest⟩ :=
    G.exists_preparedComparisonAtCut_onFamily weight0 reads broad0 identify0 accuracy r T
  refine ⟨ceiling, ceiling0, reserve, reserve0, fun demand germ lengths angles => ?_⟩
  obtain ⟨Q, N, prepared, back, serve⟩ := chooseRequest demand germ lengths angles
  refine ⟨Q, N, prepared, back, fun ι A admitted powers nonnegative earlier fringe => ?_⟩
  obtain ⟨far, radius, C, c, small, common, rad0, C0, c0, served⟩ := serve ι A admitted powers earlier fringe
  let eval : GraphEvaluationFamily G.actual.problem.sourceDomain S.context.freeDomain A far :=
    ⟨A, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => le_rfl,
      fun _ _ _ _ => rfl, fun _ _ target => target.1⟩
  exact ⟨far, radius, C, c, small, eval, common, rad0, C0, c0, served⟩

#print axioms exists_preparedComparisonAtCut_onFamily_at_rate
#print axioms exists_preparedComparisonAtCut_onFamily
#print axioms exists_preparedComparisonAtCut

end Hilbert16.CleanRoom.SheetGraph
