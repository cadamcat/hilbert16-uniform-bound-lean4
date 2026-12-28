import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularReadLeads
import Hilbert16.CleanRoom.Calculus.ComparisonFamilySum
import Hilbert16.CleanRoom.Calculus.ComparisonFreeLogIdentity
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.ControlledFamilySum
import Hilbert16.CleanRoom.Calculus.EvaluationFamilySum
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LoweredFamily
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedBeforeFringe
import Hilbert16.CleanRoom.Calculus.PreparedBeforeNextFringe
import Hilbert16.CleanRoom.Calculus.PreparedBeforeReserve
import Hilbert16.CleanRoom.Calculus.PreparedBeforeTransport
import Hilbert16.CleanRoom.Calculus.PreparedComparisonAtCut
import Hilbert16.CleanRoom.Calculus.PreparedComparisonTerminal
import Hilbert16.CleanRoom.Calculus.PreparedLoweredFamily
import Hilbert16.CleanRoom.Calculus.PreparedTerminalFamily
import Hilbert16.CleanRoom.Calculus.RecordedComparisonEvaluation
import Hilbert16.CleanRoom.Calculus.RecordedPathComparison
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowComparisonAdmission
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # Prepared comparison with varying side powers
Source: 04-calculus.tex:36–77,662–709,795–1004.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SheetGraph

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {W : WideChart S.context} {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- At each demand choose the working request before reading a family.
The low-power comparison uses its earlier reference at the requested reserve. -/
def PreparedComparisonOnLowPowers (G : SheetGraph X L weight)
    (admission : ∀ {Q : PacketRequest m n k b} {ι : Type}, ControlledPacketTests F b Q ι → Prop)
    (broad identify accuracy r T : ℕ) : Prop :=
    ∃ (ceiling : Fin m → ℝ), (∀ j, 0 < ceiling j) ∧ ∃ reserve : ℝ, 0 ≤ reserve ∧
      ∀ demand : PacketRequest m n k b, OrdinaryRequirementsAtGerm demand →
        (∀ word ∈ demand.derivatives, word.length ≤ T) →
        (∀ j, demand.maximumJoinEpsilon j ≤ ceiling j) →
        ∃ (Q : PacketRequest m n k b) (N : ℕ),
          ComparisonRequestPrepared G.graph identify demand Q accuracy N r ∧ Q.backstep = demand.backstep ∧
          ∀ (ι : Type) (A : ControlledPacketTests F b Q ι), admission A →
            (∀ i, (A.test i).geometry.sidePower ≤ G.outer) →
            ∀ {nonnegative : 0 ≤ reserve} (earlier : PreparedBeforeData A reserve nonnegative),
            earlier.RetainsFringe →
            ∃ (far : RateThreshold m) (radius C c : ℝ) (small : ℝ → VanishingModulus),
              CommonFar A far ∧ 0 < radius ∧ 0 < C ∧ 0 < c ∧
              ∀ c' : ℝ, c' ≤ c → ComparisonFamilyServed G.graph broad N r A far
                (fun i => G.comparisonMarking.band (A.test i))
                (fun i => G.comparisonMarking.terminal (A.test i)) radius C c' small

/-- One comparison request serves its prepared families at all side powers. -/
def PreparedMixedComparison (G : SheetGraph X L weight)
    (admission : ∀ {Q : PacketRequest m n k b} {ι : Type}, ControlledPacketTests F b Q ι → Prop)
    (broad identify accuracy r T : ℕ) : Prop :=
    ∃ (ceiling : Fin m → ℝ), (∀ j, 0 < ceiling j) ∧ ∃ reserve : ℝ, 0 ≤ reserve ∧
      ∀ demand : PacketRequest m n k b, OrdinaryRequirementsAtGerm demand →
        (∀ word ∈ demand.derivatives, word.length ≤ T) →
        (∀ j, demand.maximumJoinEpsilon j ≤ ceiling j) →
        ∃ (Q : PacketRequest m n k b) (N : ℕ),
          ComparisonRequestPrepared G.graph identify demand Q accuracy N r ∧ Q.backstep = demand.backstep ∧
          ∀ (ι : Type) (A : ControlledPacketTests F b Q ι), admission A →
            PreparedBefore A reserve →
            ∃ (far : RateThreshold m) (radius C c : ℝ) (small : ℝ → VanishingModulus)
              (eval : GraphEvaluationFamily G.actual.problem.sourceDomain S.context.freeDomain A far),
              CommonFar A far ∧ 0 < radius ∧ 0 < C ∧ 0 < c ∧
              ComparisonFamilyServed G.graph broad N r eval.actual far
                (fun i => G.comparisonMarking.band (A.test i))
                (fun i => G.comparisonMarking.terminal (A.test i)) radius C c small

private def AdmissionWithDecay (G : SheetGraph X L weight) (wholeForward : Prop)
    {Q : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b Q ι) : Prop :=
  WindowAdmittedFamily G.branch A ∧ (wholeForward → SlowForward A)

private theorem AdmissionWithDecay.reindex {G : SheetGraph X L weight} {wholeForward : Prop}
    {Q : PacketRequest m n k b} {ι κ : Type} {A : ControlledPacketTests F b Q ι}
    (admitted : G.AdmissionWithDecay wholeForward A) (index : κ → ι) :
    G.AdmissionWithDecay wholeForward (A.reindex index) := by
  refine ⟨admitted.1.reindex index, fun h => ?_⟩
  obtain ⟨μ, slow⟩ := admitted.2 h
  exact ⟨μ, fun i => slow (index i)⟩

private theorem assemblePreparedComparisonMixed (G : SheetGraph X L weight)
    {broad identify accuracy r T : ℕ} (identify7 : 7 ≤ identify) (wholeForward : Prop)
    (lower : G.PreparedComparisonOnLowPowers (fun A => G.AdmissionWithDecay wholeForward A)
      broad identify accuracy r T) :
    G.PreparedMixedComparison (fun A => G.AdmissionWithDecay wholeForward A) broad identify accuracy r T := by
  classical
  obtain ⟨ceiling, ceiling0, reserve, reserve0, chooseRequest⟩ :=
    lower
  refine ⟨ceiling, ceiling0, reserve + 2, add_nonneg reserve0 (by norm_num), fun demand germ lengths angles => ?_⟩
  obtain ⟨Q, N, prepared, back, serve⟩ := chooseRequest demand germ lengths angles
  refine ⟨Q, N, prepared, back, fun ι A admitted ready => ?_⟩
  obtain ⟨_, ⟨earlier⟩⟩ := ready
  let Low := {i : ι // (A.test i).geometry.sidePower ≤ G.outer}
  let High := {i : ι // G.outer < (A.test i).geometry.sidePower}
  let A₁ := A.reindex (fun i : Low => i.val)
  let A₂ := A.reindex (fun i : High => i.val)
  have admitted₁ : G.AdmissionWithDecay wholeForward A₁ := admitted.reindex (fun i : Low => i.val)
  have admitted₂ : G.AdmissionWithDecay wholeForward A₂ := admitted.reindex (fun i : High => i.val)
  let earlier₁ := earlier.reindex (fun i : Low => i.val)
  let earlier₂ := earlier.reindex (fun i : High => i.val)
  let shape := LeftSlack.blockShape_of_saturated S.contextData.regime.flag_saturated
  have low : ∃ (far : RateThreshold m) (radius C c : ℝ) (small : ℝ → VanishingModulus)
      (eval : GraphEvaluationFamily G.actual.problem.sourceDomain S.context.freeDomain A₁ far),
      CommonFar A₁ far ∧ 0 < radius ∧ 0 < C ∧ 0 < c ∧ eval.KeepsComparisons ∧
        ∀ c' : ℝ, c' ≤ c → ComparisonFamilyServed G.graph broad N r eval.actual far
          (fun i => G.comparisonMarking.band (A₁.test i))
          (fun i => G.comparisonMarking.terminal (A₁.test i)) radius C c' small := by
    by_cases retained : ∀ j : Fin m, j.val + 1 = m → j ∈ Q.retainedJoins
    · let short := earlier₁.smallerReserve reserve0 (le_add_of_nonneg_right (by norm_num))
      obtain ⟨far, radius, C, c, small, common, radius0, C0, c0, served⟩ :=
        serve Low A₁ admitted₁ (fun i => i.property) short (short.retainsFringe_of_terminal_retained retained)
      let eval : GraphEvaluationFamily G.actual.problem.sourceDomain S.context.freeDomain A₁ far :=
        ⟨A₁, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => le_rfl,
          fun _ _ _ _ => rfl, fun _ _ target => target.1⟩
      exact ⟨far, radius, C, c, small, eval, common, radius0, C0, c0, ⟨rfl, fun _ _ _ _ => rfl⟩, served⟩
    · have unretained : ∀ j : Fin m, j.val + 1 = m → j ∉ Q.retainedJoins := by
        intro j last held
        apply retained
        intro l lastL
        have eq : l = j := Fin.ext (by omega)
        exact eq.symm ▸ held
      obtain ⟨gate, B, commonGate, admittedB, slowB, powersB, threshold, keeps, starts, preparedB, fringe, _⟩ :=
        earlier₁.exists_terminalWindowFamily reserve0 shape admitted₁.1 unretained
      obtain ⟨far, radius, C, c, small, common, radius0, C0, c0, served⟩ :=
        serve Low B ⟨admittedB, fun h => slowB (admitted₁.2 h)⟩ (fun i => (powersB i).trans_le i.property) preparedB fringe
      obtain ⟨far', eval, common', keeps', pay⟩ :=
        comparisonEvaluation_of_keeps_at_rates (G := G) keeps threshold commonGate starts common
          (rates := Iic c) served
      exact ⟨far', radius, C, c, small, eval, common', radius0, C0, c0, keeps', pay⟩
  obtain ⟨far₁, radius₁, C₁, c₁, small₁, V₁, common₁, radius₁0, C₁0, c₁0, keeps₁, serves₁⟩ := low
  obtain ⟨deep, _, jet, taylor⟩ := prepared.2.2.1
  have enough : 7 ≤ Q.taylorOrder := by omega
  obtain ⟨gate₂, Y₂, commonGate₂, admittedY₂, slowY₂, keepsY₂, powers₂, prepared₂, fringe₂⟩ :=
    G.exists_loweredPreparedWindowFamily A₂ (by omega) enough shape admitted₂.1
      (fun i => i.property) reserve0 earlier₂
  obtain ⟨farRead₂, radius₂, C₂, c₂, small₂, commonRead₂, radius₂0, C₂0, c₂0, read₂⟩ :=
    serve High Y₂.actual ⟨admittedY₂, fun h => slowY₂ (admitted₂.2 h)⟩ (fun i => (powers₂ i).trans_le G.outer_large.le) prepared₂ fringe₂
  let far₂ : RateThreshold m := ⟨gate₂.comparisons ++ farRead₂.comparisons⟩
  let V₂ := Y₂.appendFar keepsY₂ farRead₂
  have keeps₂ : V₂.KeepsComparisons := ⟨keepsY₂.threshold, keepsY₂.eval_eq⟩
  have band₂ (i : High) : G.comparisonMarking.band (Y₂.actual.test i) = G.comparisonMarking.band (A₂.test i) := by
    change pathMark G.old S.context.firstBand (Y₂.actual.test i).path.freeLog =
      pathMark G.old S.context.firstBand (A₂.test i).path.freeLog
    rw [Y₂.freeLog_eq i]
  have serves₂ (c' : ℝ) (hle : c' ≤ c₂) :
      ComparisonFamilyServed G.graph broad N r V₂.actual far₂
        (fun i => G.comparisonMarking.band (A₂.test i))
        (fun i => G.comparisonMarking.terminal (A₂.test i)) radius₂ C₂ c' small₂ := by
    have pay := (read₂ c' hle).mono_far (far' := far₂) fun _ _ paid e he =>
      paid e (List.mem_append_right _ he)
    rw [show (fun i => G.comparisonMarking.band (A₂.test i)) =
      (fun i => G.comparisonMarking.band (Y₂.actual.test i)) from funext fun i => (band₂ i).symm]
    exact pay
  let c := min c₁ c₂
  let index (i : ι) : Low ⊕ High :=
    if h : (A.test i).geometry.sidePower ≤ G.outer then .inl ⟨i, h⟩ else .inr ⟨i, lt_of_not_ge h⟩
  have readTest (i : ι) : A.test i = (sumControlledFamilies A₁ A₂ rfl).test (index i) := by
    by_cases h : (A.test i).geometry.sidePower ≤ G.outer
    · simp only [index, dif_pos h] <;> rfl
    · simp only [index, dif_neg h] <;> rfl
  let total := V₁.sum V₂ rfl keeps₁ keeps₂
  let V := total.reindexOn index readTest rfl
  have pay := ((serves₁ c (min_le_left _ _)).sum
    (keeps₂.threshold.trans keeps₁.threshold.symm) (serves₂ c (min_le_right _ _))).reindex index
  have band (i : ι) : Sum.elim (fun a => G.comparisonMarking.band (A₁.test a))
      (fun a => G.comparisonMarking.band (A₂.test a)) (index i) = G.comparisonMarking.band (A.test i) := by
    rw [readTest i]
    cases index i <;> rfl
  have terminal (i : ι) : Sum.elim (fun a => G.comparisonMarking.terminal (A₁.test a))
      (fun a => G.comparisonMarking.terminal (A₂.test a)) (index i) = G.comparisonMarking.terminal (A.test i) := by
    rw [readTest i]
    cases index i <;> rfl
  rw [funext band, funext terminal] at pay
  have common₂ : CommonFar A far₂ := commonGate₂.append commonRead₂
  exact ⟨_, min radius₁ radius₂, max C₁ C₂, c, _, V, (show CommonFar A far₁ from common₁).append common₂,
    lt_min radius₁0 radius₂0, C₁0.trans_le (le_max_left _ _), lt_min c₁0 c₂0, pay⟩


/-- After selecting the working request and its reserve, all admitted
families with that preparation have a comparison on the recorded graph.
The members above the outer side power are evaluated in rooms of power two. -/
theorem exists_preparedComparisonMixed (G : SheetGraph X L weight) (weight0 : 0 ≤ weight)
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
            PreparedBefore A reserve →
            ∃ (far : RateThreshold m) (radius C c : ℝ) (small : ℝ → VanishingModulus)
              (eval : GraphEvaluationFamily G.actual.problem.sourceDomain S.context.freeDomain A far),
              CommonFar A far ∧ 0 < radius ∧ 0 < C ∧ 0 < c ∧
              ComparisonFamilyServed G.graph broad N r eval.actual far
                (fun i => G.comparisonMarking.band (A.test i))
                (fun i => G.comparisonMarking.terminal (A.test i)) radius C c small := by
  have lower : G.PreparedComparisonOnLowPowers (fun A => G.AdmissionWithDecay True A) broad identify accuracy r T := by
    obtain ⟨ceiling, ceiling0, reserve, reserve0, working⟩ :=
      G.exists_preparedComparisonAtCut_onFamily_at_rate weight0 reads broad0 identify0 accuracy r T
    refine ⟨ceiling, ceiling0, reserve, reserve0, fun demand germ words angles => ?_⟩
    obtain ⟨Q, N, prepared, back, serve⟩ := working demand germ words angles
    exact ⟨Q, N, prepared, back, fun ι A admitted => serve ι A (admitted.1.withSlow (admitted.2 trivial))⟩
  have identify7 : 7 ≤ identify := by have sharp := G.sharp; omega
  obtain ⟨ceiling, ceiling0, reserve, reserve0, working⟩ := G.assemblePreparedComparisonMixed identify7 True lower
  refine ⟨ceiling, ceiling0, reserve, reserve0, fun demand germ words angles => ?_⟩
  obtain ⟨Q, N, prepared, back, serve⟩ := working demand germ words angles
  exact ⟨Q, N, prepared, back, fun ι A admitted => serve ι A ⟨admitted.window, fun _ => admitted.2.2.2.2.2.2.1⟩⟩

/-- The window-controlled low-power comparison serves mixed powers using
its own terminal rejoin and a selected power-two evaluation family. -/
theorem exists_preparedComparisonWindowMixed_of_lowPowers (G : SheetGraph X L weight)
    {broad identify accuracy r T : ℕ} (identify7 : 7 ≤ identify)
    (lower : G.PreparedComparisonOnLowPowers (fun A => WindowAdmittedFamily G.branch A) broad identify accuracy r T) :
    G.PreparedMixedComparison (fun A => WindowAdmittedFamily G.branch A) broad identify accuracy r T := by
  have low : G.PreparedComparisonOnLowPowers (fun A => G.AdmissionWithDecay False A) broad identify accuracy r T := by
    obtain ⟨ceiling, ceiling0, reserve, reserve0, working⟩ := lower
    refine ⟨ceiling, ceiling0, reserve, reserve0, fun demand germ words angles => ?_⟩
    obtain ⟨Q, N, prepared, back, serve⟩ := working demand germ words angles
    exact ⟨Q, N, prepared, back, fun ι A admitted => serve ι A admitted.1⟩
  obtain ⟨ceiling, ceiling0, reserve, reserve0, working⟩ := G.assemblePreparedComparisonMixed identify7 False low
  refine ⟨ceiling, ceiling0, reserve, reserve0, fun demand germ words angles => ?_⟩
  obtain ⟨Q, N, prepared, back, serve⟩ := working demand germ words angles
  exact ⟨Q, N, prepared, back, fun ι A admitted => serve ι A ⟨admitted, False.elim⟩⟩

#print axioms exists_preparedComparisonMixed
#print axioms exists_preparedComparisonWindowMixed_of_lowPowers

end Hilbert16.CleanRoom.SheetGraph
