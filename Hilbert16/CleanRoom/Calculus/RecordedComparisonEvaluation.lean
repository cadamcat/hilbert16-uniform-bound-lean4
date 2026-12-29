import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.CleanRoom.Calculus.EvaluationFamilySum
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.RecordedPathComparison
/-! # Evaluation families for the comparison of the recorded sheets
Source: `04-calculus.tex:46–77,795–812,839–855`.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch R.problem}
  {Q : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b Q ι}
  {graph : LiftedImplicitGraph S R branch} {far far' : RateThreshold m}
  {broad N r : ℕ} {radius C c : ℝ} {small : ℝ → VanishingModulus}
  {marks : ι → Bool → Fin m → graph.Lift} {terminal : ι → Bool → graph.Lift}

/-- A stronger numerical threshold preserves the comparison estimates. -/
theorem ComparisonFamilyServed.mono_far
    (served : ComparisonFamilyServed graph broad N r A far marks terminal radius C c small)
    (ready : ∀ i t, far'.Ready (A.test i).path t → far.Ready (A.test i).path t) :
    ComparisonFamilyServed graph broad N r A far' marks terminal radius C c small := by
  have target {i : ι} {z : ℂ} (h : ChartTarget S.context.freeDomain A far' i z) :
      ChartTarget S.context.freeDomain A far i z :=
    ⟨⟨h.1.1, h.1.2.1, ready i z.re h.1.2.2⟩, h.2⟩
  obtain ⟨real, root, ordinary, free, vertical, last, seam⟩ := served
  refine ⟨fun i sign t h => real i sign t (target h),
    fun i sign j z usable upward h => root i sign j z usable upward (target h),
    fun word mem ord i sign j z usable h => ordinary word mem ord i sign j z usable (target h),
    ?_, fun i sign j z usable upward h => vertical i sign j z usable upward (target h),
    fun i sign j z eq fringe h => last i sign j z eq fringe (target h),
    fun i sign j z fringe h => seam i sign j z fringe (target h)⟩
  intro word mem l first weight ε positive
  obtain ⟨H, common, decay⟩ := free word mem l first weight ε positive
  exact ⟨H, common, fun i sign j a z usable h => decay i sign j a z usable (target h)⟩

namespace SheetGraph

variable {W : WideChart S.context} {X : WideSquare S W}
  {L : OrdinaryImplicitLimit P} {weight : ℝ} {G : SheetGraph X L weight}

/-- If the chosen angular rooms preserve the reference data, one common
threshold serves both their start condition and the recorded sheet estimates. -/
theorem comparisonEvaluation_of_keeps_at_rates {B : ControlledPacketTests F b Q ι}
    (keeps : ∀ i, KeepsMember A i (B.test i)) (threshold : B.threshold = A.threshold)
    {H : RateThreshold m} (commonH : CommonFar A H)
    (starts : ∀ i t, (A.test i).workingAnchor - Q.backstep ≤ t → H.Ready (A.test i).path t →
      (B.test i).workingAnchor - Q.backstep ≤ t)
    (common : CommonFar B far)
    {rates : Set ℝ} (served : ∀ c ∈ rates, ComparisonFamilyServed G.graph broad N r B far
      (fun i => G.comparisonMarking.band (B.test i))
      (fun i => G.comparisonMarking.terminal (B.test i)) radius C c small) :
    ∃ (far' : RateThreshold m)
      (eval : GraphEvaluationFamily G.actual.problem.sourceDomain S.context.freeDomain A far'),
      CommonFar A far' ∧ eval.KeepsComparisons ∧
      ∀ c ∈ rates, ComparisonFamilyServed G.graph broad N r eval.actual far'
        (fun i => G.comparisonMarking.band (A.test i))
        (fun i => G.comparisonMarking.terminal (A.test i)) radius C c small := by
  let far' : RateThreshold m := ⟨H.comparisons ++ far.comparisons⟩
  let eval : GraphEvaluationFamily G.actual.problem.sourceDomain S.context.freeDomain A far' :=
    evaluationFamilyOfKeeps (branch := G.branch) A B keeps threshold _ _ far'
      (fun i t cut ready => starts i t cut fun e he => ready e (List.mem_append_left _ he))
  have band (i : ι) : G.comparisonMarking.band (B.test i) = G.comparisonMarking.band (A.test i) := by
    change pathMark G.old S.context.firstBand (B.test i).path.freeLog =
      pathMark G.old S.context.firstBand (A.test i).path.freeLog
    rw [(keeps i).free_log]
  refine ⟨far', eval, commonH.append (show CommonFar A far from common),
    ⟨threshold, fun i e t _ => congrFun ((keeps i).evaluate e) t⟩, fun c hc => ?_⟩
  have pay := (served c hc).mono_far (far' := far') fun _ _ ready e he => ready e (List.mem_append_right _ he)
  change ComparisonFamilyServed G.graph broad N r B far' _ _ _ _ _ _
  rw [show (fun i => G.comparisonMarking.band (A.test i)) = fun i => G.comparisonMarking.band (B.test i)
    from funext fun i => (band i).symm]
  exact pay

end SheetGraph

end Hilbert16.CleanRoom
