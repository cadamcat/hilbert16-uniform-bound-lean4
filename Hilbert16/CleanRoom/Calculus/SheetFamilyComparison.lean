import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTrialResidualBound
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FamilySheets
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.SheetClauses
import Hilbert16.CleanRoom.Calculus.SheetFamily
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SheetSeamClause
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # Comparison estimates for a family of recorded sheets

Combine the real, band and terminal estimates on a common far region.
Source: `04-calculus.tex:46–77,675–694,825–1004`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

namespace SheetGraph

variable {G : SheetGraph X L weight} {Q : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b Q ι} {V : Set (Space n)}
  {N broad M r : ℕ} {ρ broadRadius C p D : ℝ} {small : ℝ → VanishingModulus} {farR : RateThreshold m}

private theorem widenTubeBound {i : ι} {sign : Bool} {j : Fin m} {z : ℂ} {t : Tag} {K : ℝ}
    {value : ComplexSpace (n + k) → ComplexSpace q}
    (h : TubeRootAt G.branch (A.test i) sign j z t N broad broadRadius C value) (le : C ≤ K) :
    TubeRootAt G.branch (A.test i) sign j z t N broad broadRadius K value := by
  obtain ⟨equation, jacobian, trial, residual, root, chart, source, tube, linear, real,
    reference, anchor, height, trialBound, residualBound, germ⟩ := h
  exact ⟨equation, jacobian, trial, residual, root, chart, source, tube, linear, real,
    reference, anchor, height, trialBound.trans le, residualBound.trans le, germ⟩

private theorem target_of_ready {far far' : RateThreshold m} {i : ι} {z : ℂ}
    (h : ChartTarget S.context.freeDomain A far i z) (ready : far'.Ready (A.test i).path z.re) :
    ChartTarget S.context.freeDomain A far' i z :=
  ⟨⟨h.1.1, h.1.2.1, ready⟩, h.2⟩

/-- The recorded sheets serve the same family and threshold at every smaller seam exponent. -/
theorem Family.comparisonServed_at_rate (fam : G.Family A) (fit : G.InBox Q V)
    (sheets : FamilySheets G.branch W.chart G.room G.wide G.centre G.old G.tag V A
      weight G.sidePower N broad M ρ broadRadius C p)
    (C0 : 0 < C) (D0 : 0 < D) (commonR : CommonFar A farR)
    (columns : ∀ i t, (A.test i).workingAnchor - Q.backstep ≤ t → farR.Ready (A.test i).path t →
      ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Ioo t (t + δ), ∀ a, 0 < a → a ≤ N → ∀ l,
        ‖realJet a (fun s => (G.wide.value (packetRealSourcePath (A.test i) s) l : ℂ)) s‖ ≤ D ∧
        ∀ L', |t - (A.test i).path.anchor| ≤ L' →
          ‖realJet a (fun s => (G.wide.value (packetRealSourcePath (A.test i) s) l : ℂ)) s‖ ≤
            (small L').value t)
    (words : ∀ word ∈ Q.derivatives, word.length ≤ M)
    (order : r < N) (deep : N ≤ M) (jet : N ≤ Q.jetOrder) (taylor : N ≤ Q.taylorOrder)
    (limit : ∀ t ∈ Q.ordinary.larger, t ∈ L.complexDomain ∧
      L.complexInput t ∈ Metric.ball (Blueprint.complexify (Fin.append b u)) ρ) :
    ∃ (far : RateThreshold m) (K : ℝ), CommonFar A far ∧ 0 < K ∧
      ∀ c : ℝ, c ≤ p → ComparisonFamilyServed G.graph broad N r A far
        (fun i => pathMark G.old S.context.firstBand (A.test i).path.freeLog)
        (fun _ _ => (G.tag, none)) broadRadius K c small := by
  obtain ⟨farReal, realFar, real⟩ := fam.realClause fit sheets commonR D0 columns
  obtain ⟨farRoot, rootFar, root⟩ := fam.rootClause fit sheets
  obtain ⟨farOrdinary, ordinaryFar, ordinary⟩ := fam.ordinaryClause fit sheets words
  obtain ⟨E, farTaylor, _, taylorFar, vertical⟩ := fam.taylorClause fit sheets C0 order deep jet taylor
  obtain ⟨farSeam, seamFar, seams⟩ := fam.seamClause_withScale fit sheets words limit
  let far : RateThreshold m :=
    ⟨(((farReal.comparisons ++ farRoot.comparisons) ++ farOrdinary.comparisons) ++
      farTaylor.comparisons) ++ farSeam.comparisons⟩
  let K := max (max D (‖u‖ + G.actual.problem.radius)) (max C E)
  have oldK : C ≤ K := (le_max_left C E).trans (le_max_right _ _)
  have realK : max D (‖u‖ + G.actual.problem.radius) ≤ K := le_max_left _ _
  have taylorK : E ≤ K := (le_max_right C E).trans (le_max_right _ _)
  have split {i : ι} {z : ℂ} (h : ChartTarget S.context.freeDomain A far i z) :
      ChartTarget S.context.freeDomain A farReal i z ∧
      ChartTarget S.context.freeDomain A farRoot i z ∧
      ChartTarget S.context.freeDomain A farOrdinary i z ∧
      ChartTarget S.context.freeDomain A farTaylor i z ∧
      ChartTarget S.context.freeDomain A farSeam i z := by
    exact ⟨target_of_ready h (fun e he =>
        h.1.2.2 e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ he))))),
      target_of_ready h (fun e he =>
        h.1.2.2 e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he))))),
      target_of_ready h (fun e he =>
        h.1.2.2 e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he)))),
      target_of_ready h (fun e he =>
        h.1.2.2 e (List.mem_append_left _ (List.mem_append_right _ he))),
      target_of_ready h (fun e he => h.1.2.2 e (List.mem_append_right _ he))⟩
  refine ⟨far, K, (((realFar.append rootFar).append ordinaryFar).append taylorFar).append seamFar,
    C0.trans_le oldK, fun c rate => ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i sign t target
    obtain ⟨inside, mark, bounds⟩ := real i sign t (split target).1
    exact ⟨inside, mark, fun a high l =>
      ⟨(bounds a high l).1.trans realK, (bounds a high l).2⟩⟩
  · intro i sign j z usable upward target
    obtain ⟨rep, tube⟩ := root i sign j z usable upward (split target).2.1
    exact ⟨rep, widenTubeBound tube oldK⟩
  · intro word hw ord i sign j z usable target rep l
    exact (ordinary word hw ord i sign j z usable (split target).2.2.1 rep l).trans oldK
  · intro word hw l first w η positive
    obtain ⟨H, common, free⟩ := fam.freeClause fit sheets words word hw l first w η positive
    exact ⟨H, common, fun i sign j h z usable target ready rep c =>
      free i sign j h z usable target.2.1 ready rep c⟩
  · intro i sign j z usable upward target rep a high l
    exact (vertical i sign j z usable upward (split target).2.2.2.1 rep a high l).trans
      (mul_le_mul_of_nonneg_right taylorK (pow_nonneg (abs_nonneg _) _))
  · intro i sign j z _ fringe _
    exact G.terminalClause (fun t ht => (limit t ht).1) i sign j fringe (G.tag, none)
  · intro i sign j z fringe target
    obtain ⟨next, bounds⟩ := seams i sign j z fringe (split target).2.2.2.2
    refine ⟨next, fun word hw rep l => ?_⟩
    obtain ⟨t, log, lift, first, band, terminal, scale_nonneg⟩ := bounds word hw rep l
    have enlarge : C * Real.exp (-p * (Complex.exp log.value).re) ≤
        K * Real.exp (-c * (Complex.exp log.value).re) :=
      mul_le_mul oldK
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg rate) scale_nonneg))
        (Real.exp_nonneg _) (C0.le.trans oldK)
    exact ⟨t, log, lift, first, fun h rep' => (band h rep').trans enlarge,
      fun h => (terminal h).trans enlarge⟩

/-- The comparison clauses for one family follow from its recorded sheets and real-column estimates. -/
theorem Family.comparisonServed (fam : G.Family A) (fit : G.InBox Q V)
    (sheets : FamilySheets G.branch W.chart G.room G.wide G.centre G.old G.tag V A
      weight G.sidePower N broad M ρ broadRadius C p)
    (C0 : 0 < C) (D0 : 0 < D) (commonR : CommonFar A farR)
    (columns : ∀ i t, (A.test i).workingAnchor - Q.backstep ≤ t → farR.Ready (A.test i).path t →
      ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Ioo t (t + δ), ∀ a, 0 < a → a ≤ N → ∀ l,
        ‖realJet a (fun s => (G.wide.value (packetRealSourcePath (A.test i) s) l : ℂ)) s‖ ≤ D ∧
        ∀ L', |t - (A.test i).path.anchor| ≤ L' →
          ‖realJet a (fun s => (G.wide.value (packetRealSourcePath (A.test i) s) l : ℂ)) s‖ ≤
            (small L').value t)
    (words : ∀ word ∈ Q.derivatives, word.length ≤ M)
    (order : r < N) (deep : N ≤ M) (jet : N ≤ Q.jetOrder) (taylor : N ≤ Q.taylorOrder)
    (limit : ∀ t ∈ Q.ordinary.larger, t ∈ L.complexDomain ∧
      L.complexInput t ∈ Metric.ball (Blueprint.complexify (Fin.append b u)) ρ) :
    ∃ (far : RateThreshold m) (K : ℝ), CommonFar A far ∧ 0 < K ∧
      ComparisonFamilyServed G.graph broad N r A far
        (fun i => pathMark G.old S.context.firstBand (A.test i).path.freeLog)
        (fun _ _ => (G.tag, none)) broadRadius K p small := by
  obtain ⟨far, K, common, positive, serve⟩ :=
    fam.comparisonServed_at_rate fit sheets C0 D0 commonR columns words order deep jet taylor limit
  exact ⟨far, K, common, positive, serve p le_rfl⟩

end SheetGraph

#print axioms SheetGraph.Family.comparisonServed_at_rate
#print axioms SheetGraph.Family.comparisonServed

end Hilbert16.CleanRoom
