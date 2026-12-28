import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarRay
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.PreparedCleanupProbeForTrialTubes
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # A compact earlier box for the far graph trials -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {W : WideChart S.context} {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- The compact earlier box of a prescribed compact ordinary set serves
its graph trial tubes on the far columns of every tuned controlled family.
Source: `04-calculus.tex:46–77,663–694,795–869,1077–1087`. -/
theorem SheetGraph.preparedFarGraphTrials_onPreimage (G : SheetGraph X L weight)
    {sequence : FlagSequence F} (sat : Saturated sequence) :
    ∃ zone : Set (ComplexSpace n), IsOpen zone ∧ Blueprint.complexify b ∈ zone ∧
      ∀ {U : Set (ComplexSpace (n + q))}, IsOpen U → Convex ℝ U → Blueprint.complexify (Fin.append b u) ∈ U →
      ∃ near : Set (ComplexSpace n), IsOpen near ∧ Blueprint.complexify b ∈ near ∧
        zone ∩ (L.complexDomain ∩ L.complexInput ⁻¹' U) ⊆ near ∧
      ∀ K : Set (ComplexSpace n), IsCompact K → K ⊆ near →
      ∃ (box : Set (ComplexSpace (n + q))) (δ : ℝ), IsCompact box ∧ Convex ℝ box ∧ box ⊆ U ∧ 0 < δ ∧
        ∀ {n₀ : ℕ} {b₀ : Space n₀} {R : PacketRequest m n₀ k b₀} {ι : Type}
          (A : ControlledPacketTests F b₀ R ι), (∀ i, TunedFreeRules (A.test i).path) →
          ∃ far : RateThreshold m, CommonFar A far ∧
            ∀ i t (c : Space n), (A.test i).workingAnchor - R.backstep < t →
              far.Ready (A.test i).path t → Blueprint.complexify c ∈ K →
              Fin.append c (pathFreePoint (A.test i).path t) ∈ G.room.problem.sourceDomain →
              closedBall (Blueprint.complexify
                (Fin.append c (G.wide.value (Fin.append c (pathFreePoint (A.test i).path t))))) δ ⊆ box := by
  obtain ⟨zone, op, mem, read⟩ := G.preparedCleanupProbe_onPreimage
  refine ⟨zone, op, mem, ?_⟩
  intro U opened convex centreIn
  obtain ⟨near, openNear, germ, sub, select⟩ := read opened convex centreIn
  refine ⟨near, openNear, germ, sub, fun K compactK fits => ?_⟩
  obtain ⟨probe, δ, threshold, inside, positive, nonnegative, covers⟩ := select K compactK fits
  refine ⟨closure probe.smaller, δ, probe.compact_closure, probe.smaller_convex.closure,
    probe.closure_inside.trans (subset_closure.trans inside), positive, ?_⟩
  intro n₀ b₀ R ι A tuned
  obtain ⟨far, common, ray⟩ := controlledFamily_farRay sat A tuned nonnegative
  refine ⟨far, common, fun i t c past ready nearPoint source => ?_⟩
  obtain ⟨lower, _, before, farPoint⟩ := ray i t past ready
  exact (covers c nearPoint _ (farPoint t before) source).trans subset_closure

theorem SheetGraph.exists_preparedFarGraphTrials_forCompact (G : SheetGraph X L weight)
    {U : Set (ComplexSpace (n + q))} (opened : IsOpen U) (convex : Convex ℝ U)
    (centreIn : Blueprint.complexify (Fin.append b u) ∈ U)
    {sequence : FlagSequence F} (sat : Saturated sequence) :
    ∃ near : Set (ComplexSpace n), IsOpen near ∧ Blueprint.complexify b ∈ near ∧
      ∀ K : Set (ComplexSpace n), IsCompact K → K ⊆ near →
      ∃ (box : Set (ComplexSpace (n + q))) (δ : ℝ), IsCompact box ∧ Convex ℝ box ∧ box ⊆ U ∧ 0 < δ ∧
        ∀ {n₀ : ℕ} {b₀ : Space n₀} {R : PacketRequest m n₀ k b₀} {ι : Type}
          (A : ControlledPacketTests F b₀ R ι), (∀ i, TunedFreeRules (A.test i).path) →
          ∃ far : RateThreshold m, CommonFar A far ∧
            ∀ i t (c : Space n), (A.test i).workingAnchor - R.backstep < t →
              far.Ready (A.test i).path t → Blueprint.complexify c ∈ K →
              Fin.append c (pathFreePoint (A.test i).path t) ∈ G.room.problem.sourceDomain →
              closedBall (Blueprint.complexify
                (Fin.append c (G.wide.value (Fin.append c (pathFreePoint (A.test i).path t))))) δ ⊆ box := by
  obtain ⟨_, _, _, read⟩ := G.preparedFarGraphTrials_onPreimage sat
  obtain ⟨near, op, mem, _, pay⟩ := read opened convex centreIn
  exact ⟨near, op, mem, pay⟩

/-- The compact earlier box of a fitted caller serves its actual graph
trial tubes on the far columns of every tuned controlled family.
Source: `04-calculus.tex:46–77,663–694,795–869,1077–1087`. -/
theorem SheetGraph.exists_preparedFarGraphTrialBox (G : SheetGraph X L weight)
    {U : Set (ComplexSpace (n + q))} (opened : IsOpen U) (convex : Convex ℝ U)
    (centreIn : Blueprint.complexify (Fin.append b u) ∈ U)
    {sequence : FlagSequence F} (sat : Saturated sequence) :
    ∃ near : Set (ComplexSpace n), IsOpen near ∧ Blueprint.complexify b ∈ near ∧
      ∀ caller : OrdinaryRoom n b, closure caller.larger ⊆ near →
      ∃ (box : Set (ComplexSpace (n + q))) (δ : ℝ), IsCompact box ∧ Convex ℝ box ∧ box ⊆ U ∧ 0 < δ ∧
        ∀ {n₀ : ℕ} {b₀ : Space n₀} {R : PacketRequest m n₀ k b₀} {ι : Type}
          (A : ControlledPacketTests F b₀ R ι), (∀ i, TunedFreeRules (A.test i).path) →
          ∃ far : RateThreshold m, CommonFar A far ∧
            ∀ i t (c : Space n), (A.test i).workingAnchor - R.backstep < t →
              far.Ready (A.test i).path t → Blueprint.complexify c ∈ closure caller.larger →
              Fin.append c (pathFreePoint (A.test i).path t) ∈ G.room.problem.sourceDomain →
              closedBall (Blueprint.complexify
                (Fin.append c (G.wide.value (Fin.append c (pathFreePoint (A.test i).path t))))) δ ⊆ box := by
  obtain ⟨near, openNear, germ, select⟩ := G.exists_preparedFarGraphTrials_forCompact opened convex centreIn sat
  exact ⟨near, openNear, germ, fun caller fits => select _ caller.larger_compact_closure fits⟩

#print axioms SheetGraph.preparedFarGraphTrials_onPreimage
#print axioms SheetGraph.exists_preparedFarGraphTrials_forCompact
#print axioms SheetGraph.exists_preparedFarGraphTrialBox

end Hilbert16.CleanRoom
