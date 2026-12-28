import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.SelectedFieldsComposition
import Hilbert16.CleanRoom.Transport
/-! # The domain condition on a literal product restriction -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source}

/-- A reached restriction cannot have a literal product extending
outside the real domain of its entry chart. -/
theorem ActualStep.narrow_inside_of_eq {i : Instruction} (step : ActualStep E D i)
    {U : Set (Space E.n)} {W : Set (Space E.k)} (eq : i = .narrow U W) : Inside E.field.core U W := by
  cases step with
  | narrow E U' W' cut points =>
    obtain ⟨_,_,u,w⟩ := Instruction.narrow.inj eq
    rw [← eq_of_heq u,← eq_of_heq w]
    exact cut.choose 0
  | move E M ok points =>
    rcases E with ⟨Tag,M₀,K,N,d,G,c,Y,B,H⟩
    cases M <;> simp [Move.instruction] at eq
  | absorb | solve | adjust | select => contradiction

theorem ActualStep.narrow_inside {U : Set (Space E.n)} {W : Set (Space E.k)}
    (step : ActualStep E D (.narrow U W)) : Inside E.field.core U W :=
  step.narrow_inside_of_eq rfl

/-- Selecting any number of anchors on a field cannot pay an
inadmissible literal room restriction. -/
theorem no_literal_cut_of_excluded_point {U : Set (Space E.n)} {W : Set (Space E.k)}
    (x : Space (E.n+E.k)) (inside : x ∈ productSet U W)
    (excluded : x ∉ E.field.core.realDomain) :
    ∀ D : Endpoint source, ¬ ActualStep E D (.narrow U W) := by
  intro D step
  exact excluded (step.narrow_inside.2.2.2 inside)

/-- Even at positive-dimensional ordinary charts, a smaller open
ordinary ball can exclude a point from the previous product. -/
theorem strict_ordinary_cut (E : Endpoint source) (x : Space (E.n+E.k))
    (hx : x ∈ E.field.core.realDomain) (different : E.field.ordinaryInput x ≠ E.b) :
    ∃ U : Set (Space E.n), IsOpen U ∧ E.b ∈ U ∧
      U ⊆ E.field.core.ordinaryDomain ∧ E.field.ordinaryInput x ∉ U := by
  let r := dist (E.field.ordinaryInput x) E.b
  have hr : 0 < r := dist_pos.mpr different
  refine ⟨E.field.core.ordinaryDomain ∩ ball E.b r, E.field.core.ordinaryDomain_open.inter isOpen_ball,
    ⟨E.field.core.ordinary_contains,mem_ball_self hr⟩,fun _ h => h.1,?_⟩
  intro hit
  exact (lt_irrefl r) (mem_ball.mp hit.2)

#print axioms ActualStep.narrow_inside
#print axioms no_literal_cut_of_excluded_point
#print axioms strict_ordinary_cut

end Hilbert16.CleanRoom
