import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.PrimitiveRoomSlice
import Hilbert16.LocalElimination.Source.ForwardRoomIntersection
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.FlagChartExtensionExists
import Hilbert16.OrdinaryPacketPackages.Pending.CommonChartExtensionComplex
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.ConcreteChartDispersalFixedRooms
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PassiveCohortSelection
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PrimitiveReplay
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RecipePrimitiveLeaves
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SelectedPrimitiveAtlas
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedCoreFamily
/-! # One refined room for the primitive replays of a recipe

The selected replays use the stored coefficient tables. Their native
dispersals, raw identities and evaluated identities are kept when the
ordinary and free rooms are chosen jointly.
Source: `04-calculus.tex:95–127,1107–1137`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers Hilbert16.LocalElimination Hilbert16.RawPackets
open Hilbert16.PacketCalculus Joint

variable {Tag : Type} {m n k M N K r : ℕ} {F : FlagSignature m k} {b : Space n}
  {G : FlagSignature M K} {c : Space N}
  {C : RealFlagCoordinates F n b} {D : RealFlagCoordinates G N c}

/-- The array of the retained table at the refined input of a primitive. -/
abbrev _root_.Hilbert16.CleanRoom.Joint.PrimitiveLeaf.replayArray
    (leaf : PrimitiveLeaf Tag C) (input : PrimitiveFlagMap leaf.model D) : PairedArray M N c :=
  leaf.occurrence.table M N K G c D input leaf.word

/-- Select a common chart and a common free room for the finite addressed
replays. Each trace, its old table, and its own forward evidence remain
associated with the same packet. -/
theorem fixed_recipe_replays {I : Type} [Fintype I] (leaf : I → PrimitiveLeaf Tag C)
    (keep : Fin r ↪o Fin K) (node : Fin m ↪o Fin M)
    (input : ∀ i, PrimitiveFlagMap (leaf i).model D)
    (evidence : ∀ i {E : FlagChartExtension D},
      ChartDispersal (input i) (leaf i).word ((leaf i).replayArray (input i)) E → Prop)
    (replay : ∀ i, ∃ (E : FlagChartExtension D)
      (X : ChartDispersal (input i) (leaf i).word ((leaf i).replayArray (input i)) E),
      DispersalRooms keep X ∧ PlanSeams node X ∧ RawSeams node X ∧ evidence i X)
    (parentSlice : PrimitiveRooms.slice D keep (fun _ => 1) D.freeDomain)
    {O : Set (ComplexSpace N)} (opened : IsOpen O) (center : complexify c ∈ O) :
    ∃ (ρ : ℝ) (E : FlagChartExtension D) (V : Set (Space K)),
      0 < ρ ∧ Metric.ball (complexify c) ρ ⊆ O ∧ E.domain ⊆ Metric.ball (complexify c) ρ ∧
      IsOpen V ∧ V ⊆ D.freeDomain ∧
      (∀ᶠ q in atTop, (fun j => D.reference q (Fin.natAdd N j)) ∈ V) ∧
      (ForwardFreeSet G c D.freeDomain → ForwardFreeSet G c V) ∧
      PrimitiveRooms.slice D keep (fun _ => 1) V ∧
      ∀ i, ∃ (Ei : FlagChartExtension D)
        (X : ChartDispersal (input i) (leaf i).word ((leaf i).replayArray (input i)) Ei)
        (Q : ChartFramePacket (input i) (leaf i).word E V),
        ConcreteChartDispersalOrigin X ∧ Q.core.tree.array = (leaf i).replayArray (input i) ∧
        Nonempty (ChartFrameCohortPlanTrace X Q) ∧ PlanSeams node X ∧
        RawUnused node Q.core.coefficientFamily (Metric.ball (complexify c) ρ) ∧ evidence i X := by
  classical
  choose first X rooms seams rawRooms extra using replay
  choose Oi openOi centerOi raw using rawRooms
  obtain ⟨ρ, positive, small⟩ :=
    Metric.isOpen_iff.mp (opened.inter (isOpen_iInter_of_finite openOi)) _ ⟨center, mem_iInter.mpr centerOi⟩
  let ball := Metric.ball (complexify c) ρ
  obtain ⟨ambient⟩ := nonempty_flagChartExtension D
  obtain ⟨parent, _, _, inBall⟩ :=
    flagChartExtension_inside_finite_complex (fun _ : Unit => ambient) (fun _ => ball)
      (fun _ => Metric.isOpen_ball) (fun _ => Metric.mem_ball_self positive) D.ordinary_open D.ordinary_contains
  obtain ⟨E, V, inParent, openV, within, tail, forward, sliceV, onChart⟩ :=
    fixed_cohort_of_rooms keep parent input (fun i => (leaf i).word) (fun i => (leaf i).replayArray (input i))
      (fun i _ Y => PlanSeams node Y ∧ RawUnused node Y.core.coefficientFamily ball ∧ evidence i Y)
      (fun i => ⟨first i, X i, rooms i, seams i,
        (raw i).mono (small.trans (inter_subset_right.trans (iInter_subset _ i))), extra i⟩) parentSlice
  refine ⟨ρ, E, V, positive, small.trans inter_subset_left, inParent.2.1.trans (inBall ()),
    openV, within, tail, forward, sliceV, fun i => ?_⟩
  obtain ⟨Ei, X, Q, origin, array, ⟨trace⟩, _, plan, raw, extra⟩ := onChart i
  have unused : RawUnused node Q.core.coefficientFamily ball := by
    change RawUnused node Q.core.toPacketAtlas.coefficientFamily ball
    rw [trace.atlas_eq_source]
    exact raw
  exact ⟨Ei, X, Q, origin, array, ⟨trace⟩, plan, unused, extra⟩

#print axioms fixed_recipe_replays

end Hilbert16.CleanRoom.Refinement
