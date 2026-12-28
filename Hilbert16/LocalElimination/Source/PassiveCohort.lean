import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.PrimitiveRoomSlice
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Tools.PassivePrimitiveReplay
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.LocalElimination.Source.ForwardConcreteCohort
import Hilbert16.LocalElimination.Source.ForwardRoomIntersection
import Hilbert16.LocalElimination.Source.PassiveRooms
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.RawPackets.Pending.CommonChartExtension
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
/-! # A common room for a finite cohort of passive primitive calls

The original dispersals supply the common room's unit slices and the
restricted packets on that room.
Source: `04-calculus.tex:1107–1136`, `11-counting.tex:881–894`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.LocalElimination

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.RawPackets

variable {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
  {D : RealFlagCoordinates F n b} {I : Type} [Fintype I]

/-- The selected primitive packets and their original plan traces on one
common extension and free room. -/
def PassiveChartCohort
    (keep : Fin r ↪o Fin k) (E₀ : FlagChartExtension D)
    {arity : I → ℕ} {kernel : ∀ i, ScalarKernel (arity i)}
    {model : ∀ i, PrimitiveCertificate (kernel i)}
    (input : ∀ i, PrimitiveFlagMap (model i) D) (word : ∀ i, List (Fin (arity i)))
    (array : I → PairedArray m n b) : Prop :=
    ∃ (E : FlagChartExtension D) (V : Set (Space k)),
      E.Inside E₀ ∧ IsOpen V ∧ V ⊆ D.freeDomain ∧
      (∀ᶠ q in atTop, (fun j => D.reference q (Fin.natAdd n j)) ∈ V) ∧
      (ForwardFreeSet F b D.freeDomain → ForwardFreeSet F b V) ∧
      PrimitiveRooms.slice D keep (fun _ => 1) V ∧
      ∀ i, ∃ (Ei : FlagChartExtension D) (X : ChartDispersal (input i) (word i) (array i) Ei)
        (Q : ChartFramePacket (input i) (word i) E V),
        ConcreteChartDispersalOrigin X ∧ Q.core.tree.array = array i ∧
        Nonempty (ChartFrameCohortPlanTrace X Q)

/-- Restrict every dispersal to the same chart extension and free room,
keeping its plan trace and its original unit slice.
Source: `04-calculus.tex:95–122,1121–1133`. -/
theorem passive_cohort_of_forwardPlanSources
    (keep : Fin r ↪o Fin k) (E₀ : FlagChartExtension D)
    {arity : I → ℕ} {kernel : ∀ i, ScalarKernel (arity i)}
    {model : ∀ i, PrimitiveCertificate (kernel i)}
    (input : ∀ i, PrimitiveFlagMap (model i) D) (word : ∀ i, List (Fin (arity i)))
    (array : I → PairedArray m n b)
    (source : ∀ i, ChartFramedWithForwardPlanSource (input i) (word i) (array i))
    (passive : ∀ i, PrimitiveRooms.passive (input i) keep)
    (parentSlice : PrimitiveRooms.slice D keep (fun _ => 1) D.freeDomain) :
    PassiveChartCohort keep E₀ input word array := by
  classical
  dsimp only [ChartFramedWithForwardPlanSource] at source
  choose Ei X origin forward sliced trace using source
  let seed : Option I → FlagChartExtension D := fun i => i.elim E₀ Ei
  obtain ⟨E,inside,_⟩ :=
    flagChartExtension_inside_finite seed D.ordinary_open D.ordinary_contains
  let V := D.freeDomain ∩ ⋂ i, (X i).freeDomain
  have openV : IsOpen V :=
    D.free_open.inter (isOpen_iInter_of_finite fun i => (X i).freeDomain_open)
  have tail : ∀ᶠ q in atTop, (fun j => D.reference q (Fin.natAdd n j)) ∈ V := by
    filter_upwards [eventually_all.mpr fun i => (X i).reference_free] with q all
    exact ⟨D.reference_free q,mem_iInter.mpr all⟩
  have sliceV : PrimitiveRooms.slice D keep (fun _ => 1) V := by
    have members : PrimitiveRooms.slice D keep (fun _ => 1) (⋂ i, (X i).freeDomain) :=
      PrimitiveRooms.slice_intersection fun i => sliced i keep (passive i) parentSlice
    filter_upwards [parentSlice,members] with q parent cohort
    exact fun s near same => ⟨parent s near same,cohort s near same⟩
  refine ⟨E,V,inside none,openV,inter_subset_left,tail,
    fun h => h.inter_iInter (fun i => forward i h),sliceV,fun i => ?_⟩
  obtain ⟨Q,eq,_,_,_,plan⟩ := trace i E (inside (some i)) V openV
    (inter_subset_right.trans (iInter_subset _ i)) tail
  exact ⟨Ei i,X i,Q,origin i,eq,plan⟩

#print axioms passive_cohort_of_forwardPlanSources

end Hilbert16.LocalElimination

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.OneRateLayers Hilbert16.RawPackets Hilbert16.LocalElimination
open Refinement

/-- Replay the original primitive maps before selecting the dispersals
and retain the literal array of each replayed library call on the same
common room.
Source: `04-calculus.tex:1107–1136`, `11-counting.tex:881–894`. -/
theorem replay_passive_cohort
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}
    {C : RealFlagCoordinates F n b}
    {S : FlagSaturation (packetOrdinaryFlag P.core A)} (free : Fin k ↪o Fin S.freeCount)
    {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit} (E : FlagChartExtension D)
    (maps : MapsTo (project S free) D.domain C.domain)
    (scale : ∀ x ∈ D.domain, ∀ j, D.scale x (S.oldNode j) = C.scale (project S free x) j)
    (sub : ℕ → ℕ) (strict : StrictMono sub)
    (references : ∀ q, project S free (D.reference q) = C.reference (sub q))
    (slice : PrimitiveRooms.slice D free (fun _ => 1) D.freeDomain)
    {I : Type} [Fintype I] {arity : I → ℕ} {kernel : ∀ i, ScalarKernel (arity i)}
    {model : ∀ i, PrimitiveCertificate (kernel i)}
    (input : ∀ i, PrimitiveFlagMap (model i) C) (word : ∀ i, List (Fin (arity i)))
    (library : ∀ i, RetestablePrimitiveLibrary (model i))
    (source : ∀ i, PrimitiveLibraryForwardPlanSources (library i)) :
    ∃ replay : ∀ i, PrimitiveFlagMap (model i) D,
      (∀ i, (replay i).arguments = (input i).arguments ∘ project S free) ∧
      PassiveChartCohort free E replay word (fun i =>
        ((library i).packet S.scaleCount S.ordinaryCount S.freeCount S.signature S.flag.ordinaryLimit
          D (replay i) (word i)).core.tree.array) := by
  classical
  choose replay arguments passive using fun i => replay_primitive_map (input i) maps scale sub strict references
  exact ⟨replay,arguments,passive_cohort_of_forwardPlanSources free E replay word _
    (fun i => source i _ _ _ _ _ D (replay i) (word i)) passive slice⟩

#print axioms replay_passive_cohort

end Hilbert16.CleanRoom
