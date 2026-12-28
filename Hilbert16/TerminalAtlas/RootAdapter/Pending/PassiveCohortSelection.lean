import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.PrimitiveRoomSlice
import Hilbert16.LocalElimination.Source.ForwardConcreteCohort
import Hilbert16.LocalElimination.Source.ForwardRoomIntersection
import Hilbert16.LocalElimination.Source.PassiveFixedCohort
import Hilbert16.LocalElimination.Source.PassiveRooms
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.FlagChartExtensionExists
import Hilbert16.OrdinaryPacketPackages.Pending.CommonChartExtensionComplex
import Hilbert16.OrdinaryPacketPackages.Pending.ConcreteChartFixedRoomExists
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.ConcreteChartDispersalFixedRooms
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PrimitiveCohortArrayUnique
/-! # A common chart which keeps the chosen dispersals

The dispersals of a finite cohort are given with a property each. They are
restricted to one chart inside their fixed ordinary rooms and one free room
with the slice of the retained inputs. The property stays attached.
Source: `04-calculus.tex:95–158,1107–1136`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.LocalElimination

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.RawPackets

variable {m n k r : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The rooms and plans which a cohort needs from one dispersal, for the
retained free inputs of one insertion.
Source: `04-calculus.tex:90–158,1107–1125`, `05-elimination.tex:84–98`. -/
structure DispersalRooms (keep : Fin r ↪o Fin k) {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
    {A : PrimitiveFlagMap model D} {word : List (Fin a)} {array : PairedArray m n b}
    {E : FlagChartExtension D} (X : ChartDispersal A word array E) : Prop where
  origin : ConcreteChartDispersalOrigin X
  forward : ForwardFreeSet F b D.freeDomain → ForwardFreeSet F b X.freeDomain
  slice : PrimitiveRooms.slice D keep (fun _ => 1) D.freeDomain →
    PrimitiveRooms.slice D keep (fun _ => 1) X.freeDomain
  trace : ChartFramedWithCohortPlanTrace X

/-- A forward plan source has these rooms at passive inputs. -/
theorem _root_.Hilbert16.LocalElimination.ChartFramedWithForwardPlanSource.rooms
    {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K} {A : PrimitiveFlagMap model D}
    {word : List (Fin a)} {array : PairedArray m n b} (source : ChartFramedWithForwardPlanSource A word array)
    {keep : Fin r ↪o Fin k} (passive : PrimitiveRooms.passive A keep) :
    ∃ (E : FlagChartExtension D) (X : ChartDispersal A word array E), DispersalRooms keep X := by
  obtain ⟨E,X,origin,forward,slice,trace⟩ := source
  exact ⟨E,X,origin,forward,slice keep passive,trace⟩

/-- Restrict chosen dispersals to one chart and one free room, keeping the
property chosen with each. Source: `04-calculus.tex:95–122,1121–1133`. -/
theorem fixed_cohort_of_rooms {I : Type} [Fintype I] (keep : Fin r ↪o Fin k) (E₀ : FlagChartExtension D)
    {arity : I → ℕ} {kernel : ∀ i, ScalarKernel (arity i)} {model : ∀ i, PrimitiveCertificate (kernel i)}
    (input : ∀ i, PrimitiveFlagMap (model i) D) (word : ∀ i, List (Fin (arity i)))
    (array : I → PairedArray m n b)
    (good : ∀ i {E : FlagChartExtension D}, ChartDispersal (input i) (word i) (array i) E → Prop)
    (source : ∀ i, ∃ (E : FlagChartExtension D) (X : ChartDispersal (input i) (word i) (array i) E),
      DispersalRooms keep X ∧ good i X)
    (parentSlice : PrimitiveRooms.slice D keep (fun _ => 1) D.freeDomain) :
    ∃ (E : FlagChartExtension D) (V : Set (Space k)),
      E.Inside E₀ ∧ IsOpen V ∧ V ⊆ D.freeDomain ∧
      (∀ᶠ q in atTop, (fun j => D.reference q (Fin.natAdd n j)) ∈ V) ∧
      (ForwardFreeSet F b D.freeDomain → ForwardFreeSet F b V) ∧
      PrimitiveRooms.slice D keep (fun _ => 1) V ∧
      ∀ i, ∃ (Ei : FlagChartExtension D) (X : ChartDispersal (input i) (word i) (array i) Ei)
        (Q : ChartFramePacket (input i) (word i) E V),
        ConcreteChartDispersalOrigin X ∧ Q.core.tree.array = array i ∧
        Nonempty (ChartFrameCohortPlanTrace X Q) ∧
        (∃ O : Set (ComplexSpace n), ConcreteChartDispersalFixedRoom X O ∧ E.domain ⊆ O) ∧ good i X := by
  classical
  choose Ei X rooms chosen using source
  let seed : Option I → FlagChartExtension D := fun i => i.elim E₀ Ei
  choose O fixed openO germO using fun i => (rooms i).origin.exists_fixedRoom
  let ordinaryRooms : Option I → Set (ComplexSpace n) := fun i => i.elim univ O
  have openRooms (i : Option I) : IsOpen (ordinaryRooms i) := by
    cases i with
    | none => exact isOpen_univ
    | some j => exact openO j
  have germRooms (i : Option I) : complexify b ∈ ordinaryRooms i := by
    cases i with
    | none => exact mem_univ _
    | some j => exact germO j
  obtain ⟨E,inside,_,fixedInside⟩ := flagChartExtension_inside_finite_complex
    seed ordinaryRooms openRooms germRooms D.ordinary_open D.ordinary_contains
  let V := D.freeDomain ∩ ⋂ i, (X i).freeDomain
  have openV : IsOpen V :=
    D.free_open.inter (isOpen_iInter_of_finite fun i => (X i).freeDomain_open)
  have tail : ∀ᶠ q in atTop, (fun j => D.reference q (Fin.natAdd n j)) ∈ V := by
    filter_upwards [eventually_all.mpr fun i => (X i).reference_free] with q all
    exact ⟨D.reference_free q,mem_iInter.mpr all⟩
  have sliceV : PrimitiveRooms.slice D keep (fun _ => 1) V := by
    have members : PrimitiveRooms.slice D keep (fun _ => 1) (⋂ i, (X i).freeDomain) :=
      PrimitiveRooms.slice_intersection fun i => (rooms i).slice parentSlice
    filter_upwards [parentSlice,members] with q parent cohort
    exact fun s near same => ⟨parent s near same,cohort s near same⟩
  refine ⟨E,V,inside none,openV,inter_subset_left,tail,
    fun h => h.inter_iInter (fun i => (rooms i).forward h),sliceV,fun i => ?_⟩
  obtain ⟨Q,eq,_,_,_,plan⟩ := (rooms i).trace E (inside (some i)) V openV
    (inter_subset_right.trans (iInter_subset _ i)) tail
  exact ⟨Ei i,X i,Q,(rooms i).origin,eq,plan,⟨O i,fixed i,fixedInside (some i)⟩,chosen i⟩

/-- Two dispersals of one primitive with rooms for the same retained inputs
have one array. Source: `03-separation.tex:222–253`, `04-calculus.tex:95–158`. -/
theorem DispersalRooms.array_unique {keep : Fin r ↪o Fin k} {a : ℕ} {K : ScalarKernel a}
    {model : PrimitiveCertificate K} {A : PrimitiveFlagMap model D} {word : List (Fin a)}
    {array array' : PairedArray m n b} {E E' : FlagChartExtension D}
    {X : ChartDispersal A word array E} {X' : ChartDispersal A word array' E'}
    (first : DispersalRooms keep X) (second : DispersalRooms keep X')
    (parentSlice : PrimitiveRooms.slice D keep (fun _ => 1) D.freeDomain) : array = array' := by
  obtain ⟨E₀⟩ := nonempty_flagChartExtension D
  let arrays : Fin 2 → PairedArray m n b := ![array,array']
  have source (i : Fin 2) : ∃ (E : FlagChartExtension D) (Y : ChartDispersal A word (arrays i) E),
      DispersalRooms keep Y ∧ True := by
    fin_cases i
    · exact ⟨E,X,first,trivial⟩
    · exact ⟨E',X',second,trivial⟩
  obtain ⟨E₁,V,inside,openV,sub,tail,forward,slice,members⟩ := fixed_cohort_of_rooms keep E₀
    (fun _ : Fin 2 => A) (fun _ => word) arrays (fun _ _ _ => True) source parentSlice
  have cohort : PassiveFixedChartCohort keep E₀ (fun _ : Fin 2 => A) (fun _ => word) arrays := by
    refine ⟨E₁,V,inside,openV,sub,tail,forward,slice,fun i => ?_⟩
    obtain ⟨Ei,Y,Q,origin,eq,trace,room,_⟩ := members i
    exact ⟨Ei,Y,Q,origin,eq,trace,room⟩
  exact pairedArray_eq_of_fixedCohort arrays cohort

#print axioms fixed_cohort_of_rooms
#print axioms DispersalRooms.array_unique

end Hilbert16.LocalElimination
