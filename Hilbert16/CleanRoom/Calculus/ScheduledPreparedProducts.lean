import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.ProductRestriction.ProductRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.PreparedRouteGraphMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteMove
import Hilbert16.CleanRoom.Calculus.PreparedRouteNarrow
import Hilbert16.CleanRoom.Calculus.PreparedRouteRegularStep
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.MapProperties
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.OrdinaryPull
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Transport
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Products of scheduled packet lists -/

set_option autoImplicit false

variable [Hilbert16.CleanRoom.ScheduledRecords]
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts

variable {Tag : Type} {m n k d s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {X : Fin s → PacketCore Tag F n b}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- Each occurrence in the retained list carries its complex datum.
Source: `04-calculus.tex:90–127,223–241`. -/
theorem ScheduledPreparedRecorded.complex (h : ScheduledPreparedRecorded C X) (i : Fin s) :
    ComplexDatumLaw (X i) :=
  ScheduledRecords.complex h i

#print axioms ScheduledPreparedRecorded.complex

/-- Only the context of a raw product must be positive. Every visible
slot belongs to its scheduled record on the common domain.
Source: `04-calculus.tex:191–209,223–241,1068–1087`. -/
def ScheduledPreparedRawReady (Y : Fin (d + 1) → RealPacketField Tag F n b) : Prop :=
  ScheduledPreparedRecorded (Y 0).core (fun i => (Y i).core) ∧ (Y 0).Positive ∧
    Compatible (Y 0).core (fun i => (Y i).core) ∧
    ∀ i, (Y i).core.realDomain = (Y 0).core.realDomain

/-- A selection retaining the first slot keeps the same record.
Source: `04-calculus.tex:223–241,1068–1087`. -/
theorem ScheduledPreparedRawReady.select_head (ready : ScheduledPreparedRawReady Y)
    (index : Fin (s + 1) → Fin (d + 1)) (head : index 0 = 0) : ScheduledPreparedRawReady (Y ∘ index) := by
  have first : (Y ∘ index) 0 = Y 0 := congrArg Y head
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [first]
    exact ready.1.select index
  · rw [first]
    exact ready.2.1
  · rw [first]
    exact fun i => ready.2.2.1 (index i)
  · intro i
    rw [first]
    exact ready.2.2.2 (index i)

namespace PreparedCut

variable {U : Set (Space n)} {W : Set (Space k)} (cut : PreparedCut Y B U W)

/-- All restricted fields are realized from the scheduled record of the
same recut. Source: `04-calculus.tex:223–241,623–652`. -/
theorem scheduledRecorded (ready : ScheduledPreparedRawReady Y) :
    ScheduledPreparedRecorded (recut (Y 0).core U W (cut.inside 0))
      (fun i => recut (Y i).core U W (cut.inside i)) :=
  ready.1.recut_all (cut.inside 0) cut.inside ⟨_, (cut.points 0).2⟩ cut.regime

variable (ready : ScheduledPreparedRawReady Y)

def scheduledSlots (i : Fin (d + 1)) : RealPacketField Tag F n b :=
  recutField U W (Y i) (cut.inside i) ((cut.scheduledRecorded ready).complex i)

theorem scheduledProduct (i : Fin (d + 1)) :
    ProductRestriction (Y i) (cut.scheduledSlots ready i) U W :=
  recutField_restriction U W (Y i) (cut.inside i) _

/-- The selected smaller room retains the same prepared list and all the
old positive fields. Source: `04-calculus.tex:223–241,623–652`. -/
theorem scheduledRawReady : ScheduledPreparedRawReady (cut.scheduledSlots ready) := by
  refine ⟨cut.scheduledRecorded ready, ready.2.1, ?_, fun _ => rfl⟩
  intro i
  have H := ready.2.2.1 i
  exact ⟨H.backgroundAtlas, H.background, H.logarithm, H.lift, subset_rfl,
    fun R => ⟨R, R.refines_refl, fun T => Eventually.of_forall T.point_admissible⟩⟩

theorem scheduledPositive (i : Fin (d + 1)) (h : (Y i).Positive) :
    (cut.scheduledSlots ready i).Positive :=
  h

/-- The input map is the identity on the cut, with the original
clock and original anchors. Source: `05-elimination.tex:35–48,691–705`. -/
def scheduledScalarMap : AnchoredPacketMap (Y 0) B (cut.scheduledSlots ready 0) where
  map := id
  analytic := fun _ _ => analyticAt_id
  admissible := fun _ hx => (cut.scheduledProduct ready 0).domain_subset hx
  actual_pullback := fun x hx => (cut.scheduledProduct ready 0).value x hx
  oldNode := (OrderIso.refl _).toOrderEmbedding
  oldFree := Function.Embedding.refl _
  free_node := fun _ => rfl
  free_input := fun _ _ _ => rfl
  current_scale := fun x hx i => congrFun ((cut.scheduledProduct ready 0).scale x hx) i
  anchors := cut.regime
  subsequence := id
  strictMono := strictMono_id
  exact_hit := fun _ => rfl

#print axioms scheduledRawReady
#print axioms scheduledScalarMap

end PreparedCut

section Regular

open Hilbert16.CleanRoom.Stage

variable {q : ℕ} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u}
  {S : RealSquarePacketSystem P}
  {Z : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {A : PacketRegimeWitness (Z 0).core}

/-- One regular step fixes its actual branch, simultaneous old-slot
outputs and projected reference clock.
Source: `04-calculus.tex:210–241,663–694,927–1105`; `05-elimination.tex:254–269,319–332`. -/
structure ScheduledPreparedRegularStep
    (S : RealSquarePacketSystem P)
    (Z : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)) (A : PacketRegimeWitness (Z 0).core) where
  room : PacketRealImplicitRoom S
  branch : RealOrdinaryBranch room.problem
  graph : LiftedImplicitGraph S room branch
  cores : Fin (d + 1) → PacketCore graph.Lift F n b
  common : SeparateCommon cores
  prepared : ScheduledPreparedRawReady (fields cores common)
  pulled : ∀ i, PulledSlot graph (Z i) (cores i)
  cofinal : RoomCofinal (Z 0).core (cores 0)
  clock : ℕ → ℕ
  strict : StrictMono clock
  along : RegimeAt (cores 0) (fun a => eraseGraphState (A.point (clock a)))

namespace ScheduledPreparedRegularStep

variable (step : ScheduledPreparedRegularStep S Z A)

def slots : Fin (d + 1) → RealPacketField step.graph.Lift F n b :=
  fields step.cores step.common

def regime : PacketRegimeWitness (step.slots 0).core :=
  step.along.choose

theorem regime_point (a : ℕ) :
    step.regime.point a = eraseGraphState (A.point (step.clock a)) :=
  congrFun step.along.choose_spec a

theorem ready : SolverReady step.slots :=
  solverReady_fields _ _

/-- The selected graph sends each new real slot to its original value.
Source: `04-calculus.tex:210–241,943–953,1068–1105`. -/
def scalarMap (i : Fin (d + 1)) : RealPacketMap (Z i) (step.slots i) :=
  (step.pulled i).realPacketMap

end ScheduledPreparedRegularStep

#print axioms ScheduledPreparedRegularStep.scalarMap

end Regular
end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

namespace Hilbert16.CleanRoom.Move

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open private ordinary_tends from Hilbert16.CleanRoom.Calculus.PreparedRouteMove
open scoped Topology

variable {Tag : Type} {m n l k d : ℕ} {F : FlagSignature m k} {b : Space n} {c : Space l}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- The selected ordinary substitution carries the whole list on its
prepared record, with the actual physical projection of its anchors.
Source: `04-calculus.tex:95–127,223–241,1107–1137`;
`05-elimination.tex:35–58,723–748,878–941`. -/
structure ScheduledPreparedMove
    (M : Move b c) (Y : Fin (d + 1) → RealPacketField Tag F n b)
    (B : PacketRegimeWitness (Y 0).core) where
  cores : Fin (d + 1) → PacketCore Tag F l c
  prepared : ScheduledPreparedRecorded (cores 0) cores
  compatible : Compatible (cores 0) cores
  domains : ∀ i, (cores i).realDomain = (cores 0).realDomain
  pulled : ∀ i, Stage.Pull M.ordinary (M.input k) (M.complexInput k) (Y i) (cores i)
  clock : ℕ → ℕ
  strict : StrictMono clock
  along : RegimeAt (cores 0) (M.sample k (B.point ∘ clock))

namespace ScheduledPreparedMove

variable {M : Move b c} (step : ScheduledPreparedMove M Y B)

def slots (i : Fin (d + 1)) : RealPacketField Tag F l c :=
  realize (step.cores i) (step.prepared.complex i) fun x hx => by
    rw [((step.pulled i).2.2.1 x hx).1, Complex.ofReal_im]

def regime : PacketRegimeWitness (step.slots 0).core :=
  step.along.choose

theorem positive (i : Fin (d + 1)) (positive : (Y i).Positive) : (step.slots i).Positive := by
  intro sign ν neg
  have germ := (step.pulled i).2.2.2.2.2.2.2.2.2.1 sign ν
  let f : Germ (𝓝 b) ℂ := ((Y i).core.tree.array sign).coeff ν
  have zero : f = 0 := congrArg Subtype.val (positive sign ν neg)
  have representative : ((Quotient.out f : Space n → ℂ) : Germ (𝓝 b) ℂ) = 0 :=
    (Quotient.out_eq f).trans zero
  apply Subtype.ext
  exact germ.trans (Germ.coe_eq.mpr ((ordinary_tends M).eventually (Germ.coe_eq.mp representative)))

theorem ready (positive : (Y 0).Positive) : ScheduledPreparedRawReady step.slots :=
  ⟨step.prepared, step.positive 0 positive, step.compatible, step.domains⟩

/-- This actual ordinary move preserves the free inputs and the scales
of the literal substituted scalar. Source: `05-elimination.tex:35–58,723–748`. -/
def scalarMap (i : Fin (d + 1)) : RealPacketMap (Y i) (step.slots i) where
  map := M.input k
  analytic := fun x _ => M.analytic x
  admissible := fun x hx => ((step.pulled i).2.1 x).mp hx
  actual_pullback x hx := (congrArg Complex.re ((step.pulled i).2.2.1 x hx).1).trans (Complex.ofReal_re _)
  oldNode := (OrderIso.refl _).toOrderEmbedding
  oldFree := Function.Embedding.refl _
  free_node := fun _ => rfl
  free_input := fun x _ j => M.free x j
  current_scale x hx j :=
    (congrFun (Stage.scalar_scale _ x hx).2 j).symm.trans (congrFun ((step.pulled i).2.2.1 x hx).2 j)

#print axioms ready
#print axioms scalarMap

end ScheduledPreparedMove
end Hilbert16.CleanRoom.Move
