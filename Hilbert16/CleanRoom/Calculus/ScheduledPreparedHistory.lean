import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.PreparedRecorded
import Hilbert16.CleanRoom.Calculus.PreparedRetestField
import Hilbert16.CleanRoom.Calculus.PreparedRetestOrigin
import Hilbert16.CleanRoom.Calculus.PreparedRetestWitness
import Hilbert16.CleanRoom.Calculus.PreparedRouteNarrow
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrictRefl
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawPullback
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.LocalElimination.TestLaws
/-! # Reached products in a scheduled packet calculation -/

set_option autoImplicit false

variable [Hilbert16.CleanRoom.ScheduledRecords]
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage

variable {Tag : Type} {m n k q d w : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R₀ : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch R₀.problem}

/-- The selected graph pulls back the evaluated occurrences to one
scheduled record on its literal slots.
Source: `04-calculus.tex:210–241,663–673,1068–1105`. -/
def ScheduledPreparedRawLibrary (graph : LiftedImplicitGraph S R₀ branch)
    (raw : Fin (d + 1 + w) → RealPacketField Tag F (n + q) (Fin.append b u)) : Prop :=
  ∃ Z : Fin (d + 1 + w) → PacketCore graph.Lift F n b,
    ScheduledPreparedRecorded (Z 0) Z ∧ SharedFrame Z ∧
      (∀ i, PulledSlot graph (raw i) (Z i)) ∧ WideFrame (Z 0)


open Hilbert16.LocalElimination

namespace ScheduledPreparedRawLibrary

variable {Gx : LiftedImplicitGraph S R₀ branch}
  {old : Fin (d + 1 + w) → RealPacketField Tag F (n + q) (Fin.append b u)}
  (h : ScheduledPreparedRawLibrary Gx old)

def cores : Fin (d + 1 + w) → PacketCore Gx.Lift F n b := h.choose

theorem recorded : ScheduledPreparedRecorded (h.cores 0) h.cores :=
  h.choose_spec.1

theorem complex (i : Fin (d + 1 + w)) : ComplexDatumLaw (h.cores i) :=
  h.recorded.complex i

/-- The selected context retains the wide frame of the evaluated cut. -/
theorem frame : WideFrame (h.cores 0) := h.choose_spec.2.2.2

theorem pulled (i : Fin (d + 1 + w)) : Stage.PulledSlot Gx (old i) (h.cores i) :=
  h.choose_spec.2.2.1 i

/-- The selected cores realize the pulled fields of the evaluated list.
Source: `04-calculus.tex:197–241,943–953,1068–1105`. -/
def slots (i : Fin (d + w + 1)) : RealPacketField Gx.Lift F n b :=
  let j := (Stage.RawLibrary.index d w).symm i
  realize (h.cores j) (h.complex j) (fun x hx => by
    rw [((h.pulled j).real x hx).2.1, Complex.ofReal_im])

theorem read (i : Fin (d + 1 + w)) (x : Space (n + k))
    (hx : x ∈ (h.slots (Stage.RawLibrary.index d w i)).core.realDomain) :
    (h.slots (Stage.RawLibrary.index d w i)).value x =
      (old i).value (realOrdinaryGraphInput x (branch.value x)) := by
  unfold slots at hx ⊢
  simp only [Equiv.symm_apply_apply] at hx ⊢
  exact (congrArg Complex.re ((h.pulled i).real x hx).2.1).trans (Complex.ofReal_re _)

#print axioms read

end ScheduledPreparedRawLibrary
end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft Hilbert16.CleanRoom.PacketFormula
open scoped Topology

/-- A finite positive history uses the selected products of formula
formation and regular implicit solution. The original free inputs keep
their fixed positions. Source: `04-calculus.tex:185–241,1089–1137`;
`05-elimination.tex:48–67,254–269,319–332,387–400`. -/
inductive ScheduledPreparedChain {RootTag : Type} {m₀ k₀ n₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
    {P : RealPacketField RootTag F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
    (source : RootCertificate P A) {m k : ℕ} {F : FlagSignature m k}
    (free : Fin k₀ ↪o Fin k) :
    {Tag : Type} → {n d : ℕ} → {b : Space n} →
    (Y : Fin (d + 1) → RealPacketField Tag F n b) → PacketRegimeWitness (Y 0).core → Type 1
  | start {Tag : Type} {n : ℕ} {b : Space n} {X : RealPacketField Tag F n b}
      {B : PacketRegimeWitness X.core} (origin : Origin source X B) (initial : free = origin.oldFree)
      (scheduled : ScheduledPreparedRecorded X.core (fun _ : Fin 1 => X.core)) :
      ScheduledPreparedChain source (F := F) free (d := 0) (fun _ => X) B
  | startRetested {Tag : Type} {n : ℕ} {b : Space n} {X : RealPacketField Tag F n b}
      (origin : PreparedRetestOrigin P A free X)
      (scheduled : ScheduledPreparedRecorded X.core (fun _ : Fin 1 => X.core)) :
      ScheduledPreparedChain source (F := F) free (d := 0) (fun _ => X) origin.anchorMap.anchors
  | absorb {Tag : Type} {n d : ℕ} {b : Space n}
      {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
      (history : ScheduledPreparedChain source (F := F) free Y B)
      (f : PacketFormula (d + 1) n m k) (valid : Stage.wellFormed Y B f)
      (read : PacketFormula.ScheduledPreparedState.Reading Y B (f.value Y))
      (positive : (read.next.fields read.slot).Positive) :
      ScheduledPreparedChain source (F := F) free read.stored read.storedMap.anchors
  | move {Tag : Type} {n l d : ℕ} {b : Space n} {c : Space l}
      {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
      (history : ScheduledPreparedChain source (F := F) free Y B) (M : Move b c)
      (step : Move.ScheduledPreparedMove M Y B) :
      ScheduledPreparedChain source (F := F) free step.slots step.regime
  | narrow {Tag : Type} {n d : ℕ} {b : Space n}
      {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
      (history : ScheduledPreparedChain source (F := F) free Y B) (U : Set (Space n)) (W : Set (Space k))
      (prepared : ScheduledPreparedRawReady Y) (cut : PreparedCut Y B U W) :
      ScheduledPreparedChain source (F := F) free (cut.scheduledSlots prepared) (cut.scheduledScalarMap prepared).anchors
  | implicit {Tag : Type} {n d q : ℕ} {b : Space n} {u : Space q}
      {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)} {B : PacketRegimeWitness (Y 0).core}
      (history : ScheduledPreparedChain source (F := F) free Y B) (idx : Fin q → Fin (d + 1))
      (ready : Stage.SolverReady Y) (regular : Stage.Regular Y idx)
      (step : ScheduledPreparedRegularStep (Stage.system Y idx ready regular) Y B) :
      ScheduledPreparedChain source (F := F) free step.slots step.regime
  | adjust {Tag : Type} {n d : ℕ} {b : Space n}
      {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
      (history : ScheduledPreparedChain source (F := F) free Y B)
      (offset : ℕ → Space (n + k)) (small : Tendsto offset atTop (𝓝 0))
      (fixed : ∀ a i, offset a (Fin.natAdd n (free i)) = 0)
      (ok : RegimeAt (Y 0).core (fun a => B.point a + offset a)) :
      ScheduledPreparedChain source (F := F) free Y ok.choose
  | subsequence {Tag : Type} {n d : ℕ} {b : Space n}
      {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
      (history : ScheduledPreparedChain source (F := F) free Y B) (sub : ℕ → ℕ) (strict : StrictMono sub) :
      ScheduledPreparedChain source (F := F) free Y (reindex B sub strict)

namespace ScheduledPreparedChain

variable {RootTag : Type} {m₀ k₀ n₀ m k : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField RootTag F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {Tag : Type} {n d : ℕ} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- Initial inputs have the datum of their original recipe. Each new
positive product has the datum of its scheduled record.
Source: `04-calculus.tex:90–127,210–241,662–673,1068–1087`. -/
theorem solverReady (H : ScheduledPreparedChain source free Y B) : Stage.SolverReady Y := by
  induction H with
  | start origin _ _ =>
    exact ⟨fun _ => origin.law, fun _ => origin.positive, fun _ => PacketRestriction.refl _, fun _ => rfl⟩
  | startRetested origin _ =>
    cases origin with
    | ofTest _ test =>
      exact ⟨fun _ => test.prepared.complex 0, fun _ => test.positive,
        fun _ => PacketRestriction.refl _, fun _ => rfl⟩
  | absorb _ _ _ read positive ih => exact (read.stored_ready ih.2.1 positive).2
  | move _ _ step ih =>
    exact ⟨step.prepared.complex, fun i => step.positive i (ih.2.1 i), step.compatible, step.domains⟩
  | narrow _ _ _ prepared cut ih =>
    have ready := cut.scheduledRawReady prepared
    exact ⟨ready.1.complex, fun i => cut.scheduledPositive prepared i (ih.2.1 i), ready.2.2⟩
  | implicit _ _ _ _ step _ => exact step.ready
  | adjust _ _ _ _ _ ih => exact ih
  | subsequence _ _ _ ih => exact ih

#print axioms solverReady

end ScheduledPreparedChain

/-- A positive history, including one ending in a regular solve, may be
extended by raw stores and ordinary moves on its selected list.
Source: `04-calculus.tex:191–241,943–953,1068–1105`. -/
inductive ScheduledPreparedRawStack {T : Type} {m₀ k₀ n₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
    {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
    (source : RootCertificate P A) {m k : ℕ} {F : FlagSignature m k}
    (free : Fin k₀ ↪o Fin k) :
    {Tag : Type} → {n d : ℕ} → {b : Space n} →
    (Y : Fin (d + 1) → RealPacketField Tag F n b) → PacketRegimeWitness (Y 0).core → Type 1
  | start {Tag : Type} {n d : ℕ} {b : Space n}
      {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
      (history : ScheduledPreparedChain source free Y B) :
      ScheduledPreparedRawStack source (F := F) free Y B
  | store {Tag : Type} {n d : ℕ} {b : Space n}
      {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
      (earlier : ScheduledPreparedRawStack source (F := F) free Y B)
      (f : PacketFormula (d + 1) n m k)
      (valid : Stage.wellFormed Y B f)
      (read : ScheduledPreparedState.Reading Y B (f.value Y)) :
      ScheduledPreparedRawStack source (F := F) free read.stored read.storedMap.anchors
  | move {Tag : Type} {n l d : ℕ} {b : Space n} {c : Space l}
      {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
      (earlier : ScheduledPreparedRawStack source (F := F) free Y B) (M : Move b c)
      (step : Move.ScheduledPreparedMove M Y B) :
      ScheduledPreparedRawStack source (F := F) free step.slots step.regime
  | narrow {Tag : Type} {n d : ℕ} {b : Space n}
      {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
      (earlier : ScheduledPreparedRawStack source (F := F) free Y B) (U : Set (Space n)) (W : Set (Space k))
      (prepared : ScheduledPreparedRawReady Y) (cut : PreparedCut Y B U W) :
      ScheduledPreparedRawStack source (F := F) free (cut.scheduledSlots prepared) (cut.scheduledScalarMap prepared).anchors
  | subsequence {Tag : Type} {n d : ℕ} {b : Space n}
      {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
      (earlier : ScheduledPreparedRawStack source (F := F) free Y B) (sub : ℕ → ℕ) (strict : StrictMono sub) :
      ScheduledPreparedRawStack source (F := F) free Y (reindex B sub strict)

end Hilbert16.CleanRoom
