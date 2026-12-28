import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketAtlases.ImplicitGraphPacketAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ImplicitTailAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CombinedOldOperands
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.GraphListFrame
import Hilbert16.CleanRoom.Calculus.GraphPacketSamples
import Hilbert16.CleanRoom.Calculus.GraphTailSlot
import Hilbert16.CleanRoom.Calculus.PulledBackRawsContract
import Hilbert16.CleanRoom.Calculus.SelectedOldOperands
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RawSolve
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.JointLawOperationPlans
/-! # Joint request receipts for the exact raw pullbacks -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField Tag₀ F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {origin : RootCertificate P A} {Tag : Type} {m n k q d s : ℕ}
  {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : StageHistory origin Y B}
  {indices : Fin q → Fin (d + 1)} {reg : Stage.Regular Y indices}
  {room : PacketRealImplicitRoom (Stage.system Y indices H.ready reg)}
  {branch : RealOrdinaryBranch room.problem}
  {graph : LiftedImplicitGraph (Stage.system Y indices H.ready reg) room branch}

/-- The selected old scalars and raws share one cofinal recut before the implicit calculation.
Source: `04-calculus.tex:46–77,210–241,839–855,1068–1087`. -/
def SelectedOldOperands.RetainedJoint (old : SelectedOldOperands H s) : Prop :=
  ∃ (U : Set (Space (n + q))) (V : Set (Space k))
    (inside : ∀ i, Inside (old.withStored.field i).core U V),
    (∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ a, B.point (τ a) ∈ productSet U V) ∧
    JointGrowth.Listed (recut (old.withStored.field 0).core U V (inside 0))
      (fun i => recut (old.withStored.field i).core U V (inside i))

section Requests

variable {broadOrder identify : ℕ} {marking : ComparisonMarking F b graph.Lift}
  {old : SelectedOldOperands H s}
  {tails : AmbientCoefficientTails (Stage.system Y indices H.ready reg)}
  {basis : OldImplicitTailBasis (Stage.system Y indices H.ready reg)}
  {entry : Fin s → basis.Index} {starts : ∀ i, basis.start (entry i) = 0}
  {library : OldImplicitTailLibrary (Stage.system Y indices H.ready reg) tails basis}
  {atlas : ImplicitTailAtlases library graph} {packet : ImplicitGraphPacketAtlases atlas}
  {Z : Fin s → PacketCore graph.Lift F n b}

/-- One chosen datum per exact output core, with a working request for the entire list.
The response in the request receipt retains each admitted seed's determination.
Source: `04-calculus.tex:46–77,95–122,210–241,839–855,971–1087`. -/
def PulledBackListWith.JointRequests
    (raw : PulledBackListWith graph broadOrder identify marking old entry starts library packet Z)
    (base : Fin s) : Prop :=
  ∃ D : ∀ i, PacketData (Z i), (∀ i, JointGrowth.DatumReceipts (D i)) ∧
    ∀ R, Nonempty (JointGrowth.RequestSelection
      (Y := Stage.graphListAtom (fun i => (raw.2.2.2.1 i).2.1) base) D R)

/-- Admitted families are served at the marks of their own seeds on the exact output list. -/
theorem PulledBackListWith.listed_of_requests
    (raw : PulledBackListWith graph broadOrder identify marking old entry starts library packet Z)
    (base : Fin s) (h : raw.JointRequests base) :
    JointGrowth.Listed (Z base) Z := by
  apply Stage.graphList_listed (fun i => (raw.2.2.2.1 i).2.1) base
  obtain ⟨D, receipts, plans⟩ := h
  refine ⟨D, receipts, fun R => ?_⟩
  obtain ⟨plan⟩ := plans R
  exact ⟨plan.working, plan.requests, plan.fits, plan.order,
    plan.pays, plan.asks, plan.normal, plan.respond⟩

end Requests

section Single

variable {broadOrder identify : ℕ} {marking : ComparisonMarking F b graph.Lift}
  {old : SelectedOldOperands H 1}
  {tails : AmbientCoefficientTails (Stage.system Y indices H.ready reg)}
  {basis : OldImplicitTailBasis (Stage.system Y indices H.ready reg)}
  {entry : Fin 1 → basis.Index} {starts : ∀ i, basis.start (entry i) = 0}
  {library : OldImplicitTailLibrary (Stage.system Y indices H.ready reg) tails basis}
  {atlas : ImplicitTailAtlases library graph} {packet : ImplicitGraphPacketAtlases atlas}
  {Z : Fin 1 → PacketCore graph.Lift F n b}

/-- In the one-member case the graph receipt itself gives the joint law.
Source: `04-calculus.tex:46–77,210–241`. -/
theorem PulledBackListWith.listed_single
    (raw : PulledBackListWith graph broadOrder identify marking old entry starts library packet Z) :
    JointGrowth.Listed (Z 0) Z := by
  have listed : JointGrowth.Listed (Z 0) (fun _ : Fin 1 => Z 0) :=
    JointGrowth.Listed.of_joint (fun _ => FrameAtom.context (Z 0)) (fun _ => Set.Subset.rfl)
      (JointGrowth.single (raw.2.2.2.1 0).1)
  have same : (fun _ : Fin 1 => Z 0) = Z :=
    funext fun i => congrArg Z (Subsingleton.elim 0 i)
  exact same ▸ listed

end Single

/-- Selecting a raw solution is equivalent to supplying the graph with all its finite lists.
Source: `04-calculus.tex:210–241,971–1105`. -/
theorem StageHistory.rawSolve_iff_selected
    (H : StageHistory origin Y B) (indices : Fin q → Fin (d + 1)) (reg : Stage.Regular Y indices) :
    H.RawSolve indices reg ↔ (Stage.solveWithRaws Y B indices H.ready reg).isSome :=
  ⟨H.solve_of_raw indices reg, H.raw_of_solve indices reg⟩

#print axioms SelectedOldOperands.RetainedJoint
#print axioms PulledBackListWith.JointRequests
#print axioms PulledBackListWith.listed_of_requests
#print axioms PulledBackListWith.listed_single
#print axioms StageHistory.rawSolve_iff_selected

end Hilbert16.CleanRoom
