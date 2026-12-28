import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularDatumLaw
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.OldList
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RawMove
import Hilbert16.CleanRoom.RawPullback
import Hilbert16.CleanRoom.RawSolve
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StackCoherence
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # A common jet order and repeated raw operations on a finite stack -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace RawStack

variable {Tag : Type} {M K l d q : ℕ} {G : FlagSignature M K} {c : Space l} {r : Space q}
  {Y : Fin (d+1) → RealPacketField Tag G l c} {B : PacketRegimeWitness (Y 0).core}

open Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply in
/-- Each slot has a datum carrying both its complex test laws and
coherence at the fixed common order. The order is independent of
later derivative words and transition budgets.
Source: `04-calculus.tex:223–241,927–939,1068–1087`. -/
def Identifies (Y : Fin (d+1) → RealPacketField Tag G l c) (order : ℕ) : Prop :=
  ∀ j, ∃ D : PacketData (Y j).core,
    (Nonempty (RoomComplexPathSupply (Y j).core D) ∧
      CertifiedFamilyStartRestrictions D.uniform_forward_anchors ∧
      CertifiedFamilyRebaseDomains D.uniform_forward_anchors ∧
      AvailabilityLabelGrowth D.availability D.uniform_forward_anchors.growthBound) ∧
    Nonempty (PacketCoherence (Y j).core order D.plan)

/-- Check every previous scalar family at a single order. This includes the slots retained before
any later graph substitution. -/
def Coherent (order : ℕ) :
    {Tag : Type} → {l d : ℕ} → {c : Space l} →
    {Y : Fin (d+1) → RealPacketField Tag G l c} → {B : PacketRegimeWitness (Y 0).core} →
    RawStack source Y B → Prop
  | _,_,_,_,_,_,.start H => H.endpoint.stackOrder ≤ order
  | _,_,_,_,_,_,.carry H .. => H.endpoint.stackOrder ≤ order
  | _,_,_,_,_,_,.store (Y := Z) prev .. => prev.Coherent order ∧ Identifies Z order
  | _,_,_,_,_,_,.move (Y := Z) prev .. => prev.Coherent order ∧ Identifies Z order
  | _,_,_,_,_,_,.narrow (Y := Z) prev .. => prev.Coherent order ∧ Identifies Z order
  | _,_,_,_,_,_,.select (Y := Z) prev .. => prev.Coherent order ∧ Identifies Z order
  | _,_,_,_,_,_,.solve (Y := Z) prev .. => prev.Coherent order ∧ Identifies Z order

/-- All current slots are operands, even if they had negative
order on a previous chart. A bounded expression is positive and
then has an ordinary limit. Its core admits a datum carrying
the angular estimates and the uniform responses on which the
estimates hold, including weighted decay with the earliest
differentiated free index.
Source: `04-calculus.tex:46–77,197–241,494–605,1068–1105`. -/
def Arithmetic (H : RawStack source Y B) : Prop :=
  (∃ order, H.Coherent order ∧ Identifies Y order) ∧ (Y 0).Positive ∧
  Compatible (Y 0).core (fun i => (Y i).core) ∧
  (∀ i, (Y i).core.realDomain = (Y 0).core.realDomain) ∧
  ∀ f, Stage.wellFormed Y B f →
    ∃ ok : (f.interpret Y B).isSome,
      let Q := (f.interpret Y B).get ok
      Result (fun i => (Y i).core) B (f.value Y) Q ∧
        (Q.Positive → Nonempty (OrdinaryPacketLimit Q) ∧ AngularDatumLaw Q.core) ∧
        ∃ cut : Stage.canStore Y B f ok, ∃ s : ℕ → ℕ, StrictMono s ∧
          RegimeAt (Stage.store Y B f ok cut 0).core (B.point ∘ s)

/-- The current raw library survives every ordinary change and
each restriction retaining the chosen anchors. New passive entries
and the old free inputs are evaluated at the same indices.
Source: `04-calculus.tex:185–241,1068–1105,1121–1133`. -/
def Ordinary (_ : RawStack source Y B) : Prop :=
  (∀ {l' : ℕ} {b' : Space l'} (M : Move c b'),
    ∃ built : M.RawPull Y, ∃ sub : ℕ → ℕ, StrictMono sub ∧
      RegimeAt (M.rawSlots Y built 0).core (M.sample K (B.point ∘ sub))) ∧
  ∀ (U : Set (Space l)) (W : Set (Space K)), Inside (Y 0).core U W →
    (∀ a, B.point a ∈ productSet U W) → Stage.cuttable Y U W

/-- At the next solve only the indexed equations are required
to be positive. The other raw slots travel on the same graph.
The entire new library is available on a selected subsequence.
Source: `04-calculus.tex:210–241,1068–1105`. -/
def Systems {Z : Fin (d+1) → RealPacketField Tag G (l+q) (Fin.append c r)}
    {W : PacketRegimeWitness (Z 0).core} (_ : RawStack source Z W) : Prop :=
  ∀ idx : Fin q → Fin (d+1), (∀ j, (Z (idx j)).Positive) →
    ∀ reg : Stage.Regular (Stage.subsystem Z idx) Fin.succ,
    ∃ ready : Stage.SolverReady (Stage.subsystem Z idx),
    ∃ built : Stage.RawStep Z W idx ready reg,
    ∀ {s : ℕ} (fs : Fin s → PacketFormula (d+1) (l+q) M K)
      (formed : (Stage.evaluateList Z W fs).isSome),
      ∃ sub : ℕ → ℕ, StrictMono sub ∧
        RegimeAt ((built.library fs formed).slots 0).core
          (fun a => eraseGraphState (W.point (sub a)))

end RawStack

/-- Retain the old raw pullbacks of the actual first implicit
change and iterate on their enlarged list. That list itself is
the input to the next formula or regular square.
Source: `04-calculus.tex:210–241,1068–1105`. -/
def StackCalculus (source : RootCertificate P A) : Prop :=
  (∀ {Tag : Type} {M K l d : ℕ} {G : FlagSignature M K} {c : Space l}
    {Y : Fin (d+1) → RealPacketField Tag G l c} {B : PacketRegimeWitness (Y 0).core}
    (H : RawStack source Y B), H.Arithmetic ∧ H.Ordinary) ∧
  ∀ {Tag : Type} {M K l d q : ℕ} {G : FlagSignature M K} {c : Space l} {r : Space q}
    {Y : Fin (d+1) → RealPacketField Tag G (l+q) (Fin.append c r)}
    {B : PacketRegimeWitness (Y 0).core},
    (∀ H : RawStack source Y B, H.Systems) ∧
    ∀ (H : StageHistory source Y B) (idx : Fin q → Fin (d+1)) (reg : Stage.Regular Y idx)
      (ok : (Stage.solveWithRaws Y B idx H.ready reg).isSome) {s : ℕ}
      (fs : Fin s → PacketFormula (d+1) (l+q) M K) (formed : (Stage.evaluateList Y B fs).isSome),
      ∃ sub : ℕ → ℕ, StrictMono sub ∧
        RegimeAt ((H.rawLibrary idx reg ok fs formed).slots 0).core
          (fun a => eraseGraphState (B.point (sub a)))

#print axioms RawStack.Coherent
#print axioms RawStack.Arithmetic
#print axioms StackCalculus

end Hilbert16.CleanRoom
