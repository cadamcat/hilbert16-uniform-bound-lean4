import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.LocalElimination.TestLaws
/-! # The common chart after storing one more expression -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}

def RegimeAt (K : PacketCore Tag F n b) (x : ℕ → Space (n + k)) : Prop :=
  ∃ B : PacketRegimeWitness K, B.point = x

namespace Stage

variable (Y : Fin (d + 1) → RealPacketField Tag F n b) (B : PacketRegimeWitness (Y 0).core)

/-- A list of positive slots with one set of actual independent inputs
and determinations. Source: `04-calculus.tex:95–109,223–241`,
`05-elimination.tex:48–58,283–288`. -/
def Ready : Prop :=
  JointGrowth.Recorded (Y 0).core (fun i => (Y i).core) ∧ (∀ i, (Y i).Positive) ∧
  Compatible (Y 0).core (fun i => (Y i).core) ∧
  ∀ i, (Y i).core.realDomain = (Y 0).core.realDomain

/-- The context is positive, while every raw member stays in the joint list. -/
def RawReady : Prop :=
  JointGrowth.Recorded (Y 0).core (fun i => (Y i).core) ∧ (Y 0).Positive ∧
    Compatible (Y 0).core (fun i => (Y i).core) ∧
    ∀ i, (Y i).core.realDomain = (Y 0).core.realDomain

theorem Ready.raw {Y : Fin (d + 1) → RealPacketField Tag F n b} (h : Ready Y) : RawReady Y :=
  ⟨h.1, h.2.1 0, h.2.2⟩

theorem Ready.law {Y : Fin (d + 1) → RealPacketField Tag F n b} (h : Ready Y)
    (i : Fin (d + 1)) : ComplexDatumLaw (Y i).core :=
  h.1.complex i

/-- The context and positive equations supply their own data to the square solver. -/
def SolverReady : Prop :=
  (∀ i, ComplexDatumLaw (Y i).core) ∧ (∀ i, (Y i).Positive) ∧
    Compatible (Y 0).core (fun i => (Y i).core) ∧
    ∀ i, (Y i).core.realDomain = (Y 0).core.realDomain

theorem Ready.solver {Y : Fin (d + 1) → RealPacketField Tag F n b} (h : Ready Y) : SolverReady Y :=
  ⟨h.law, h.2⟩

instance {Y : Fin (d + 1) → RealPacketField Tag F n b} : Coe (Ready Y) (SolverReady Y) :=
  ⟨Ready.solver⟩

def wellFormed (f : PacketFormula (d + 1) n m k) : Prop :=
  f.Admissible B.point b (fun i => (Y i).value) (Y 0).scale

def cuttable (U : Set (Space n)) (W : Set (Space k)) : Prop :=
  ∃ h : ∀ i, Inside (Y i).core U W,
    JointGrowth.Recorded (recut (Y 0).core U W (h 0)) (fun i => recut (Y i).core U W (h i))

def cut (U : Set (Space n)) (W : Set (Space k)) (h : cuttable Y U W) (i : Fin (d + 1)) :=
  recutField U W (Y i) (h.choose i) (h.choose_spec.complex i)

theorem ready_cut (ready : Ready Y) (U : Set (Space n)) (W : Set (Space k))
    (h : cuttable Y U W) : Ready (cut Y U W h) := by
  refine ⟨h.choose_spec, ready.2.1, ?_, fun _ => rfl⟩
  intro i
  have H := ready.2.2.1 i
  exact ⟨H.backgroundAtlas, H.background, H.logarithm, H.lift, Subset.rfl,
    fun R => ⟨R, R.refines_refl, fun T => Eventually.of_forall T.point_admissible⟩⟩

variable (f : PacketFormula (d + 1) n m k) (ok : (f.interpret Y B).isSome)

def stored (ok : (f.interpret Y B).isSome) : Fin (d + 1 + 1) → RealPacketField Tag F n b :=
  Fin.snoc Y ((f.interpret Y B).get ok)

/-- Cut every old slot to precisely the output domain. Source:
`04-calculus.tex:223–241`, `05-elimination.tex:283–288,319–328`. -/
def canStore (ok : (f.interpret Y B).isSome) : Prop :=
  let K := ((f.interpret Y B).get ok).core
  cuttable (stored Y B f ok) K.ordinaryDomain K.freeDomain

def store (h : canStore Y B f ok) :=
  cut (stored Y B f ok) ((f.interpret Y B).get ok).core.ordinaryDomain
    ((f.interpret Y B).get ok).core.freeDomain h

theorem ready_store (ready : Ready Y) (positive : ((f.interpret Y B).get ok).Positive)
    (h : canStore Y B f ok) : Ready (store Y B f ok h) := by
  have H := PacketFormula.interpret_restriction Y B ready.2.2.1 f (Option.some_get ok).symm
  have pos : ∀ i, (stored Y B f ok i).Positive := by
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [stored, Fin.snoc_last] using positive
    | cast j => simpa only [stored, Fin.snoc_castSucc] using ready.2.1 j
  have compat : Compatible (Y 0).core (fun i => (stored Y B f ok i).core) := by
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [stored, Fin.snoc_last] using H
    | cast j => simpa only [stored, Fin.snoc_castSucc] using ready.2.2.1 j
  refine ⟨h.choose_spec, pos, ?_, fun _ => rfl⟩
  intro i
  exact ⟨(compat i).backgroundAtlas.trans (compat 0).backgroundAtlas.symm,
    (compat i).background.trans (compat 0).background.symm,
    (compat i).logarithm.trans (compat 0).logarithm.symm,
    (compat i).lift.trans (compat 0).lift.symm, Subset.rfl,
    fun R => ⟨R, R.refines_refl, fun T => Eventually.of_forall T.point_admissible⟩⟩

theorem store_domain (h : canStore Y B f ok) (i : Fin (d + 1 + 1)) :
    (store Y B f ok h i).core.realDomain = ((f.interpret Y B).get ok).core.realDomain := by
  ext x
  exact (((f.interpret Y B).get ok).core.real_domain_product x).symm

#print axioms ready_cut
#print axioms ready_store
#print axioms store_domain

end Stage
end Hilbert16.CleanRoom
