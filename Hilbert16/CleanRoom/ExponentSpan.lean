import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.CenterOrders
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CollectedBounds
import Hilbert16.CleanRoom.CollectedNames
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.HalfExponent
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredFactors
/-! # The finite list of exponents for the lifted calculation

Take the moderate exponents in the initial table and the prescribed
width, including its half power and the triangular coefficient rows.
Adjoin the old charges. Using the additive subgroup allows both signs
before the list is written as a list of generators and their inverses.
Source: `05-elimination.tex:264–281,283–317,419–423,452–461,668–671`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r M N : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {α β : Space M} {γ : Space I.m}

def seedList (R : LiftRequest X I L) : List (Space I.m) :=
  [R.width.exponent, halfExponent R.width.exponent] ++
    List.ofFn I.F.coefficient ++ (R.width.formula.exposed I.instructions).exponents ++
    Factors.slotList I.m I.instructions

open Classical in
def fixedSeeds (R : LiftRequest X I L) : Finset (Space I.m) :=
  R.seedList.toFinset.filter (fun γ => R.centerCharge γ)

theorem mem_fixedSeeds : γ ∈ R.fixedSeeds ↔ γ ∈ R.seedList ∧ R.centerCharge γ := by
  classical
  simp only [fixedSeeds, Finset.mem_filter, List.mem_toFinset]

def exponentSpan (R : LiftRequest X I L) : AddSubgroup (Space I.m) :=
  AddSubgroup.closure ((R.fixedSeeds : Set (Space I.m)) ∪
    (fun δ : Space J.m => δ ∘ Fin.cast R.augmented.2.2.2.1.current.choose.symm) ''
      {δ | δ ∈ Factors.inventory J.F J.instructions C.changes})

def inSpan (R : LiftRequest X I L) {M : ℕ} (a : Space M) : Prop :=
  ∀ eq : M = I.m, a ∘ Fin.cast eq.symm ∈ R.exponentSpan

theorem inSpan.seed (mem : γ ∈ R.seedList) (paid : R.centerCharge γ) : R.inSpan γ :=
  fun _ => AddSubgroup.subset_closure (Or.inl (mem_fixedSeeds.mpr ⟨mem, paid⟩))

theorem inSpan.old {δ : Space J.m} (R : LiftRequest X I L)
    (mem : δ ∈ Factors.inventory J.F J.instructions C.changes) : R.inSpan δ :=
  fun _ => AddSubgroup.subset_closure (Or.inr ⟨δ, mem, rfl⟩)

theorem inSpan.zero : R.inSpan (0 : Space M) := fun _ => R.exponentSpan.zero_mem

theorem inSpan.add (one : R.inSpan α) (two : R.inSpan β) : R.inSpan (α + β) :=
  fun eq => R.exponentSpan.add_mem (one eq) (two eq)

theorem inSpan.neg (one : R.inSpan α) : R.inSpan (-α) :=
  fun eq => R.exponentSpan.neg_mem (one eq)

theorem inSpan.reindex (one : R.inSpan α) (eq : N = M) : R.inSpan (α ∘ Fin.cast eq) := by
  subst N
  exact one

theorem inSpan.cast {δ : Space N} (one : R.inSpan α) (eq : M = N) (same : HEq δ α) :
    R.inSpan δ := by
  subst N
  obtain rfl := eq_of_heq same
  exact one

/-- A nonnegative whole term needs no generator. If a term has
a two-sided bound, remember its representation as a product of
the fixed generators to allow a later division. -/
def coveredOrder (R : LiftRequest X I L) {M : ℕ} (a : Space M) : Prop :=
  R.admissibleOrder a ∧ (R.centerCharge a → R.inSpan a)

theorem coveredOrder.seed (mem : γ ∈ R.seedList) (paid : R.admissibleOrder γ) :
    R.coveredOrder γ := ⟨paid, inSpan.seed mem⟩

theorem coveredOrder.zero : R.coveredOrder (0 : Space M) :=
  ⟨admissibleOrder.zero, fun _ => inSpan.zero⟩

theorem coveredOrder.add (calculus : Packages.FormulaPacketClosure source)
    (one : R.coveredOrder α) (two : R.coveredOrder β) : R.coveredOrder (α + β) := by
  refine ⟨one.1.add calculus two.1, fun h => ?_⟩
  obtain ⟨l, r⟩ := h.of_sum calculus one.1 two.1
  exact (one.2 l).add (two.2 r)

theorem coveredOrder.reindex (one : R.coveredOrder α) (eq : N = M) :
    R.coveredOrder (α ∘ Fin.cast eq) := by
  subst N
  exact one

theorem centerCharge.covered (paid : R.centerCharge α) (mem : R.inSpan α) : R.coveredOrder α :=
  ⟨paid.order, fun _ => mem⟩

#print axioms inSpan.old
#print axioms inSpan.add
#print axioms coveredOrder.add

end Hilbert16.CleanRoom.LiftRequest
