import Hilbert16.AnalyticOperations.LiftedRepresentatives
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedOwningIndex
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedRawTaylorRepresentatives
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedRawTaylorTree
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.OwningExponentWords
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ZeroCompletedTree
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.FormalChildren
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StageArray
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The finite prefix tree of a calculated analytic expression -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.RawStack

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d s : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : RawStack source Y B)
  {fs : Fin s → PacketFormula (d+1) N M K} {f : ComplexSpace s → ℂ}
  {U : Set (ComplexSpace s)}
  (ok : ∀ i, (H.packet (fs i)).isSome) (adm : Stage.wellFormed Y B (.analytic s f U fs))

open Hilbert16.AnalyticOperations

variable (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i))

/-- Retain the zero child at every earlier prefix in the
alphabet. A later positive child can be used after zero choices
even when an input tree omitted one of those zeros. The raw
letters themselves are the original input functions.
Source: `03-separation.tex:62–76`, `04-calculus.tex:245–285,623–652`. -/
def analyticTree (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i)) :
    PacketTree M N c where
  array := H.analyticSeries ok adm
  children sign j a :=
    (Calculation.formalChildren (Function.support ((H.analyticSeries ok adm) sign).coeff) j a ∪
      completedRawTaylorChildren (H.analyticTuple ok adm laws) sign j a) ∪ {0}
  children_left_finite sign j a bound := by
    rw [union_inter_distrib_right,union_inter_distrib_right]
    exact ((Calculation.finite_children ((H.analyticSeries ok adm) sign).prefixLeftFinite j a bound).union
      (completedRawTaylorChildren_left_finite _ _ _ _ _)).union
        ((finite_singleton 0).subset inter_subset_left)
  absent_leaf sign ν j miss := by
    by_contra active
    exact miss (.inl (.inl (Calculation.formal_path ν active j)))

theorem analyticTree_zero (sign : Bool) (j : Fin M) (a : Space j.val) :
    0 ∈ (H.analyticTree ok adm laws).children sign j a := .inr rfl

/-- A positive owning child remains available for substitution
without any reachability test on the earlier zero path.
Source: `04-calculus.tex:95–109,245–285,632–652`. -/
theorem analyticTree_owning (sign : Bool) (j : Fin M) (i : Fin s) (a : ℝ)
    (pos : 0 < a) (child : a ∈ (H.argument ok i).core.tree.children sign j 0) :
    a ∈ (H.analyticTree ok adm laws).children sign j 0 := by
  refine Or.inl (Or.inr ?_)
  change exponentOfCoordinates (j.val+1) (Fin.snoc 0 a) ∈
    AddSubmonoid.closure (completedPositivePrefixSupport
      (H.analyticTuple ok adm laws) sign ⟨j.val+1,by omega⟩)
  rw [← owningExponent_eq]
  have present := positive_child_completed_reachable (A := H.analyticTuple ok adm laws)
    (sign := sign) (j := j) i a pos child
  exact AddSubmonoid.subset_closure ⟨present.1,i,present.2⟩

#print axioms analyticTree_owning

/-- At a positive prefix use the actual restricted argument
representatives and the finite colored Taylor sum. -/
def prefixRaw (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i))
    (sign : Bool) (α : PacketLabel M) : LiftedFunction Tag (N+K) where
  Representative := CompletedRawTaylorRepresentative (H.analyticTuple ok adm laws) sign α.1 α.2
  tag r := r.base.lift
  domain r := r.domain U
  domain_open r := r.domain_open U
  value r := r.value f
  smooth r := r.smooth U f (analytic_function adm)
  overlap r t tag := r.overlap t tag U f

theorem prefixRaw_independent (sign : Bool) (α : PacketLabel M) :
    (H.prefixRaw ok adm laws sign α).IndependentBefore (fun i => (G.freeNode i).val) α.1.val := by
  intro r x y hx hy ordinary free
  let Z := H.analyticTuple ok adm laws
  have left := (r.mem_domain U x).mp hx
  have right := (r.mem_domain U y).mp hy
  have same : r.base.tuple x = r.base.tuple y := by
    funext i
    exact (Z.core i).raw_independent sign ⟨α.1,0⟩ (r.base.input i) x y
      (mem_iInter.mp (interior_subset left.1).1 i)
      (mem_iInter.mp (interior_subset right.1).1 i) ordinary free
  apply Finset.sum_congr rfl
  intro w _
  rw [same]
  refine congrArg₂ (· * ·) rfl ?_
  apply Finset.prod_congr rfl
  intro j _
  exact (Z.core (w.2.val j)).raw_independent sign
    ⟨α.1,exponentCoordinates α.1.val (w.1.val.get j)⟩ (r.factor w j)
    x y (left.2 w j) (right.2 w j) ordinary free

theorem prefixRaw_absent (sign : Bool) (j : Fin M) (α : Space j.val) (v : ℝ)
    (miss : v ∉ (H.analyticTree ok adm laws).children sign j α)
    (r : (H.prefixRaw ok adm laws sign (PacketLabel.child j α v)).Representative)
    (x : ComplexSpace (N+K)) :
    (H.prefixRaw ok adm laws sign (PacketLabel.child j α v)).value r x = 0 := by
  apply Finset.sum_eq_zero
  intro w _
  exact False.elim (miss (.inl (.inr (completedPrefixTaylorIndex_mem_closure
    (H.analyticTuple ok adm laws) sign (PacketLabel.child j α v).1 (Fin.snoc α v) w))))

#print axioms analyticTree
#print axioms prefixRaw
#print axioms prefixRaw_independent
#print axioms prefixRaw_absent

end Hilbert16.CleanRoom.RawStack
