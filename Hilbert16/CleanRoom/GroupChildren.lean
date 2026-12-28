import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ArgumentRemainder
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedOwningIndex
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedRawTaylorTree
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FiniteTaylorExpansion
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FiniteTaylorFibers
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.AnalyticDemand
import Hilbert16.CleanRoom.AnalyticPrefix
import Hilbert16.CleanRoom.ChildJet
import Hilbert16.CleanRoom.FormalChildren
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InputChildren
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SampleLetter
import Hilbert16.CleanRoom.SharedWeight
import Hilbert16.CleanRoom.StageArray
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.WeightedTable
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Grouping the actual finite Taylor expansion by owning exponent -/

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

open Hilbert16.CleanRoom.Refinement Hilbert16.PacketCalculus
open Hilbert16.ExponentialMonomial Hilbert16.AnalyticOperations

variable (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i))
  {R : PacketRequest M N K c} {r : ℕ}
  {t : PacketTest G N c (H.analyticDemand ok adm laws R r).working}
  (E : PacketEvaluation (H.analyticContext ok adm) t)
  (args : ∀ i, PacketEvaluation (H.cutArgument ok adm i) t)
  (same : ∀ i, (args i).lift = E.lift)
  (u : TransitionRequest M) (hu : u ∈ R.transitions)
  {z : ℂ} (fringe : z ∈ (t.geometry.room u.sign u.band).fringe)
  (zero : u.prefixValues = 0)

open Hilbert16.AnalyticOperations.ArgumentTaylor

/-- The summation variable for a finite polynomial in the
positive children. Each word has its original color indices.
Source: `04-calculus.tex:245–285,632–652`. -/
def totals (ok : ∀ i, (H.packet (fs i)).isSome) (u : TransitionRequest M) (p : ℕ) :=
  finiteTaylorExponents (H.positiveChildren ok u) p

include adm laws in
theorem total_child {a : ℝ} {p : ℕ} (hit : a ∈ H.totals ok u p) :
    a ∈ (H.analyticTree ok adm laws).children u.sign u.band 0 := by
  classical
  obtain ⟨v,_,eq⟩ := Finset.mem_image.mp hit
  let Z := H.analyticTuple ok adm laws
  let cut (i) : PrefixTruncation (Z.core i).tree u.sign u.band 0 u.budget :=
    H.inputTruncation ok u i
  have item := finiteToCompletedOwningTaylorIndex (A := Z) cut v eq
  exact Or.inl (Or.inr (completedPrefixTaylorIndex_mem_closure Z u.sign _ _ item))

/-- The coefficient table is read from the same functions on
which all the independent jets of the input tuple are evaluated.
The outer tuple uses the next depth, and the weight is evaluated
at the inner one. Source: `04-calculus.tex:141–173,245–285,632–652`. -/
def fiberAt {R' : PacketRequest M N K c} {t' : PacketTest G N c R'}
    (args : ∀ i, PacketEvaluation (H.cutArgument ok adm i) t')
    (u : TransitionRequest M) (z : ℂ) (p : ℕ) (a : ℝ) (x : ComplexSpace (N+K)) : ℂ :=
  finiteTaylorFiberCoefficient (H.positiveChildren ok u) p f
    (fun i => letter (args i) u.sign ⟨u.band.succ,0⟩ z x)
    (fun i l => letter (args i) u.sign (PacketLabel.child u.band 0 l) z x) a

theorem childSum_grouped (p : ℕ) (x : ComplexSpace (N+K)) :
    let w := H.owningRoom ok adm E u.sign u.band fringe.1
    let y := fun i => letter (args i) u.sign ⟨u.band.succ,0⟩ z x
    polynomial p f y (H.childSum ok adm laws E args u fringe x) =
      ∑ a ∈ H.totals ok u p,
        Complex.exp (-(a : ℂ) * w.scaleValue u.band x) *
          H.fiberAt ok adm args u z p a x := by
  intro w y
  let value := fun i l => letter (args i) u.sign (PacketLabel.child u.band 0 l) z x
  refine Eq.trans ?_ (polynomial_weighted_children_grouped
    (H.positiveChildren ok u) p f y value (w.scaleValue u.band x))
  apply congrArg (polynomial p f y)
  funext i
  exact (Finset.sum_coe_sort (s := H.positiveChildren ok u i)
    (f := fun a => Complex.exp (-(a : ℂ) * w.scaleValue u.band x) * value i a)).symm

#print axioms total_child
#print axioms childSum_grouped

end Hilbert16.CleanRoom.RawStack
