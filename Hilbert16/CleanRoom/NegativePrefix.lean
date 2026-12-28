import Hilbert16.AnalyticOperations.LiftedRepresentatives
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedRawTaylorRepresentatives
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
import Hilbert16.CleanRoom.AnalyticAtlas
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.AnalyticLifts
import Hilbert16.CleanRoom.AnalyticPrefix
import Hilbert16.CleanRoom.AnalyticRaw
import Hilbert16.CleanRoom.AnalyticTerminal
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StageArray
import Hilbert16.CleanRoom.Store
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The negative prefixes of the computed analytic atlas -/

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

open Hilbert16.AnalyticOperations Hilbert16.ExponentialMonomial

variable (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i))

/-- Once a prefix has negative order, the current exponent
cannot alter its sign. Source: `04-calculus.tex:245–285,494–537`. -/
theorem negative_snoc {l : ℕ} (a : Space l)
    (neg : exponentOfCoordinates l a < 0) (v : ℝ) :
    exponentOfCoordinates (l+1) (Fin.snoc a v) < 0 := by
  induction l with
  | zero => exact False.elim (neg.ne (Subsingleton.elim (α := PUnit) _ _))
  | succ l ih =>
    have eq : (Fin.snoc a v : Space (l+2)) =
        Fin.cons (a 0) (Fin.snoc (Fin.tail a) v : Space (l+1)) := by
      rw [Fin.cons_snoc_eq_snoc_cons,Fin.cons_self_tail]
    rw [eq]
    change toLex (a 0,exponentOfCoordinates l (Fin.tail a)) <
      toLex ((0 : ℝ),(0 : Retest.FlagExponent l)) at neg
    simp only [exponentOfCoordinates,Fin.cons_zero,Fin.tail_cons]
    apply Prod.Lex.toLex_lt_toLex.mpr
    rcases Prod.Lex.toLex_lt_toLex.mp neg with h | ⟨eq₀,h⟩
    · exact .inl h
    · exact .inr ⟨eq₀,ih (Fin.tail a) h⟩

theorem negative_prefix_formula (sign : Bool) (α : PacketLabel M)
    (neg : exponentOfCoordinates α.1.val α.2 < 0)
    (r : (H.prefixRaw ok adm laws sign α).Representative)
    (x : ComplexSpace (N+K)) :
    (H.prefixRaw ok adm laws sign α).value r x = 0 := by
  apply Finset.sum_eq_zero
  intro w _
  have mem := (mem_completedPrefixCoefficientWords (H.analyticTuple ok adm laws)
    sign α.1 α.2 w.1.val).mp w.1.property
  have bound : 0 ≤ w.1.val.sum := List.sum_nonneg fun i hi => (mem.1 i hi).1.le
  exact False.elim (neg.not_ge (mem.2 ▸ bound))

/-- For analytic substitution, negative prefixes are literally
zero. At a proper band the ordered word fiber is empty. At the
terminal depth use the normalized coefficient of the calculated
array. Source: `04-calculus.tex:233–236,245–285,623–652`. -/
theorem negative_raw (sign : Bool) (α : PacketLabel M)
    (neg : exponentOfCoordinates α.1.val α.2 < 0)
    (r : (H.analyticRaw ok adm laws sign α).Representative) :
    (H.analyticRaw ok adm laws sign α).value r = 0 := by
  revert r
  rcases α with ⟨l,a⟩
  induction l using Fin.lastCases with
  | last =>
    change ∀ r, (H.analyticRaw ok adm laws sign (PacketLabel.leaf M a)).value r = 0
    rw [H.analyticRaw_leaf]
    intro r
    have absent := H.analyticSeries_positive ok adm sign _ neg
    exact funext fun x => congrFun (H.terminal_zero ok adm sign a absent) (ordinaryProjection x)
  | cast j =>
    have ne : a ≠ 0 := by
      intro eq
      subst a
      exact neg.ne (exponentOfCoordinates_zero _)
    have cut : H.analyticRaw ok adm laws sign ⟨j.castSucc,a⟩ =
        H.prefixRaw ok adm laws sign ⟨j.castSucc,a⟩ := by
      simp only [analyticRaw,Fin.val_castSucc,dite_eq_right j.isLt.ne,ite_eq_right ne]
    rw [cut]
    exact fun r => funext (H.negative_prefix_formula ok adm laws sign _ neg r)

#print axioms negative_snoc
#print axioms negative_prefix_formula
#print axioms negative_raw

end Hilbert16.CleanRoom.RawStack
