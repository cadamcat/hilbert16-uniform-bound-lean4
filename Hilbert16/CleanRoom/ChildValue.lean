import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedOwningIndex
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedOwningTaylorCoefficient
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FiniteTaylorFibers
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.OwningExponentWords
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticAdmission
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.AnalyticEvaluate
import Hilbert16.CleanRoom.AnalyticPrefixJets
import Hilbert16.CleanRoom.AnalyticSource
import Hilbert16.CleanRoom.ChildGap
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InputChildren
import Hilbert16.CleanRoom.InputLabels
import Hilbert16.CleanRoom.PaidSamples
import Hilbert16.CleanRoom.PrefixTransfer
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.PrefixSupport
/-! # The finite owning coefficient on an actual nonterminal transition -/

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

open Hilbert16.CleanRoom.Refinement Hilbert16.ExponentialMonomial Hilbert16.AnalyticOperations

variable (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i))
  {R : PacketRequest M N K c}
  {t : PacketTest G N c (H.inputPlan ok adm laws R).working}
  (E : PacketEvaluation (H.analyticContext ok adm) t)
  (args : ∀ i, PacketEvaluation (H.cutArgument ok adm i) t)
  (fit : H.fitsTerminal ok adm R)
  (same : ∀ i, (args i).lift = E.lift)
  (valid : H.admitsInputs ok adm laws args)

open Hilbert16.AnalyticOperations.ArgumentTaylor

theorem positive_child_gap :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ u i a, a ∈ H.positiveChildren ok u i → δ ≤ a := by
  obtain ⟨δ,pos,small,bound⟩ := H.analytic_child_gap ok
  refine ⟨δ,pos,small,?_⟩
  intro u i a h
  obtain ⟨mem,gt⟩ := Finset.mem_filter.mp h
  exact bound i u.sign u.band a (((H.inputTruncation ok u i).exact_terms a).mp mem).1 gt

/-- At each positive owning exponent the paid output prefix
is the full finite sum over the Taylor words in the original
positive children. Colors, multiplicities and factorials are
those of the original Taylor polynomial.
Source: `04-calculus.tex:245–285,632–652`. -/
theorem analytic_child_value (u : TransitionRequest M) (next : u.band.val + 1 < M)
    {a δ : ℝ} (pos : 0 < a) (within : a < max 0 u.budget + 1)
    (gap : 0 < δ) (sep : ∀ i v, v ∈ H.positiveChildren ok u i → δ ≤ v)
    {p : ℕ} (depth : a < (p : ℝ) * δ) {z : ℂ}
    (paid : Paid (t.weaken (H.inputPlan ok adm laws R).refines)
      u.sign (PacketLabel.child u.band 0 a) z)
    (cover : ∀ i, t.CoverAt (args i).domain (args i).backgroundRawDomain z) :
    ((H.analyticEvaluation ok adm laws E args fit same valid).raw u.sign
      (PacketLabel.child u.band 0 a)).jet [] z =
    finiteTaylorFiberCoefficient (H.positiveChildren ok u) p f
      (fun i => ((args i).raw u.sign ⟨u.band.succ,0⟩).jet [] z)
      (fun i v => ((args i).raw u.sign (PacketLabel.child u.band 0 v)).jet [] z) a := by
  let j : Fin M := ⟨u.band.val+1,next⟩
  let α : Space j.val := Fin.snoc 0 a
  have nz : α ≠ 0 := by
    intro eq
    have e := congrFun eq (Fin.last u.band.val)
    change (Fin.snoc 0 a : Space (u.band.val+1)) (Fin.last u.band.val) = 0 at e
    rw [Fin.snoc_last] at e
    exact pos.ne' e
  apply (H.analyticEvaluation_prefix ok adm laws E args fit same valid
    (j := j) (a := α) paid cover nz).trans
  let Z := H.analyticTuple ok adm laws
  let cut (i) : PrefixTruncation (Z.core i).tree u.sign u.band 0 a :=
    let original := H.inputTruncation ok u i
    ⟨original.cutoff,within,original.terms,original.exact_terms⟩
  refine Eq.trans ?_ (sum_completed_owning_coefficients (A := Z) (budget := a) cut le_rfl gap sep depth
    f (fun i => ((args i).raw u.sign ⟨u.band.succ,0⟩).jet [] z)
      (fun i v => ((args i).raw u.sign (PacketLabel.child u.band 0 v)).jet [] z))
  apply Finset.sum_congr rfl
  intro w _
  refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl ?_)
  intro l _
  have factor := (completedOwningScalar_spec (A := Z) (j := u.band)
    (a := a) (sign := u.sign) w l).2.2.1
  have label : (⟨j.castSucc,exponentCoordinates j.val (w.1.val.get l)⟩ : PacketLabel M) =
      PacketLabel.child u.band 0 (completedOwningScalar (A := Z) (j := u.band) (a := a) w l) := by
    change (⟨j.castSucc,exponentCoordinates (u.band.val+1) (w.1.val.get l)⟩ : PacketLabel M) = _
    rw [factor,owningExponent_coordinates]
    rfl
  rw [label]

#print axioms positive_child_gap
#print axioms analytic_child_value

end Hilbert16.CleanRoom.RawStack
