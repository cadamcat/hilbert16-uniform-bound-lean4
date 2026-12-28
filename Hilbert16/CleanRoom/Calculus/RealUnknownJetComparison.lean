import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Equation
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.EquationAppend
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Field
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.ImplicitRoots.ComplexGraph
import Hilbert16.ImplicitRoots.ComplexJets
import Hilbert16.ImplicitRoots.Contraction
/-! # The real unknown derivative from the ordinary jet -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ImplicitRoots
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}

/-- First ordinary jets control the whole unknown derivative, with the
original independent free inputs fixed. Source: `04-calculus.tex:675–687`. -/
theorem squareUnknownDerivative_comparison (S : RealSquarePacketSystem P)
    (limit : Space (n + q) → Space q) (y : Space (n + k)) (x : Space q)
    (admissible : Fin.append y x ∈ squareRealDomain S)
    (hlimit : DifferentiableAt ℝ limit (Fin.append (packetOrdinaryInput y) x))
    {ε : ℝ} (positive : 0 < ε)
    (jets : ∀ i,
      ‖(S.field i).ordinaryJet 1 (realOrdinaryGraphInput y x) -
        iteratedFDeriv ℝ 1 (fun t => limit t i) (Fin.append (packetOrdinaryInput y) x)‖ ≤ ε) :
    ‖fderiv ℝ (fun u => S.equation (Fin.append y u)) x -
      fderiv ℝ (fun u => limit (Fin.append (packetOrdinaryInput y) u)) x‖ ≤ ε := by
  let c := packetOrdinaryInput y
  let w := packetFreeInput y
  let t := Fin.append c x
  let inject : Space q →L[ℝ] Space (n + q) :=
    (appendL ℝ ℝ n q).comp (ContinuousLinearMap.inr ℝ _ _)
  have inject_apply (v : Space q) : inject v = Fin.append (0 : Space n) v := by
    change appendL ℝ ℝ n q (0, v) = _
    rw [appendL_apply]
  have inorm (v : Space q) : ‖inject v‖ ≤ ‖v‖ := by
    rw [inject_apply]
    exact (norm_fin_append_le _ _).trans (by simp)
  have hInsert : HasFDerivAt (fun v => Fin.append c v) inject x := by
    have h := (appendL ℝ ℝ n q).hasFDerivAt.comp x (hasFDerivAt_prodMk_right c x)
    simpa only [inject, Function.comp_def, appendL_apply] using h
  have hGraph : DifferentiableAt ℝ (fun u => S.equation (Fin.append y u)) x := by
    have appendDiff : DifferentiableAt ℝ (fun u => Fin.append y u) x := by
      simpa only [Function.comp_def, appendL_apply] using
        ((appendL ℝ ℝ (n + k) q).hasFDerivAt.comp x (hasFDerivAt_prodMk_right y x)).differentiableAt
    exact (squareRealEquation_analytic S _ admissible).differentiableAt.comp x appendDiff
  let D := fderiv ℝ (fun v => S.equation (Fin.append y v)) x
  let L := fderiv ℝ (fun v => limit (Fin.append c v)) x
  have domain (i : Fin q) : realOrdinaryGraphInput y x ∈ (S.tuple.core i).realDomain := by
    have old : squareRealProjection n k q (Fin.append y x) ∈
        S.context.realDomain ∩ ⋂ i, (S.tuple.core i).realDomain := admissible
    simpa only [squareRealProjection_append] using mem_iInter.mp old.2 i
  have readFree : packetFreeInput (realOrdinaryGraphInput y x) = w := by
    funext j
    exact Fin.append_right _ _ _
  have readOrdinary : packetOrdinaryInput (realOrdinaryGraphInput y x) = t := by
    funext j
    exact Fin.append_left _ _ _
  apply ContinuousLinearMap.opNorm_le_bound _ positive.le
  intro v
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  let f := fun t => (S.field i).value (Fin.append t w)
  let g := fun t => limit t i
  let π := (ContinuousLinearMap.proj i : Space q →L[ℝ] ℝ)
  have centralDiff : DifferentiableAt ℝ f t := by
    have appendDiff : DifferentiableAt ℝ (fun u => Fin.append u w) t := by
      simpa only [Function.comp_def, appendL_apply] using
        ((appendL ℝ ℝ (n + q) k).hasFDerivAt.comp t (hasFDerivAt_prodMk_left t w)).differentiableAt
    exact ((S.field i).analytic _ (domain i)).differentiableAt.comp t appendDiff
  have limitDiff : DifferentiableAt ℝ g t := π.differentiableAt.comp t hlimit
  have oldDerivative : D v i = fderiv ℝ f t (inject v) := by
    have coordinate := (π.hasFDerivAt.comp x hGraph.hasFDerivAt).fderiv
    have chain := (centralDiff.hasFDerivAt.comp x hInsert).fderiv
    have eq : (π ∘ fun u => S.equation (Fin.append y u)) = f ∘ fun u => Fin.append c u :=
      funext fun u => S.equation_append y u i
    rw [eq, chain] at coordinate
    exact congrArg (fun l : Space q →L[ℝ] ℝ => l v) coordinate.symm
  have limitDerivative : L v i = fderiv ℝ g t (inject v) := by
    have coordinate := (π.hasFDerivAt.comp x (hlimit.comp x hInsert.differentiableAt).hasFDerivAt).fderiv
    have chain := (limitDiff.hasFDerivAt.comp x hInsert).fderiv
    change fderiv ℝ (g ∘ fun u => Fin.append c u) x = π.comp L at coordinate
    rw [chain] at coordinate
    exact congrArg (fun l : Space q →L[ℝ] ℝ => l v) coordinate.symm
  have small : ‖iteratedFDeriv ℝ 1 f t - iteratedFDeriv ℝ 1 g t‖ ≤ ε := by
    have bound := jets i
    change ‖iteratedFDeriv ℝ 1
      (fun t => (S.field i).value (Fin.append t (packetFreeInput (realOrdinaryGraphInput y x))))
      (packetOrdinaryInput (realOrdinaryGraphInput y x)) - iteratedFDeriv ℝ 1 g t‖ ≤ ε at bound
    rw [readFree, readOrdinary] at bound
    exact bound
  let word : Fin 1 → Space (n + q) := fun _ => inject v
  calc
    ‖(D - L) v i‖ = ‖(iteratedFDeriv ℝ 1 f t - iteratedFDeriv ℝ 1 g t) word‖ := by
      simp only [ContinuousLinearMap.sub_apply, Pi.sub_apply, oldDerivative, limitDerivative,
        ContinuousMultilinearMap.sub_apply, iteratedFDeriv_one_apply, word]
    _ ≤ ‖iteratedFDeriv ℝ 1 f t - iteratedFDeriv ℝ 1 g t‖ * ‖inject v‖ := by
      simpa only [Fin.prod_univ_one, word] using
        (iteratedFDeriv ℝ 1 f t - iteratedFDeriv ℝ 1 g t).le_opNorm word
    _ ≤ ε * ‖v‖ := mul_le_mul small (inorm v) (norm_nonneg _) positive.le

#print axioms squareUnknownDerivative_comparison

end Hilbert16.CleanRoom
