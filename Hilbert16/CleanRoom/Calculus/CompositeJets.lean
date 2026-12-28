import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.HistoryComparison
/-! # The finite jet of the actual composite real branch -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped ContDiff Topology

private theorem composition_jet {p : ℕ} {f f' : ℝ → Space p} {g : Space p → ℂ} {a : ℝ} {r : ℕ}
    (smooth : ContDiffAt ℝ r f a) (smooth' : ContDiffAt ℝ r f' a)
    (outer : ContDiffAt ℝ r g (f a))
    (jets : ∀ j ≤ r, iteratedFDeriv ℝ j f a = iteratedFDeriv ℝ j f' a) :
    ∀ j ≤ r, realJet j (g ∘ f) a = realJet j (g ∘ f') a := by
  have at_anchor : f a = f' a := by
    simpa only [iteratedFDeriv_zero_apply] using
      congrArg (fun D => D (fun _ : Fin 0 => 0)) (jets 0 (Nat.zero_le r))
  have outer' : ContDiffAt ℝ r g (f' a) := by
    simpa only [← at_anchor] using outer
  intro j hj
  have hj' : (j : ℕ∞ω) ≤ r := by exact_mod_cast hj
  simp only [realJet, ← iteratedDeriv_eq_iterate, iteratedDeriv_eq_iteratedFDeriv]
  rw [iteratedFDeriv_comp outer smooth hj', iteratedFDeriv_comp outer' smooth' hj', ← at_anchor]
  congr 1
  unfold FormalMultilinearSeries.taylorComp
  apply Finset.sum_congr rfl
  intro c _
  unfold FormalMultilinearSeries.compAlongOrderedFinpartition
  congr 1
  funext i
  exact jets (c.partSize i) ((c.partSize_le i).trans hj)

/-- Finite identifying jets give equal jets of the actual independent input
on the common real column. Source: `04-calculus.tex:695–713,825–839,927–939`. -/
theorem realSourcePath_fderiv_eq_of_identifying_jets {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R R' : PacketRequest m n k b} (T : PacketTest F n b R) (U : PacketTest F n b R')
    {r : ℕ} {z : ℂ} (matched : TestsJetEquivalent r T U z)
    (smooth : ContDiffAt ℝ r (packetRealSourcePath T) z.re)
    (smooth' : ContDiffAt ℝ r (packetRealSourcePath U) z.re) :
    ∀ a ≤ r, iteratedFDeriv ℝ a (packetRealSourcePath T) z.re =
      iteratedFDeriv ℝ a (packetRealSourcePath U) z.re := by
  intro a ha
  have coords (j : Fin (n + k)) :
      realJet a (fun t => ((packetRealSourcePath T t j : ℝ) : ℂ)) z.re =
        realJet a (fun t => ((packetRealSourcePath U t j : ℝ) : ℂ)) z.re := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa only [packetRealSourcePath, Fin.append_left] using matched.2.2 a ha i
    · simp only [packetRealSourcePath, Fin.append_right, matched.1]
  have ha' : (a : ℕ∞ω) ≤ r := by exact_mod_cast ha
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  congr 1
  funext j
  let L : Space (n + k) →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)
  have observe : iteratedDeriv a (L ∘ packetRealSourcePath T) z.re =
      iteratedDeriv a (L ∘ packetRealSourcePath U) z.re := by
    change iteratedDeriv a (fun t => (packetRealSourcePath T t j : ℂ)) z.re =
      iteratedDeriv a (fun t => (packetRealSourcePath U t j : ℂ)) z.re
    simpa only [iteratedDeriv_eq_iterate, realJet] using coords j
  have eqLeft := L.iteratedFDeriv_comp_left smooth ha'
  have eqRight := L.iteratedFDeriv_comp_left smooth' ha'
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv, eqLeft, eqRight] at observe
  exact Complex.ofReal_injective observe

/-- The real composite solution jets are fixed by the prescribed source
jets at the identification order. Only the finite source jets and their one
free path enter the chain rule on the actual regular branch.
Source: `04-calculus.tex:825–839,927–939`. -/
theorem branchRealJets_eq_of_identifying_jets {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
    {R R' : PacketRequest m n k b} (T : PacketTest F n b R) (U : PacketTest F n b R')
    {problem : RealRegularImplicitProblem (n + k) q} (branch : RealOrdinaryBranch problem)
    {r : ℕ} {z : ℂ} (matched : TestsJetEquivalent r T U z)
    (smooth : ContDiffAt ℝ r (packetRealSourcePath T) z.re)
    (smooth' : ContDiffAt ℝ r (packetRealSourcePath U) z.re)
    (admitted : packetRealSourcePath T z.re ∈ problem.sourceDomain) :
    ∀ a ≤ r, ∀ i : Fin q,
      realJet a (fun t => (branch.value (packetRealSourcePath T t) i : ℂ)) z.re =
      realJet a (fun t => (branch.value (packetRealSourcePath U t) i : ℂ)) z.re := by
  have jets := realSourcePath_fderiv_eq_of_identifying_jets T U matched smooth smooth'
  intro a ha i
  let L : Space q →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)
  have outer : ContDiffAt ℝ r (L ∘ branch.value) (packetRealSourcePath T z.re) :=
    L.contDiff.comp_contDiffAt _ ((branch.analytic _ admitted).contDiffAt)
  exact composition_jet smooth smooth' outer jets a ha

/-- The selected tests have equal composite real Taylor centers at the
fixed identification order. Only the finite source jets and their one
free path enter the chain rule on the actual regular branch.
Source: `04-calculus.tex:825–839,927–939`. -/
theorem branchTaylor_eq_of_identifying_jets {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
    {R R' : PacketRequest m n k b} (T : PacketTest F n b R) (U : PacketTest F n b R')
    {problem : RealRegularImplicitProblem (n + k) q} (branch : RealOrdinaryBranch problem)
    {r : ℕ} {z : ℂ} (matched : TestsJetEquivalent r T U z)
    (smooth : ContDiffAt ℝ r (packetRealSourcePath T) z.re)
    (smooth' : ContDiffAt ℝ r (packetRealSourcePath U) z.re)
    (admitted : packetRealSourcePath T z.re ∈ problem.sourceDomain) :
    branchTaylor branch.value T r z = branchTaylor branch.value U r z := by
  funext i
  have compare a (ha : a ≤ r) :=
    branchRealJets_eq_of_identifying_jets T U branch matched smooth smooth' admitted a ha i
  unfold branchTaylor realTaylor
  apply Finset.sum_congr rfl
  intro j hj
  exact congrArg (fun c => (Complex.I * (z.im : ℂ)) ^ j / (j.factorial : ℂ) * c)
    (compare j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))

#print axioms realSourcePath_fderiv_eq_of_identifying_jets
#print axioms branchRealJets_eq_of_identifying_jets
#print axioms branchTaylor_eq_of_identifying_jets

end Hilbert16.CleanRoom
