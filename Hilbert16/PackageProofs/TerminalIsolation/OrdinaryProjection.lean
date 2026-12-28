import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Root
/-!
# The ordinary projection before path substitution

Source: 03-separation.tex:1065–1116,1226–1238; 04-calculus.tex:101–109.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

def terminalOrdinaryProjectionCLM (n k : ℕ) :
    ComplexSpace (n + k) →L[ℂ] ComplexSpace n :=
  ContinuousLinearMap.pi fun j =>
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
      (Fin.castAdd k j)

def terminalOrdinaryProjectionRCLM (n k : ℕ) :
    ComplexSpace (n + k) →L[ℝ] ComplexSpace n :=
  (terminalOrdinaryProjectionCLM n k).restrictScalars ℝ

def terminalOrdinaryProjection {n k : ℕ}
    (x : ComplexSpace (n + k)) : ComplexSpace n :=
  terminalOrdinaryProjectionCLM n k x

theorem terminalOrdinaryProjectionRCLM_apply {n k : ℕ}
    (x : ComplexSpace (n + k)) :
    terminalOrdinaryProjectionRCLM n k x = terminalOrdinaryProjection x := by
  ext j
  simp only [terminalOrdinaryProjectionRCLM, terminalOrdinaryProjection,
    ContinuousLinearMap.coe_restrictScalars', terminalOrdinaryProjectionCLM,
    ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]

theorem terminalOrdinaryProjectionRCLM_pi_single_castAdd {n k : ℕ}
    (i : Fin n) (c : ℂ) :
    terminalOrdinaryProjectionRCLM n k
        (Pi.single (Fin.castAdd k i) c : ComplexSpace (n + k)) =
      (Pi.single i c : ComplexSpace n) := by
  ext j
  simp only [terminalOrdinaryProjectionRCLM, terminalOrdinaryProjectionCLM,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.proj_apply]
  by_cases hj : j = i
  · subst hj
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · have hne : Fin.castAdd k j ≠ Fin.castAdd k i := by
      intro h
      exact hj (Fin.castAdd_inj.mp h)
    rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hj]

theorem terminalOrdinaryProjectionRCLM_pi_single_natAdd {n k : ℕ}
    (i : Fin k) (c : ℂ) :
    terminalOrdinaryProjectionRCLM n k
        (Pi.single (Fin.natAdd n i) c : ComplexSpace (n + k)) = 0 := by
  funext j
  simp only [terminalOrdinaryProjectionRCLM, terminalOrdinaryProjectionCLM,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.proj_apply, Pi.zero_apply]
  have hne : Fin.castAdd k j ≠ Fin.natAdd n i := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  rw [Pi.single_eq_of_ne hne]

theorem terminalOrdinaryProjection_coordinates {n k : ℕ}
    (x : ComplexSpace (n + k)) :
    terminalOrdinaryProjection x = fun j => x (Fin.castAdd k j) := by
  ext j
  simp only [terminalOrdinaryProjection, terminalOrdinaryProjectionCLM,
    ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]

end Hilbert16.PackageProofs.TerminalIsolation
