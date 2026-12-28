import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Tactic.FieldSimp
import Hilbert16.TerminalModels.StateEuler
/-! # The derivative equivalence of a single state-coordinate replacement -/

noncomputable section

namespace Hilbert16.TerminalModels

universe u

variable {𝕜 : Type u} [RCLike 𝕜] {n : ℕ}

def stateCoordinateLinear (j : Fin n) (L : (Fin n → 𝕜) →L[𝕜] 𝕜) :
    (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜) :=
  ContinuousLinearMap.pi fun i => if i = j then L else ContinuousLinearMap.proj i

@[simp] theorem stateCoordinateLinear_apply (j : Fin n)
    (L : (Fin n → 𝕜) →L[𝕜] 𝕜) (x : Fin n → 𝕜) :
    stateCoordinateLinear j L x = Function.update x j (L x) := by
  classical
  ext i
  by_cases hi : i = j
  · subst i; simp [stateCoordinateLinear]
  · simp [stateCoordinateLinear, hi]

def zeroStateLinear (j : Fin n) : (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜) :=
  stateCoordinateLinear j 0

@[simp] theorem zeroStateLinear_apply (j : Fin n) (x : Fin n → 𝕜) :
    zeroStateLinear j x = zeroState j x := by
  simp [zeroStateLinear, zeroState]

theorem state_decomposition (j : Fin n) (x : Fin n → 𝕜) :
    x = zeroState j x + x j • Pi.single j 1 := by
  classical
  ext i
  by_cases hi : i = j
  · subst i; simp [zeroState]
  · simp [zeroState, hi]

def stateCoordinateInverseForm (j : Fin n) (L : (Fin n → 𝕜) →L[𝕜] 𝕜) :
    (Fin n → 𝕜) →L[𝕜] 𝕜 :=
  (L (Pi.single j 1))⁻¹ • (ContinuousLinearMap.proj j - L.comp (zeroStateLinear j))

theorem stateCoordinate_inverse_left (j : Fin n) (L : (Fin n → 𝕜) →L[𝕜] 𝕜)
    (hL : L (Pi.single j 1) ≠ 0) :
    Function.LeftInverse (stateCoordinateLinear j (stateCoordinateInverseForm j L))
      (stateCoordinateLinear j L) := by
  classical
  intro x
  have hzero : zeroState j (Function.update x j (L x)) = zeroState j x := by
    ext i
    by_cases hi : i = j
    · subst i; simp [zeroState]
    · simp [zeroState, hi]
  have hdecomp : L x = L (zeroState j x) + x j * L (Pi.single j 1) := by
    conv_lhs => rw [state_decomposition j x]
    simp [map_add, map_smul, smul_eq_mul]
  simp only [stateCoordinateLinear_apply]
  have hstate : stateCoordinateInverseForm j L (Function.update x j (L x)) = x j := by
    simp only [stateCoordinateInverseForm, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.comp_apply, zeroStateLinear_apply, hzero,
      Function.update_self, smul_eq_mul]
    rw [hdecomp]
    field_simp [hL]
    ring
  rw [hstate]
  simp

theorem stateCoordinate_inverse_right (j : Fin n) (L : (Fin n → 𝕜) →L[𝕜] 𝕜)
    (hL : L (Pi.single j 1) ≠ 0) :
    Function.RightInverse (stateCoordinateLinear j (stateCoordinateInverseForm j L))
      (stateCoordinateLinear j L) := by
  classical
  intro y
  have hupdate : Function.update y j (stateCoordinateInverseForm j L y) =
      zeroState j y + stateCoordinateInverseForm j L y • Pi.single j 1 := by
    ext i
    by_cases hi : i = j
    · subst i; simp [zeroState]
    · simp [zeroState, hi]
  simp only [stateCoordinateLinear_apply]
  have hstate : L (Function.update y j (stateCoordinateInverseForm j L y)) = y j := by
    rw [hupdate, map_add, map_smul]
    simp only [stateCoordinateInverseForm, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.comp_apply, zeroStateLinear_apply, smul_eq_mul]
    field_simp [hL]
    ring
  rw [hstate]
  simp

/-- Replacing the state derivative by a scalar form with nonzero state
coefficient is a continuous linear equivalence; all other arguments are
preserved exactly. -/
def stateCoordinateEquiv (j : Fin n) (L : (Fin n → 𝕜) →L[𝕜] 𝕜)
    (hL : L (Pi.single j 1) ≠ 0) : (Fin n → 𝕜) ≃L[𝕜] (Fin n → 𝕜) :=
  ContinuousLinearEquiv.equivOfInverse (stateCoordinateLinear j L)
    (stateCoordinateLinear j (stateCoordinateInverseForm j L))
    (stateCoordinate_inverse_left j L hL) (stateCoordinate_inverse_right j L hL)

#print axioms stateCoordinateEquiv

end Hilbert16.TerminalModels
