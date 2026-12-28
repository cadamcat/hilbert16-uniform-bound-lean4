import Mathlib.Analysis.Calculus.FDeriv.Mul
import Hilbert16.TerminalModels.AnalyticInverse
import Hilbert16.TerminalModels.StateCoordinateLinear
/-! # Analytic state-coordinate inverses retaining every ordinary argument -/

noncomputable section

namespace Hilbert16.TerminalModels

open Filter
open scoped Topology

universe u

variable {𝕜 : Type u} [RCLike 𝕜] {n : ℕ}

def replaceState (j : Fin n) (f : (Fin n → 𝕜) → 𝕜) (x : Fin n → 𝕜) : Fin n → 𝕜 :=
  Function.update x j (f x)

theorem replaceState_decomposition (j : Fin n) (f : (Fin n → 𝕜) → 𝕜) (x : Fin n → 𝕜) :
    replaceState j f x = zeroStateLinear j x + f x • Pi.single j 1 := by
  classical
  ext i
  by_cases hi : i = j
  · subst i; simp [replaceState, zeroState]
  · simp [replaceState, zeroState, hi]

theorem analyticAt_replaceState (j : Fin n) (f : (Fin n → 𝕜) → 𝕜)
    (c : Fin n → 𝕜) (hf : AnalyticAt 𝕜 f c) : AnalyticAt 𝕜 (replaceState j f) c := by
  have heq : replaceState j f = fun x => zeroStateLinear j x + f x • Pi.single j 1 :=
    funext (replaceState_decomposition j f)
  rw [heq]
  exact (zeroStateLinear j).analyticAt c |>.add (hf.smul analyticAt_const)

theorem fderiv_replaceState (j : Fin n) (f : (Fin n → 𝕜) → 𝕜)
    (c : Fin n → 𝕜) (hf : DifferentiableAt 𝕜 f c) :
    fderiv 𝕜 (replaceState j f) c = stateCoordinateLinear j (fderiv 𝕜 f c) := by
  have heq : replaceState j f = fun x => zeroStateLinear j x + f x • Pi.single j 1 :=
    funext (replaceState_decomposition j f)
  rw [heq]
  have hd : HasFDerivAt
      (fun x : Fin n → 𝕜 => zeroStateLinear j x + f x • Pi.single j 1)
      (zeroStateLinear j + (fderiv 𝕜 f c).smulRight (Pi.single j 1)) c :=
    (zeroStateLinear (𝕜 := 𝕜) j).hasFDerivAt.add
      (hf.hasFDerivAt.smul_const (Pi.single j 1 : Fin n → 𝕜))
  rw [hd.fderiv]
  classical
  ext x i
  by_cases hi : i = j
  · subst i; simp [stateCoordinateLinear, zeroState]
  · simp [stateCoordinateLinear, zeroState, hi]

/-- A nonzero actual state derivative gives a joint analytic inverse for
replacing that state. Both inverse identities and exact preservation of all
other arguments hold on open neighborhoods.
Source: 10-terminal.tex:199–218. -/
theorem analytic_state_coordinate_inverse (f : (Fin n → 𝕜) → 𝕜)
    (j : Fin n) (c : Fin n → 𝕜) (hf : AnalyticAt 𝕜 f c)
    (hstate : fderiv 𝕜 f c (Pi.single j 1) ≠ 0) :
    ∃ G : (Fin n → 𝕜) → (Fin n → 𝕜),
      AnalyticAt 𝕜 G (replaceState j f c) ∧ G (replaceState j f c) = c ∧
      (∀ᶠ x in 𝓝 c, G (replaceState j f x) = x) ∧
      (∀ᶠ y in 𝓝 (replaceState j f c),
        replaceState j f (G y) = y ∧ ∀ i, i ≠ j → G y i = y i) := by
  let i := stateCoordinateEquiv j (fderiv 𝕜 f c) hstate
  have hd : fderiv 𝕜 (replaceState j f) c = i.toContinuousLinearMap := by
    rw [fderiv_replaceState j f c hf.differentiableAt]
    rfl
  obtain ⟨G, hG, hGc, hleft, hright⟩ :=
    analytic_inverse_at (replaceState j f) c (analyticAt_replaceState j f c hf) i hd
  refine ⟨G, hG, hGc, hleft, ?_⟩
  filter_upwards [hright] with y hy
  refine ⟨hy, ?_⟩
  intro k hk
  have hcoord := congrFun hy k
  simpa [replaceState, Function.update_of_ne hk] using hcoord

#print axioms analytic_state_coordinate_inverse

end Hilbert16.TerminalModels
