import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.ArgsFrom
import Hilbert16.TerminalAnnuli.LogRecovery
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MixedTransfer
/-!
# Bounded forward and backward logarithmic passages

A forward passage over a fixed clock length `Δ` uses the undamped mixed kernel
of a room of the logarithmic spec; a backward passage uses a room of the
spec in the reversed clock. Along logarithmic trajectories with admitted
arguments both are exact, and the forward passage inverts the backward one.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

variable {nL nR r k : ℕ}

/-- The forward passage over clock length `Δ`. -/
def fwdPass (D : LogSpecData nL nR r k) (M : MixedRoom D.spec) (Δ : ℝ) (ord : Space k)
    (A₀ : ℝ) (χ : Space r) (θ v : ℝ) : ℝ :=
  v + A₀ * Δ + M.kernel.transfer (argsFrom D ord A₀ χ θ v (θ + Δ))

/-- The backward passage over clock length `Δ`, in the reversed clock. -/
def bwdPass (D : LogSpecData nL nR r k) (M : MixedRoom D.reverse.spec) (Δ : ℝ) (ord : Space k)
    (A₀ : ℝ) (χ : Space r) (θ v : ℝ) : ℝ :=
  v + (-A₀) * Δ + M.kernel.transfer (argsFrom D.reverse ord (-A₀) χ (-θ) v (-θ + Δ))

theorem reverse_kappa {D : LogSpecData nL nR r k} {A₀ : ℝ}
    (hκ : (D.κ : ℝ) * |A₀| = A₀) : (D.reverse.κ : ℝ) * |-A₀| = -A₀ := by
  simp only [LogSpecData.reverse, Rat.cast_neg, abs_neg, neg_mul, hκ]

theorem reverse_kappa' {D : LogSpecData nL nR r k} {A₀ : ℝ}
    (hκ' : (D.κ : ℝ) * A₀ = |A₀|) : (D.reverse.κ : ℝ) * (-A₀) = |-A₀| := by
  simp only [LogSpecData.reverse, Rat.cast_neg, abs_neg, neg_mul_neg, hκ']

/-- The forward passage is exact along trajectories. -/
theorem fwdPass_exact (D : LogSpecData nL nR r k) (M : MixedRoom D.spec) (Δ : ℝ) (hΔ : 0 < Δ)
    (ord : Space k) (A₀ : ℝ) (hκ : (D.κ : ℝ) * |A₀| = A₀) (hκ' : (D.κ : ℝ) * A₀ = |A₀|)
    (χ : Space r)
    (hnorm : D.factor.realValue (Fin.append (Fin.append ord (0 : Space r))
      (fun _ : Fin 1 => (0 : ℝ))) = 1)
    (W : ℝ → ℝ) (θ : ℝ)
    (hv : ∀ ϑ ∈ Icc θ (θ + Δ), HasDerivAt W
      (A₀ * D.factor.realValue (Fin.append (Fin.append ord
        (logTrajProfiles D.a D.β χ ϑ (W ϑ))) (fun _ : Fin 1 => (0 : ℝ)))) ϑ)
    (hx : argsFrom D ord A₀ χ θ (W θ) (θ + Δ) ∈ M.domain) :
    fwdPass D M Δ ord A₀ χ θ (W θ) = W (θ + Δ) := by
  have h := argsFrom_transfer D M ord A₀ hκ hκ' χ W θ (θ + Δ) (by linarith) hv hnorm hx
  show W θ + A₀ * Δ + M.solution _ 1 = _
  rw [h]; ring

/-- The backward passage is exact along trajectories. -/
theorem bwdPass_exact (D : LogSpecData nL nR r k) (M : MixedRoom D.reverse.spec) (Δ : ℝ)
    (hΔ : 0 < Δ) (ord : Space k) (A₀ : ℝ) (hκ : (D.κ : ℝ) * |A₀| = A₀)
    (hκ' : (D.κ : ℝ) * A₀ = |A₀|) (χ : Space r)
    (hnorm : D.factor.realValue (Fin.append (Fin.append ord (0 : Space r))
      (fun _ : Fin 1 => (0 : ℝ))) = 1)
    (W : ℝ → ℝ) (θ : ℝ)
    (hv : ∀ ϑ ∈ Icc (θ - Δ) θ, HasDerivAt W
      (A₀ * D.factor.realValue (Fin.append (Fin.append ord
        (logTrajProfiles D.a D.β χ ϑ (W ϑ))) (fun _ : Fin 1 => (0 : ℝ)))) ϑ)
    (hx : argsFrom D.reverse ord (-A₀) χ (-θ) (W θ) (-θ + Δ) ∈ M.domain) :
    bwdPass D M Δ ord A₀ χ θ (W θ) = W (θ - Δ) := by
  have hrev := log_trajectory_reverse D ord A₀ χ W (θ - Δ) θ hv
  have hv' : ∀ ϑ ∈ Icc (-θ) (-θ + Δ), HasDerivAt (fun ϑ => W (-ϑ))
      ((-A₀) * D.reverse.factor.realValue (Fin.append (Fin.append ord
        (logTrajProfiles D.reverse.a D.reverse.β χ ϑ (W (-ϑ))))
        (fun _ : Fin 1 => (0 : ℝ)))) ϑ := by
    intro ϑ hϑ
    exact hrev ϑ ⟨hϑ.1, by linarith [hϑ.2]⟩
  have hx' : argsFrom D.reverse ord (-A₀) χ (-θ) ((fun ϑ => W (-ϑ)) (-θ)) (-θ + Δ) ∈ M.domain := by
    simpa using hx
  have h := argsFrom_transfer D.reverse M ord (-A₀) (reverse_kappa hκ) (reverse_kappa' hκ') χ
    (fun ϑ => W (-ϑ)) (-θ) (-θ + Δ) (by linarith) hv' hnorm hx'
  show W θ + (-A₀) * Δ + M.solution _ 1 = _
  simp only [neg_neg] at h
  rw [h, show -(-θ + Δ) = θ - Δ by ring]
  ring

/-- The forward passage inverts the backward passage. -/
theorem fwd_bwd (D : LogSpecData nL nR r k) (M1 : MixedRoom D.spec)
    (M2 : MixedRoom D.reverse.spec) (Δ : ℝ) (hΔ : 0 < Δ) (ord : Space k) (A₀ : ℝ)
    (hκ : (D.κ : ℝ) * |A₀| = A₀) (hκ' : (D.κ : ℝ) * A₀ = |A₀|) (χ : Space r)
    (hnorm : D.factor.realValue (Fin.append (Fin.append ord (0 : Space r))
      (fun _ : Fin 1 => (0 : ℝ))) = 1)
    (θ v : ℝ)
    (h2 : argsFrom D.reverse ord (-A₀) χ (-θ) v (-θ + Δ) ∈ M2.domain)
    (h1 : argsFrom D ord A₀ χ (θ - Δ) (bwdPass D M2 Δ ord A₀ χ θ v) θ ∈ M1.domain) :
    fwdPass D M1 Δ ord A₀ χ (θ - Δ) (bwdPass D M2 Δ ord A₀ χ θ v) = v := by
  set Wt := passageW D.reverse M2 ord (-A₀) χ (-θ) v (-θ + Δ) with hWt
  have hWt_d := argsFrom_inverse D.reverse M2 ord (-A₀) (reverse_kappa hκ) (reverse_kappa' hκ')
    χ (-θ) v (-θ + Δ) (by linarith) hnorm h2
  -- the reversed passage, read in the original clock
  set W : ℝ → ℝ := fun ϑ => Wt (-ϑ) with hW
  have hWd : ∀ ϑ ∈ Icc (θ - Δ) θ, HasDerivAt W
      (A₀ * D.factor.realValue (Fin.append (Fin.append ord
        (logTrajProfiles D.a D.β χ ϑ (W ϑ))) (fun _ : Fin 1 => (0 : ℝ)))) ϑ := by
    intro ϑ hϑ
    have h0 := (hWt_d (-ϑ) ⟨by linarith [hϑ.2], by linarith [hϑ.1]⟩).comp ϑ (hasDerivAt_neg ϑ)
    have h : HasDerivAt W _ ϑ := h0
    have hX : logTrajProfiles D.reverse.a D.reverse.β χ (-ϑ) (Wt (-ϑ)) =
        logTrajProfiles D.a D.β χ ϑ (W ϑ) := by
      funext j
      simp [logTrajProfiles, LogSpecData.reverse, hW]
    rw [hX] at h
    convert h using 1
    show A₀ * D.factor.realValue _ = -A₀ * D.factor.realValue _ * -1
    ring
  have hWl : W θ = v := by
    show Wt (-θ) = v
    rw [hWt]; exact passageW_left D.reverse M2 ord (-A₀) χ (-θ) v (-θ + Δ) h2
  have hWr : W (θ - Δ) = bwdPass D M2 Δ ord A₀ χ θ v := by
    show Wt (-(θ - Δ)) = _
    rw [show -(θ - Δ) = -θ + Δ by ring, hWt,
      passageW_right D.reverse M2 ord (-A₀) χ (-θ) v (-θ + Δ) (by linarith)]
    show v + -A₀ * (-θ + Δ - -θ) + _ = v + -A₀ * Δ + _
    congr 2
    ring
  have hv' : ∀ ϑ ∈ Icc (θ - Δ) (θ - Δ + Δ), HasDerivAt W
      (A₀ * D.factor.realValue (Fin.append (Fin.append ord
        (logTrajProfiles D.a D.β χ ϑ (W ϑ))) (fun _ : Fin 1 => (0 : ℝ)))) ϑ := by
    rw [show θ - Δ + Δ = θ by ring]; exact hWd
  have hx1 : argsFrom D ord A₀ χ (θ - Δ) (W (θ - Δ)) (θ - Δ + Δ) ∈ M1.domain := by
    rw [hWr, show θ - Δ + Δ = θ by ring]; exact h1
  have h := fwdPass_exact D M1 Δ hΔ ord A₀ hκ hκ' χ hnorm W (θ - Δ) hv' hx1
  rw [hWr, show θ - Δ + Δ = θ by ring, hWl] at h
  exact h

#print axioms fwdPass_exact
#print axioms bwdPass_exact
#print axioms fwd_bwd

end Hilbert16.TerminalAnnuli
