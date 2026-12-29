import Hilbert16.BoxKernels.ParameterPassage
/-!
# Scale-free ordinary passage of bounded logarithmic length

A zero-power nozero passage has normalized equation `Z' = b f(X(s), Z)`.
The pure-time profile along the affine logarithmic clock is
`X_j(s) = C_j exp(r_j s L)`, where `C` is the profile at the initial clock
and `L` is the logarithmic length. The absolute clock is not a kernel
argument. Analytic dependence along the actual subarc supplies an ordinary
kernel whose transfer at the packed argument is the final chart state.
Source: 10-terminal.tex:160–173,190–195.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.ScalarSubdivision
open Set Metric Filter
open scoped Topology

variable {n r : ℕ}

/-- Ordinary factor arguments occupy the first block of a scale-free passage. -/
def scaledOrdinary (x : Space (n + (r + 2))) : Space n :=
  fun j => x (Fin.castAdd (r + 2) j)

/-- Start profile, log-length, and slope occupy the tail. -/
def scaledTail (x : Space (n + (r + 2))) : Space (r + 2) :=
  fun j => x (Fin.natAdd n j)

@[simp] theorem scaledOrdinary_append (o : Space n) (p : Space (r + 2)) :
    scaledOrdinary (Fin.append o p) = o := by
  funext j
  simp [scaledOrdinary, Fin.append_left]

@[simp] theorem scaledTail_append (o : Space n) (p : Space (r + 2)) :
    scaledTail (Fin.append o p) = p := by
  funext j
  simp [scaledTail, Fin.append_right]

/-- The profile at the initial clock. -/
def scaledStartProfile (p : Space (r + 2)) : Space r :=
  fun j => p j.castSucc.castSucc

/-- Logarithmic length of the proposed passage. -/
def scaledLogLength (p : Space (r + 2)) : ℝ :=
  p (Fin.last r).castSucc

/-- Normalized slope `b = amplitude * L`. -/
def scaledSlope (p : Space (r + 2)) : ℝ :=
  p (Fin.last (r + 1))

@[simp] theorem scaledStartProfile_snoc (C : Space r) (L b : ℝ) (j : Fin r) :
    scaledStartProfile (Fin.snoc (Fin.snoc C L) b) j = C j := by
  simp [scaledStartProfile, Fin.snoc_castSucc]

@[simp] theorem scaledLogLength_snoc (C : Space r) (L b : ℝ) :
    scaledLogLength (Fin.snoc (Fin.snoc C L) b) = L := by
  simp [scaledLogLength, Fin.snoc_castSucc, Fin.snoc_last]

@[simp] theorem scaledSlope_snoc (C : Space r) (L b : ℝ) :
    scaledSlope (Fin.snoc (Fin.snoc C L) b) = b := by
  simp [scaledSlope, Fin.snoc_last]

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

end Hilbert16.BoxKernels
