import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.BoxKernels.LogPassage
import Hilbert16.ScalarSubdivision.AnalyticFieldProfiles
/-!
# Ordinary passage with field parameters as arguments

A zero-power nozero passage has normalized equation `Z' = b f(X(s), Z)`.
The factor's ordinary arguments are coordinates of that equation, read from
the kernel argument rather than frozen at one polynomial field. Analytic
dependence along the actual subarc supplies an ordinary kernel whose transfer
at the packed argument is the final chart state.
Source: 10-terminal.tex:146–173,764–844.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.ScalarSubdivision
open Set Metric Filter
open scoped Topology

variable {n r : ℕ}

/-- Ordinary factor arguments occupy the first block of a passage parameter. -/
def ordinaryBlock (x : Space (n + (r + 3))) : Space n :=
  fun j => x (Fin.castAdd (r + 3) j)

/-- Profile coefficients, slope, and endpoint logarithms occupy the tail. -/
def passageBlock (x : Space (n + (r + 3))) : Space (r + 3) :=
  fun j => x (Fin.natAdd n j)

@[simp] theorem ordinaryBlock_append (o : Space n) (p : Space (r + 3)) :
    ordinaryBlock (Fin.append o p) = o := by
  funext j
  simp [ordinaryBlock, Fin.append_left]

@[simp] theorem passageBlock_append (o : Space n) (p : Space (r + 3)) :
    passageBlock (Fin.append o p) = p := by
  funext j
  simp [passageBlock, Fin.append_right]

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

end Hilbert16.BoxKernels
