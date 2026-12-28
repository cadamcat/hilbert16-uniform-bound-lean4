import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems

/-!
# `realVectorIndependentJet`

One declaration of `Hilbert16.Blueprint.FlagCalculus.RealImplicitJets`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {p q : ℕ}

/-- Vector-valued independent coordinate derivatives, taken before imposing
the root graph. Source: 04-calculus.tex:943–967. -/
def realVectorIndependentJet {a : ℕ} (word : List (Fin a))
    (f : Space a → Space q) : Space a → Space q :=
  match word with
  | [] => f
  | j :: rest => fun x => fderiv ℝ (realVectorIndependentJet rest f) x (Pi.single j 1)
