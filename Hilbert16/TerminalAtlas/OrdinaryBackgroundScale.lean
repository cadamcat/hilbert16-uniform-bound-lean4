import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
/-!
# Triangular real scales from ordinary backgrounds

The real logarithms use the existing finite triangular computation with
real background and free-logarithm inputs. Their exponentials are the
dependent scales; no choice of a packet atlas enters this computation.
Source: 02-flags.tex:25–49.
-/

noncomputable section

namespace Hilbert16.TerminalAtlas

open Hilbert16.Blueprint Hilbert16.OneRateLayers

/-- The triangular logarithm vector at real background and free inputs. -/
def realFlagLogVector {m k : ℕ} (F : FlagSignature m k)
    (background : Space m) (freeLog : Space k) : Space m :=
  fun i => (flagLogVector F (fun j => (background j : ℂ))
    (fun l => (freeLog l : ℂ)) i).re

/-- Positive scales with independent free coordinates. -/
def realFlagScales {m k : ℕ} (F : FlagSignature m k)
    (background : Space m) (free : Space k) : Space m :=
  fun i => Real.exp (realFlagLogVector F background (fun l => Real.log (free l)) i)

end Hilbert16.TerminalAtlas
