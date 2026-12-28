import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Transport
import Hilbert16.Preparation.Isolation
import Hilbert16.Preparation.LocalFiniteness
import Hilbert16.Preparation.Statements
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
import Hilbert16.SetCells.Packages
/-!
# Local finiteness of isolated analytic zeros

Near a point of analyticity, an affine rescaling places a closed cube inside
the domain of convergence. Compatible analytic cell refinement of the zero set
on that cube shows that only finitely many zeros are isolated there, so
isolated zeros of a finite real-analytic system are locally finite.
-/

namespace Hilbert16.Blueprint.Packages

/-- Local finiteness for isolated zeros of an arbitrary finite real-analytic
system, without a uniform analytic-family bound.
Source: 05-elimination.tex:1086–1094; 11-counting.tex:830–836. -/
theorem local_analytic_finiteness_proof : Preparation.LocalIsolatedZeroFiniteness :=
  analytic_cell_refinement_proof.localIsolatedZeroFiniteness

end Hilbert16.Blueprint.Packages
