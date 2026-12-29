import Hilbert16.IsolatedZeros.Packages

/-!
# `local_analytic_finiteness`

One declaration of `Hilbert16.Blueprint.Interfaces`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Packages

/-- Local finiteness for isolated zeros of an arbitrary finite real-analytic
system, without a uniform analytic-family bound.
Source: 05-elimination.tex:1086–1094; 11-counting.tex:830–836. -/
theorem local_analytic_finiteness : Preparation.LocalIsolatedZeroFiniteness := @_root_.Hilbert16.Blueprint.Packages.local_analytic_finiteness_proof
