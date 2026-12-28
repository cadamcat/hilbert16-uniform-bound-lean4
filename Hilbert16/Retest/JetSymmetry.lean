import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.FiniteJet
import Hilbert16.Retest.JetProduct
import Hilbert16.Retest.OrdinaryGerm
/-!
# Symmetry of ambient analytic jets

Fixed directional derivatives of analytic germs commute. Consequently,
permuting a finite word of independent coordinate slots does not change
its ambient jet. Every derivative and every intermediate germ retains
the same ambient chart.
-/

noncomputable section

open Filter
open scoped Topology

namespace Hilbert16.Retest

universe u v

namespace OrdinaryGerm

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

/-- Analytic ordinary germs have commuting fixed ambient derivatives. -/
theorem directionalDerivative_comm (v w : E) (f : OrdinaryGerm x) :
    directionalDerivative v (directionalDerivative w f) =
      directionalDerivative w (directionalDerivative v f) := by
  rcases f.property with ⟨g, hg, hga⟩
  have hf : f = ofFun g hga := Subtype.ext hg.symm
  rw [hf]
  apply Subtype.ext
  change ((fun z => fderiv ℝ (fun y => fderiv ℝ g y w) z v) : Germ (𝓝 x) ℝ) =
    ((fun z => fderiv ℝ (fun y => fderiv ℝ g y v) z w) : Germ (𝓝 x) ℝ)
  apply Germ.coe_eq.mpr
  filter_upwards [hga.eventually_analyticAt] with z hz
  have heval (a b : E) :
      fderiv ℝ (fun y => fderiv ℝ g y b) z a = fderiv ℝ (fderiv ℝ g) z a b := by
    rw [fderiv_clm_apply hz.fderiv.differentiableAt (differentiableAt_const b)]
    simp
  rw [heval v w, heval w v]
  exact hz.contDiffAt.isSymmSndFDerivAt_of_omega v w

end OrdinaryGerm

namespace ChartGerm

variable {Context : Type v} {c : OrdinaryChart Context}

/-- Independent coordinate derivatives commute in their common ambient chart. -/
theorem coordinateDerivative_comm (i j : Fin c.dimension) (f : ChartGerm c) :
    coordinateDerivative i (coordinateDerivative j f) =
      coordinateDerivative j (coordinateDerivative i f) := by
  apply ext
  exact OrdinaryGerm.directionalDerivative_comm _ _ f.germ

/-- Reordering the coordinate word preserves the actual ambient jet map. -/
theorem iteratedJet_perm {word tail : List (Fin c.dimension)} (h : word.Perm tail) :
    iteratedJet word = iteratedJet tail := by
  induction h with
  | nil => rfl
  | @cons i word tail h ih =>
      change (coordinateDerivativeHom i).comp (iteratedJet word) =
        (coordinateDerivativeHom i).comp (iteratedJet tail)
      rw [ih]
  | swap i j word =>
      apply AddMonoidHom.ext
      intro f
      exact coordinateDerivative_comm _ _ (iteratedJet word f)
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

end ChartGerm

#print axioms OrdinaryGerm.directionalDerivative_comm
#print axioms ChartGerm.coordinateDerivative_comm
#print axioms ChartGerm.iteratedJet_perm

end Hilbert16.Retest
