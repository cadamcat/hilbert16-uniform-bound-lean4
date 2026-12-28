import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3FactorDef
import Hilbert16.TerminalAnnuli.L3FactorField
import Hilbert16.TerminalAnnuli.L3LayerRoom
import Hilbert16.TerminalAnnuli.L3SpecData
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.MixedField
/-!
# The straightened factor at profiles without fast layers

When the slow layers of a one-rate index sit at the slow set of the cell,
the reassembled real profiles without fast layers vanish off the slow set,
so the straightened factor there is one as long as the arguments lie in its
domain.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.AdditivePrimitives

namespace L3Setup

variable {nL nR k r : ℕ} {S0 : Finset (Fin r)} (T : L3Setup k r S0)

theorem llProfilesR0_fast_zero (I : LogLayerIdx nL nR S0.card r)
    (hτs : ∀ s, I.τ (.inr (.inr s)) = (S0.orderIsoOfFin rfl s).1)
    (t z W : ℝ) (es : Space S0.card) (j : Fin r) (hj : j ∉ S0) :
    llProfilesR0 I t z W es j = 0 := by
  rcases hτ : I.τ.symm j with i | i | s
  · simp only [llProfilesR0, hτ]
  · simp only [llProfilesR0, hτ]
  · exfalso
    apply hj
    have h : I.τ (.inr (.inr s)) = j := by rw [← hτ]; simp
    rw [hτs] at h
    rw [← h]
    exact (S0.orderIsoOfFin rfl s).2

/-- The straightened factor is one at real profiles without fast layers. -/
theorem phi0_one (I : LogLayerIdx nL nR S0.card r)
    (hτs : ∀ s, I.τ (.inr (.inr s)) = (S0.orderIsoOfFin rfl s).1)
    (ord : Space k) (hord : ‖complexify ord - T.o0‖ < T.δ / 2)
    (t z W : ℝ) (es : Space S0.card)
    (hsmall : ∀ j, |llProfilesR0 I t z W es j| < min T.r0 T.rF) :
    T.field.realValue (Fin.append (Fin.append ord (llProfilesR0 I t z W es))
      (fun _ : Fin 1 => (0 : ℝ))) = 1 := by
  have he : complexify (Fin.append (Fin.append ord (llProfilesR0 I t z W es))
      (fun _ : Fin 1 => (0 : ℝ))) =
      Fin.append (Fin.append (complexify ord) (complexify (llProfilesR0 I t z W es)))
        (fun _ : Fin 1 => (0 : ℂ)) := by
    rw [complexify_append, complexify_append]
    congr 1
  have hmem := l3_args_mem T (complexify ord) hord (complexify (llProfilesR0 I t z W es))
    (fun j => by
      simp only [complexify, Complex.norm_real, Real.norm_eq_abs]
      exact hsmall j)
  have h1 := l3_value_one T _ hmem (fun j hj => by
    rw [wy_append]
    simp [complexify, llProfilesR0_fast_zero I hτs t z W es j hj])
  unfold BoundedAnalyticField.realValue
  have e2 : (fun j => ((Fin.append (Fin.append ord (llProfilesR0 I t z W es))
      (fun _ : Fin 1 => (0 : ℝ)) j : ℝ) : ℂ)) =
      complexify (Fin.append (Fin.append ord (llProfilesR0 I t z W es))
        (fun _ : Fin 1 => (0 : ℝ))) := rfl
  rw [e2, he, h1]
  simp

#print axioms llProfilesR0_fast_zero
#print axioms phi0_one

end L3Setup

end Hilbert16.TerminalAnnuli
