import Hilbert16.TerminalAnnuli.L3FactorDef
import Hilbert16.TerminalAnnuli.L3LayerRoom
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

end L3Setup

end Hilbert16.TerminalAnnuli
