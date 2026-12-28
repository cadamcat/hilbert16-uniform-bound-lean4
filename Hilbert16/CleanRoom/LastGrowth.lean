import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CleanedTransitionIdentity
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.TerminalWeightedChildren
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.SideDemand
import Hilbert16.PacketCalculus.OutputEstimates
/-! # The finite jet envelope of a last-band transition -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations Set Metric

/-- All terminal children in a finite request use the same
ordinary box and threshold. No original child is tested beyond
its own actual domain.
Source: `04-calculus.tex:95–109,128–134,288–313,632–652`. -/
theorem last_growth {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (A : PacketTuple C s) (sign : Bool) (j : Fin m)
    (last : j.val + 1 = m) (children : Fin s → Finset ℝ) (r : ℕ) :
    ∃ radius : ℝ, 0 < radius ∧
      ∀ {R : PacketRequest m n k b} {ι : Type}
        (tests : ControlledPacketTests F b R ι)
        (E : ∀ i p, PacketEvaluation (A.core i) (tests.test p))
        (_bounds : ∀ i, DifferentiatedPacketBounds tests (E i)),
        jetWords (n + k) r ⊆ R.derivatives → ∀ η : ℝ, 0 < η →
        ∃ D : ℝ, 1 ≤ D ∧ ∃ H : RateThreshold m,
          (∀ e ∈ H.comparisons, ∃ t ∈ tests.threshold.comparisons, e.1 = t.1) ∧
          ∀ i p a, a ∈ children i → ∀ word : List (ComplexDerivativeSlot (n+k)),
            word.length ≤ r → ∀ z, z ∈ ((tests.test p).geometry.room sign j).fringe →
            z ∈ (E i p).domain sign (PacketLabel.child j 0 a) →
            (tests.test p).ordinary.value z ∈ closedBall (fun i => (b i : ℂ)) radius →
            H.Ready (tests.test p).path z.re →
            ‖weightedRawChildJet (E i p) sign j 0 a word z‖ ≤
              D * Real.exp (-(a-η) * (((tests.test p).geometry.determination sign j).scale j z).re) := by
  cases m with
  | zero => exact Fin.elim0 j
  | succ m =>
    have eq : j = Fin.last m := Fin.ext (Nat.succ.inj last)
    subst j
    obtain ⟨radius,pos,solve⟩ := exists_terminal_weighted_child_jet_bounds A sign 0 children r
    refine ⟨radius,pos,?_⟩
    intro R ι tests E bounds words η hη
    obtain ⟨D,hd,_,H,listed,est⟩ := solve tests E bounds words η hη
    exact ⟨D,hd,H,listed,fun i q a ha w hw z hz =>
      est i q a ha w hw z (BandRoom.fringe_subset_belowSide _ hz)⟩

#print axioms last_growth

end Hilbert16.CleanRoom.Calculation
