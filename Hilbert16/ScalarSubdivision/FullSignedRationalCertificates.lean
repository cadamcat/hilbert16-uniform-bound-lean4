import Hilbert16.ScalarSubdivision.ClockRationalBoxJets
import Hilbert16.ScalarSubdivision.FullMarginCriticalBranches
import Hilbert16.ScalarSubdivision.SignedNearRationalDisks
/-! # Retained rational disks on signed full critical children -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P Q : ScalarIdentityPiece A}
    {R : RationalScalarData P M q} {ρ : ℝ}

namespace RationalDiskData

theorem fullCriticalBranch_common_room (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (B : UniformBoxForm P) (hR : R.DefinableOn (scalarClockDomain P)) (k : ℕ)
    {θ : ℝ} (hθ : 0 < θ) (G : FiniteAnalyticGraphs (D.fullCriticalRootSet hN B k θ))
    (j : OpenGraphClockBand G) {v : Space (a + 1)}
    (hv : v ∈ (D.fullCriticalBranch hN B hR k hθ G j).center.base) :
    |(D.fullCriticalBranch hN B hR k hθ G j).center.center v| < min ρ B.radius := by
  rw [D.fullCriticalBranch_center] at hv ⊢
  have hmem : Fin.snoc v (G.function j.val v) ∈ D.fullCriticalRootSet hN B k θ :=
    (G.covers _ _).mpr ⟨j.val, hv, rfl⟩
  exact ((marginCriticalRootSet_mem_iff _ _ _ _ _ _ _ _ _).mp hmem).2.1

end RationalDiskData

end Hilbert16.ScalarSubdivision
