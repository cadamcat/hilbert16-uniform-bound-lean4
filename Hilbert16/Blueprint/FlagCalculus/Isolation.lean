import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part2
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.Assembly
noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

namespace Packages

/-- Pass the finite earlier children, choose a common smaller positive collar
parameter, absorb all later terms and the deeper tail, and couple to the
chosen child. All previously selected inner joins (their parameters and good
contours) remain fixed; their new normalization is a strictly later multiplier.
Source: 03-separation.tex:146–147,199–205,1065–1116. -/
theorem separation_finite_child_isolation {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (a : ℝ)
    (earlier : EarlierChildrenUpgraded G a) (hp : p.val + 1 < m) :
    Nonempty (ChildIsolation G a earlier hp) := by
  exact Hilbert16.PackageProofs.FiniteChildIsolation.separation_finite_child_isolation_proof
    G a earlier hp

end Packages

/-- The new coupling is immediately an input of the existing source, proxy,
growth and source-ratio chain, with no added estimate hypothesis. -/
theorem isolated_child_analytic_estimates {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (a : ℝ)
    (earlier : EarlierChildrenUpgraded G a) (hp : p.val + 1 < m) :
    ∃ I : ChildIsolation G a earlier hp,
      ∃ S : CoupledSourceEnvelope I.next.coupled,
        ∃ B : CoupledProxyFamily I.next.coupled,
          Nonempty (CoupledGrowth I.next.coupled) ∧
            ∃ growth : CoupledProxyGrowth I.next.coupled B,
              Nonempty (CoupledSourceRatios I.next.coupled B) := by
  let I := (Packages.separation_finite_child_isolation G a earlier hp).some
  obtain ⟨S, B, raw, growth, ratios⟩ := coupled_analytic_estimates I.next.coupled I.next.control
  exact ⟨I, S, B, raw, growth, ratios⟩

#print axioms earlierChildSet_finite
#print axioms Packages.separation_finite_child_isolation
#print axioms isolated_child_analytic_estimates

end Hilbert16.Blueprint
