import Hilbert16.Blueprint.FlagCalculus.Isolation
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.ZeroTargets.FiniteFold
/-
Zero subtrees: assembling all earlier upgrades from the single-child step.

Mathematical names only. The finite earlier-child set is passed in
increasing order by the order-theoretic fold: each child upgrade follows
from strictly earlier ones. This fixes the exact per-child step signature
the analytic work must supply; the isolation, deeper-preliminary and
transport inputs for one child remain the explicit step premise.
The fold is over propositions with data extracted by choice, since the
upgrade records themselves are data. Source: 03-separation.tex:1236–1264.
-/
namespace Hilbert16.ZeroTargets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- All earlier children are upgraded once each child follows from earlier ones. -/
noncomputable def earlierUpgrades_of_step {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {D : PacketData C}
    {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    {G : SelectedCoupledPrefix V p ell} {a : ℝ}
    (step : ∀ c ∈ earlierChildSet C p ell a,
      (∀ c' ∈ earlierChildSet C p ell a, c' < c → EarlierChildUpgrade G c') →
      EarlierChildUpgrade G c) :
    EarlierChildrenUpgraded G a := by
  classical
  have hfin := earlierChildSet_finite C p ell a
  have hfold := finset_strong_induction (S := hfin.toFinset)
    (P := fun c => Nonempty (EarlierChildUpgrade G c)) (by
      intro c hc below
      have hcS : c ∈ earlierChildSet C p ell a := hfin.mem_toFinset.mp hc
      refine ⟨step c hcS (fun c' hc'S hlt => ?_)⟩
      exact Classical.choice (below c' (hfin.mem_toFinset.mpr hc'S) hlt))
  intro c hc
  exact Classical.choice (hfold c (hfin.mem_toFinset.mpr hc))

#print axioms earlierUpgrades_of_step

end Hilbert16.ZeroTargets
