import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.Pending.UniformChildUpgrade
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
import Hilbert16.ZeroTargets.FiniteFold
/-!
# All earlier zero children, uniformly

The finitely many earlier children are passed in increasing order, each with the uniform upgrades
of the children below it.
Source: 03-separation.tex:1080–1092,1240–1256,1336–1427.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Every earlier zero child of `a` is upgraded along the family with common constants, once the
family's room fits the child requests at them.
Source: 03-separation.tex:1080–1092,1146–1162,1240–1256,1336–1427. -/
theorem exists_uniform_earlier_upgrades (D : PacketData C)
    (successors : PacketSuccessorFamilies D) {p : Fin m} {ell : Space m}
    (P : UniformPrefixFamily D p ell) (a : ℝ) (hp : p.val + 1 < m)
    (zero : ∀ c ∈ earlierChildSet C p ell a,
      ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c))
    (hfits : ∀ c ∈ earlierChildSet C p ell a, ∀ ε (hε : 0 < ε),
      OrdinaryRoomFits C P.request (childRequestAt C P.request p ell c ε hε) ∧
      BackgroundRoomFits C P.request (childRequestAt C P.request p ell c ε hε)) :
    Nonempty (UniformEarlierUpgrades P a) := by
  classical
  have hfin := earlierChildSet_finite C p ell a
  have hfold := Hilbert16.ZeroTargets.finset_strong_induction (S := hfin.toFinset)
    (P := fun c => Nonempty (UniformChildUpgrade P c)) (by
      intro c hc below
      have hcS : c ∈ earlierChildSet C p ell a := hfin.mem_toFinset.mp hc
      have hlt : c < a := Set.mem_Iio.mp hcS.2
      have belowU : UniformEarlierUpgrades P c := by
        intro c' hc'
        have hlt' : c' < c := Set.mem_Iio.mp hc'.2
        have hc'S : c' ∈ earlierChildSet C p ell a :=
          ⟨hc'.1, Set.mem_Iio.mpr (lt_trans hlt' hlt)⟩
        exact Classical.choice (below c' (hfin.mem_toFinset.mpr hc'S) hlt')
      exact exists_uniform_child_upgrade D successors P c hp belowU (zero c hcS) (hfits c hcS))
  exact ⟨fun c hc => Classical.choice (hfold c (hfin.mem_toFinset.mpr hc))⟩

end Hilbert16.Separation
