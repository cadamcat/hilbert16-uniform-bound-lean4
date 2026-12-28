import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ZeroTargets.ChildTransport
import Hilbert16.ZeroTargets.Pending.TransportFar
import Hilbert16.ZeroTargets.Pending.TransportRegion
import Hilbert16.ZeroTargets.SelectedTest
/-
Zero subtrees: the child-upgrade transport package.

Mathematical names only. The preceding-transition upgrade of an isolated
child lives on the child's own state of the same free path. Its collar is
the level-`p` good collar of the child's proxy narrowing: the earlier-child
upgrade takes the child's state and that narrowing itself as the selected collar, the child's raw
outer function restricted to its preceding fringe targets as the raw
function, and one far threshold of the parent coupling which places every
target beyond the child's anchor margin and makes the upgrade's threshold
ready. Join costs agree through the shared reference logarithms.
Source: 03-separation.tex:901–907,1045–1058,1065–1116,1243–1256.
-/
namespace Hilbert16.ZeroTargets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- The earlier-child upgrade on the child's own narrowed geometry, from a
far threshold of the parent coupling with the two readiness properties. -/
def childUpgrade_of_childNarrowing {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    {G : SelectedCoupledPrefix V p ell} {a : ℝ}
    {earlier : EarlierChildrenUpgraded G a} {hp : p.val + 1 < m}
    (I : ChildIsolation G a earlier hp)
    (B : CoupledProxyFamily I.next.coupled)
    (upgrade : PrecedingTransitionUpgrade I.next.coupled B)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) a))
    (far : CoupledFarThreshold G.coupled)
    (hstarts : ∀ u, G.test.path.start < u → far.threshold.Ready G.test.path u →
      ∀ sign j, ((B.narrowing ()).geometry.room sign j).start < u)
    (hready : ∀ u, (B.narrowing ()).geometry.commonStart < u →
      far.threshold.Ready G.test.path u →
        I.next.test.workingAnchor + upgrade.anchorMargin ≤ u ∧
          upgrade.far.threshold.Ready I.next.test.path u) :
    EarlierChildUpgrade G a where
  zero := zero
  contourHistory := I.next.history
  contour_path := I.same_path
  contour_order := I.next.control.taylor_order (Nat.succ_pos p.val)
  contourLevel := ⟨p.val + 1, hp⟩
  contour_level := Nat.le_succ p.val
  selected := B.narrowing ()
  domain := fun sign => {z ∈ precedingFringeTargets B () sign (Nat.succ_pos p.val) |
    I.next.test.InWindow I.next.coupled.bounds.threshold z.re}
  raw := fun sign =>
    { lift := ((I.next.evaluation ()).raw sign
        ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
          prefixCoefficients (Function.update ell p a) ⟨p.val + 1, hp⟩⟩).lift
      jet := ((I.next.evaluation ()).raw sign
        ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
          prefixCoefficients (Function.update ell p a) ⟨p.val + 1, hp⟩⟩).jet
      locally_represented := by
        intro z hz
        rw [child_label_next_prefix p ell a hp]
        have hdom : ∀ w, w ∈ {z ∈ precedingFringeTargets B () sign (Nat.succ_pos p.val) |
              I.next.test.InWindow I.next.coupled.bounds.threshold z.re} →
            w ∈ (I.next.evaluation ()).domain sign
              ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
                prefixCoefficients (Function.update ell p a) ⟨p.val + 1, hp⟩⟩ := by
          intro w hw
          have h := transportDomAgree_of_control I B sign w hw.1 hw.2
          rwa [child_label_next_prefix p ell a hp] at h
        obtain ⟨W, r, hWo, hzW, htag, h⟩ :=
          ((I.next.evaluation ()).raw sign
            ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
              prefixCoefficients (Function.update ell p a)
                ⟨p.val + 1, hp⟩⟩).locally_represented z (hdom z hz)
        refine ⟨W, r, hWo, hzW, htag, fun w hw => ?_⟩
        rw [samePacketPath_input_eq _ _ I.same_path]
        exact h w ⟨hw.1, hdom w hw.2⟩ }
  lift := fun sign => by
    show ((I.next.evaluation ()).raw sign
        ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
          prefixCoefficients (Function.update ell p a) ⟨p.val + 1, hp⟩⟩).lift
      = ((G.evaluation ()).raw sign
        (PacketLabel.child p (prefixCoefficients ell p) a)).lift
    rw [child_label_next_prefix p ell a hp]
    have e1 := (I.next.evaluation ()).raw_lift sign (⟨p.val + 1, hp⟩ : Fin m)
      (prefixCoefficients (Function.update ell p a) ⟨p.val + 1, hp⟩)
    have e2 := (G.evaluation ()).raw_lift sign (⟨p.val + 1, hp⟩ : Fin m)
      (prefixCoefficients (Function.update ell p a) ⟨p.val + 1, hp⟩)
    have eI : (I.next.evaluation ()).lift sign (⟨p.val + 1, hp⟩ : Fin m)
        = (G.evaluation ()).lift sign (⟨p.val + 1, hp⟩ : Fin m) :=
      congrFun (congrFun I.lifts sign) _
    rw [e1, eI]
    exact e2.symm
  constant := upgrade.constant
  constant_positive := upgrade.constant_positive
  precision := upgrade.precision
  precision_positive := upgrade.precision_positive
  far := far
  selected_ready := fun u hu => hstarts u (G.test.geometry.path_start.trans_lt hu)
  covers_fringe := fun sign z hfr hgt hfar => by
    have hstart : (B.narrowing ()).geometry.commonStart < z.re := by
      have h : ((B.narrowing ()).geometry.room sign p).start < z.re := hfr.1.1
      rwa [(B.narrowing ()).geometry.common_start] at h
    obtain ⟨hanchor, hupg⟩ := hready z.re hstart hfar
    exact ⟨
    childNarrowingFringe_mem_precedingTargets I B sign z hfr hgt,
      ((sub_le_self _ (V.state I.next.history).request.backstep_nonnegative).trans
        (le_add_of_nonneg_right upgrade.anchorMargin_nonnegative)).trans hanchor,
      upgrade.far.packet_ready () z.re hupg⟩
  bound := fun sign z hfr hgt hfar => by
    have hmem := childNarrowingFringe_mem_precedingTargets I B sign z hfr hgt
    have hstart : (B.narrowing ()).geometry.commonStart < z.re := by
      have h : ((B.narrowing ()).geometry.room sign p).start < z.re := hfr.1.1
      rwa [(B.narrowing ()).geometry.common_start] at h
    obtain ⟨hanchor, hupg⟩ := hready z.re hstart hfar
    have hb := upgrade.bound () sign (Nat.succ_pos p.val) z hmem hanchor hupg
    rw [previousLevel_succ_eq p hp (Nat.succ_pos p.val)] at hb
    have hb2 : ‖((I.next.evaluation ()).raw sign
          ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
            prefixCoefficients (Function.update ell p a) ⟨p.val + 1, hp⟩⟩).jet
          [] z‖ ≤ upgrade.constant * Real.exp
          (-upgrade.precision * (I.next.test.path.joinCost p z.re)) := hb
    rw [← samePacketPath_joinCost_eq _ _ I.same_path p z.re] at hb2
    exact hb2

#print axioms childUpgrade_of_childNarrowing

end Hilbert16.ZeroTargets

namespace Hilbert16.Blueprint.Packages

open Hilbert16.ZeroTargets

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m}

/-- Read the preceding-transition upgrade on the child's actual outer raw
determination and transport it back to the parent path with the retained
lift, on the child's own narrowed collar.
Source: 03-separation.tex:901–907,1045–1058,1065–1116,1243–1256. -/
theorem separation_child_upgrade_transport_proof
    {G : SelectedCoupledPrefix V p ell} {a : ℝ}
    {earlier : EarlierChildrenUpgraded G a} {hp : p.val + 1 < m}
    (I : ChildIsolation G a earlier hp) (B : CoupledProxyFamily I.next.coupled)
    (upgrade : PrecedingTransitionUpgrade I.next.coupled B)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) a)) :
    Nonempty (EarlierChildUpgrade G a) := by
  obtain ⟨far, hstarts, hready⟩ := exists_childTransport_far I B upgrade
  exact ⟨childUpgrade_of_childNarrowing I B upgrade zero far hstarts hready⟩

#print axioms separation_child_upgrade_transport_proof

end Hilbert16.Blueprint.Packages
