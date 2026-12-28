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
import Hilbert16.PackageProofs.ChildUpgradeTransport.Identities
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SuccessorChildFar
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SuccessorChildFringe
import Hilbert16.PackageProofs.SourceEnvelope.Top.SourceGeometry
/-!
# Transporting a raw upgrade along the actual successor path

The child's own narrowed geometry and raw evaluation are retained. The
transport needs the same input and lift, without an isolation record.
Source: 03-separation.tex:901–907,1045–1058,1065–1116,1243–1256.
-/

noncomputable section
open Set Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.ChildUpgradeTransport
open scoped Topology
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

/-- The requested raw child is evaluated on the admitted preceding fringe.
Source: 03-separation.tex:91–112,901–907,1243–1256. -/
theorem probe_successor_raw_domain {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    {hp : p.val + 1 < m}
    (next : SelectedCoupledPrefix V ⟨p.val + 1, hp⟩ ell)
    (B : CoupledProxyFamily next.coupled) (sign : Bool) (z : ℂ)
    (hz : z ∈ precedingFringeTargets B () sign (Nat.succ_pos p.val))
    (hw : next.test.InWindow next.coupled.bounds.threshold z.re) :
    z ∈ (next.evaluation ()).domain sign ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
      prefixCoefficients ell ⟨p.val + 1, hp⟩⟩ := by
  have hfr := hz.2.1
  rw [previousLevel_succ_eq p hp (Nat.succ_pos p.val)] at hfr
  have houter := (B.narrowing ()).coupled_subset sign hz.1
  have hside := Hilbert16.PackageProofs.SourceEnvelope.coupledDomain_below_outer_side _ houter
  exact (next.coupled.packet () sign).piece_domain _ le_rfl z
    ⟨⟨next.test.geometry.fringe_overlap sign p hp hfr, hside.le⟩, hw⟩
    (fun h => absurd h (lt_irrefl _))

/-- The earlier-child upgrade on the child's own narrowed geometry, from a
far threshold of the parent coupling with the two readiness properties. -/
def probe_successor_child_upgrade {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) {a : ℝ} {hp : p.val + 1 < m}
    (next : SelectedCoupledPrefix V ⟨p.val + 1, hp⟩ (Function.update ell p a))
    (same : SamePacketPath G.test next.test)
    (lifts : (next.evaluation ()).lift = (G.evaluation ()).lift)
    (B : CoupledProxyFamily next.coupled)
    (upgrade : PrecedingTransitionUpgrade next.coupled B)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) a))
    (far : CoupledFarThreshold G.coupled)
    (hstarts : ∀ u, G.test.path.start < u → far.threshold.Ready G.test.path u →
      ∀ sign j, ((B.narrowing ()).geometry.room sign j).start < u)
    (hready : ∀ u, (B.narrowing ()).geometry.commonStart < u →
      far.threshold.Ready G.test.path u →
        next.test.workingAnchor + upgrade.anchorMargin ≤ u ∧
          upgrade.far.threshold.Ready next.test.path u) :
    EarlierChildUpgrade G a where
  zero := zero
  contourHistory := next.history
  contour_path := same
  contour_order := next.control.taylor_order (Nat.succ_pos p.val)
  contourLevel := ⟨p.val + 1, hp⟩
  contour_level := Nat.le_succ p.val
  selected := B.narrowing ()
  domain := fun sign => {z ∈ precedingFringeTargets B () sign (Nat.succ_pos p.val) |
    next.test.InWindow next.coupled.bounds.threshold z.re}
  raw := fun sign =>
    { lift := ((next.evaluation ()).raw sign
        ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
          prefixCoefficients (Function.update ell p a) ⟨p.val + 1, hp⟩⟩).lift
      jet := ((next.evaluation ()).raw sign
        ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
          prefixCoefficients (Function.update ell p a) ⟨p.val + 1, hp⟩⟩).jet
      locally_represented := by
        intro z hz
        rw [Hilbert16.Blueprint.child_label_next_prefix p ell a hp]
        have hdom : ∀ w, w ∈ {z ∈ precedingFringeTargets B () sign (Nat.succ_pos p.val) |
            next.test.InWindow next.coupled.bounds.threshold z.re} →
            w ∈ (next.evaluation ()).domain sign
              ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
                prefixCoefficients (Function.update ell p a) ⟨p.val + 1, hp⟩⟩ := by
          intro w hw
          exact probe_successor_raw_domain next B sign w hw.1 hw.2
        obtain ⟨W, r, hWo, hzW, htag, h⟩ :=
          ((next.evaluation ()).raw sign
            ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
              prefixCoefficients (Function.update ell p a)
                ⟨p.val + 1, hp⟩⟩).locally_represented z (hdom z hz)
        refine ⟨W, r, hWo, hzW, htag, fun w hw => ?_⟩
        rw [samePacketPath_input_eq _ _ same]
        exact h w ⟨hw.1, hdom w hw.2⟩ }
  lift := fun sign => by
    show ((next.evaluation ()).raw sign
        ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
          prefixCoefficients (Function.update ell p a) ⟨p.val + 1, hp⟩⟩).lift
      = ((G.evaluation ()).raw sign
        (PacketLabel.child p (prefixCoefficients ell p) a)).lift
    rw [Hilbert16.Blueprint.child_label_next_prefix p ell a hp]
    have e1 := (next.evaluation ()).raw_lift sign (⟨p.val + 1, hp⟩ : Fin m)
      (prefixCoefficients (Function.update ell p a) ⟨p.val + 1, hp⟩)
    have e2 := (G.evaluation ()).raw_lift sign (⟨p.val + 1, hp⟩ : Fin m)
      (prefixCoefficients (Function.update ell p a) ⟨p.val + 1, hp⟩)
    have eI : (next.evaluation ()).lift sign (⟨p.val + 1, hp⟩ : Fin m)
        = (G.evaluation ()).lift sign (⟨p.val + 1, hp⟩ : Fin m) :=
      congrFun (congrFun lifts sign) _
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
    probe_successor_fringe_target next B sign z hfr hgt,
      ((sub_le_self _ next.request.backstep_nonnegative).trans
        (le_add_of_nonneg_right upgrade.anchorMargin_nonnegative)).trans hanchor,
      upgrade.far.packet_ready () z.re hupg⟩
  bound := fun sign z hfr hgt hfar => by
    have hmem := probe_successor_fringe_target next B sign z hfr hgt
    have hstart : (B.narrowing ()).geometry.commonStart < z.re := by
      have h : ((B.narrowing ()).geometry.room sign p).start < z.re := hfr.1.1
      rwa [(B.narrowing ()).geometry.common_start] at h
    obtain ⟨hanchor, hupg⟩ := hready z.re hstart hfar
    have hb := upgrade.bound () sign (Nat.succ_pos p.val) z hmem hanchor hupg
    rw [previousLevel_succ_eq p hp (Nat.succ_pos p.val)] at hb
    have hb2 : ‖((next.evaluation ()).raw sign
          ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
            prefixCoefficients (Function.update ell p a) ⟨p.val + 1, hp⟩⟩).jet
          [] z‖ ≤ upgrade.constant * Real.exp
          (-upgrade.precision * (next.test.path.joinCost p z.re)) := hb
    rw [← samePacketPath_joinCost_eq _ _ same p z.re] at hb2
    exact hb2

/-- The actual successor supplies an earlier-child record with the same
constant and precision; only its parent far threshold is chosen afresh. -/
theorem probe_successor_returns_upgrade {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) {a : ℝ} {hp : p.val + 1 < m}
    (next : SelectedCoupledPrefix V ⟨p.val + 1, hp⟩ (Function.update ell p a))
    (same : SamePacketPath G.test next.test)
    (lifts : (next.evaluation ()).lift = (G.evaluation ()).lift)
    (B : CoupledProxyFamily next.coupled) (U : PrecedingTransitionUpgrade next.coupled B)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) a)) :
    ∃ Z : EarlierChildUpgrade G a, Z.constant = U.constant ∧ Z.precision = U.precision ∧
      Z.contourHistory = next.history := by
  obtain ⟨far, hstarts, hready⟩ := probe_successor_upgrade_far G next same B U
  exact ⟨probe_successor_child_upgrade G next same lifts B U zero far hstarts hready,
    rfl, rfl, rfl⟩

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
