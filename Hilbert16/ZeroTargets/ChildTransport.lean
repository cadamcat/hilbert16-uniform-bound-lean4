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
import Hilbert16.Separation.SourceGeometry
import Hilbert16.ZeroTargets.SelectedTest
/-
Zero subtrees: child-upgrade transport from source inputs.

Mathematical names only. The preceding-transition upgrade lives on the
child coupling; its bound transfers verbatim onto a narrowing of the
parent geometry once the rooms agree as sets (the narrowing's fringe
inside the child's preceding fringe, above the child's anchor, inside
the evaluation domain). Labels match through the child-prefix identity,
inputs through the same-path hypothesis, and join costs through the
shared reference logarithms. Source: 03-separation.tex:901-907,
1045-1058,1065-1116,1243-1256.
-/
namespace Hilbert16.ZeroTargets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- The previous level of a child is its parent level. -/
theorem previousLevel_succ_eq {m : ℕ} (p : Fin m) (hp : p.val + 1 < m)
    (hp' : 0 < (⟨p.val + 1, hp⟩ : Fin m).val) :
    previousLevel (⟨p.val + 1, hp⟩ : Fin m) hp' = p := by
  unfold previousLevel
  apply Fin.ext
  show p.val + 1 - 1 = p.val
  omega

#print axioms previousLevel_succ_eq

/-- Tests on the same path inputs share their join costs. -/
theorem samePacketPath_joinCost_eq {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R R' : PacketRequest m n k b}
    (T : PacketTest F n b R) (U : PacketTest F n b R')
    (h : SamePacketPath T U) (i : Fin m) (u : ℝ) :
    T.path.joinCost i u = U.path.joinCost i u := by
  obtain ⟨_, href, _, _, _, _⟩ := h
  have hi : T.path.referenceLog i = U.path.referenceLog i :=
    congrFun href i
  show Real.exp (T.path.referenceLog i u) / deriv (T.path.referenceLog i) u
    = Real.exp (U.path.referenceLog i u) / deriv (U.path.referenceLog i) u
  rw [hi]

#print axioms samePacketPath_joinCost_eq

/-- The preceding fringe lies in the child evaluation domain.

The fringe at the previous level sits in the next band's room domain by
`fringe_overlap`; the child label in the request's labels (a planned
transition input) then covers that room domain by `requested_band`. -/
theorem precedingFringe_mem_evalDomain {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    {G : SelectedCoupledPrefix V p ell} {a : ℝ}
    {earlier : EarlierChildrenUpgraded G a} {hp : p.val + 1 < m}
    (I : ChildIsolation G a earlier hp)
    (B : CoupledProxyFamily I.next.coupled)
    (sign : Bool) (z : ℂ)
    (hfr : z ∈ precedingFringeTargets B () sign (Nat.succ_pos p.val))
    (hlab : (sign, ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
      prefixCoefficients (Function.update ell p a) ⟨p.val + 1, hp⟩⟩)
      ∈ (I.next.request).labels)
    (hwin : I.next.test.InWindow I.next.coupled.bounds.threshold z.re) :
    z ∈ ((I.next.evaluation ()).domain sign
      (PacketLabel.child p (prefixCoefficients ell p) a)) := by
  rw [child_label_next_prefix p ell a hp]
  have hzc := (B.narrowing ()).coupled_subset sign hfr.1
  simp only [precedingFringeTargets, Set.mem_ofPred_eq] at hfr
  obtain ⟨_, hfr2⟩ := hfr
  rw [previousLevel_succ_eq p hp (Nat.succ_pos p.val)] at hfr2
  have hdom : z ∈ (I.next.test.geometry.room sign ⟨p.val + 1, hp⟩).domain :=
    (I.next.test.geometry.fringe_overlap sign p hp) hfr2.1
  have hbelow : z ∈ (I.next.test.geometry.room sign ⟨p.val + 1, hp⟩).belowSide :=
    ⟨hdom, (Hilbert16.Separation.coupledDomain_below_outer_side _ hzc).le⟩
  exact (I.next.coupled.packet () sign).piece_domain ⟨p.val + 1, hp⟩ le_rfl z ⟨hbelow, hwin⟩
    (fun h => absurd h (lt_irrefl _))

#print axioms precedingFringe_mem_evalDomain

/-- The child label is requested, from the next control's prefix coverage. -/
theorem childLabel_mem_requestLabels {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    {G : SelectedCoupledPrefix V p ell} {a : ℝ}
    {earlier : EarlierChildrenUpgraded G a} {hp : p.val + 1 < m}
    (I : ChildIsolation G a earlier hp) (sign : Bool) :
    (sign, PacketLabel.child p (prefixCoefficients ell p) a)
      ∈ (I.next.request).labels := by
  have h := I.next.control.raw_labels sign (⟨p.val + 1, hp⟩ : Fin m) le_rfl
  rw [child_label_next_prefix p ell a hp]
  exact h

#print axioms childLabel_mem_requestLabels

/-- Domain coverage from the control's own label request. -/
theorem transportDomAgree_of_control {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    {G : SelectedCoupledPrefix V p ell} {a : ℝ}
    {earlier : EarlierChildrenUpgraded G a} {hp : p.val + 1 < m}
    (I : ChildIsolation G a earlier hp)
    (B : CoupledProxyFamily I.next.coupled)
    (sign : Bool) (z : ℂ)
    (hfr : z ∈ precedingFringeTargets B () sign (Nat.succ_pos p.val))
    (hwin : I.next.test.InWindow I.next.coupled.bounds.threshold z.re) :
    z ∈ ((I.next.evaluation ()).domain sign
      (PacketLabel.child p (prefixCoefficients ell p) a)) := by
  have hlab' : (sign, ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
      prefixCoefficients (Function.update ell p a) ⟨p.val + 1, hp⟩⟩)
      ∈ (I.next.request).labels :=
    child_label_next_prefix p ell a hp ▸ childLabel_mem_requestLabels I sign
  exact precedingFringe_mem_evalDomain I B sign z hfr hlab' hwin

#print axioms transportDomAgree_of_control

/-- The anchor floor follows from room starts above the anchor, for any
readiness threshold (the hypothesis is unused: only starts matter). -/
theorem reFloor_of_roomStarts {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    {G : SelectedCoupledPrefix V p ell} {a : ℝ}
    {earlier : EarlierChildrenUpgraded G a} {hp : p.val + 1 < m}
    (I : ChildIsolation G a earlier hp)
    (selected : AngularNarrowing G.test.geometry p)
    (hstarts : ∀ sign,
      I.next.test.workingAnchor ≤ (selected.geometry.room sign p).start)
    (H : RateThreshold m) :
    ∀ sign (z : ℂ), z ∈ (selected.geometry.room sign p).fringe →
      (selected.geometry.room sign p).good z.re
        + (selected.geometry.room sign p).collarWidth z.re
        < signedHeight sign z →
      H.Ready G.test.path z.re →
      I.next.test.workingAnchor ≤ z.re := by
  intro sign z hz _ _
  exact le_trans (hstarts sign) (le_of_lt hz.1.1)

#print axioms reFloor_of_roomStarts

/-- The union of two rate thresholds keeps both comparison lists. -/
def combinedTransportThreshold {m : ℕ} (ctl upg : RateThreshold m) :
    RateThreshold m :=
  ⟨ctl.comparisons ++ upg.comparisons⟩

/-- The union threshold dominates its right component outright. -/
theorem combinedThreshold_dominates {m : ℕ} (ctl upg : RateThreshold m) :
    ∀ e ∈ upg.comparisons,
      ∃ t ∈ (combinedTransportThreshold ctl upg).comparisons,
        e.1 = t.1 ∧ e.2 ≤ t.2 := by
  intro e he
  exact ⟨e, List.mem_append.mpr (Or.inr he), rfl, le_rfl⟩

#print axioms combinedThreshold_dominates

/-- A combined far threshold over a coupling: the base comparisons plus
extra ones covered by the family threshold. Readiness projects back to
the base; no numeric forcing on the base thresholds is needed. -/
def combinedTransportFar {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
    {G : CoupledFamily A E p ell} (base : CoupledFarThreshold G)
    (upg : RateThreshold m)
    (hexpr : ∀ e ∈ upg.comparisons,
      ∃ t ∈ A.threshold.comparisons, e.1 = t.1) :
    CoupledFarThreshold G where
  threshold := combinedTransportThreshold base.threshold upg
  expressions := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · obtain ⟨t, ht, heq⟩ := base.expressions e h
      exact ⟨t, ht, heq⟩
    · obtain ⟨t, ht, heq⟩ := hexpr e h
      exact ⟨t, ht, heq⟩
  packet_ready := fun i u h =>
    base.packet_ready i u (fun e he => h e (List.mem_append.mpr (Or.inl he)))

#print axioms combinedTransportFar

/-- Per-child source inputs for the upgrade transport. -/
structure ChildUpgradeTransportSource {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    {G : SelectedCoupledPrefix V p ell} {a : ℝ}
    {earlier : EarlierChildrenUpgraded G a} {hp : p.val + 1 < m}
    (I : ChildIsolation G a earlier hp)
    (B : CoupledProxyFamily I.next.coupled)
    (upgrade : PrecedingTransitionUpgrade I.next.coupled B)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) a)) where
  selected : AngularNarrowing G.test.geometry p
  far : CoupledFarThreshold G.coupled
  far_dominance : ∀ e ∈ upgrade.far.threshold.comparisons,
    ∃ t ∈ far.threshold.comparisons, e.1 = t.1 ∧ e.2 ≤ t.2
  room_agree : ∀ sign (z : ℂ), z ∈ (selected.geometry.room sign p).fringe →
    (selected.geometry.room sign p).good z.re
      + (selected.geometry.room sign p).collarWidth z.re
      < signedHeight sign z →
    far.threshold.Ready G.test.path z.re →
    z ∈ precedingFringeTargets B () sign (Nat.succ_pos p.val)
  re_floor : ∀ sign (z : ℂ), z ∈ (selected.geometry.room sign p).fringe →
    (selected.geometry.room sign p).good z.re
      + (selected.geometry.room sign p).collarWidth z.re
      < signedHeight sign z →
    far.threshold.Ready G.test.path z.re →
    I.next.test.workingAnchor + upgrade.anchorMargin ≤ z.re
  dom_agree : ∀ sign (z : ℂ),
    z ∈ precedingFringeTargets B () sign (Nat.succ_pos p.val) →
    z ∈ ((I.next.evaluation ()).domain sign
      ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
        prefixCoefficients (Function.update ell p a) ⟨p.val + 1, hp⟩⟩)
  selected_ready : ∀ u, G.test.path.start < u →
    far.threshold.Ready G.test.path u →
    ∀ sign j, (selected.geometry.room sign j).start < u
  contour_order : 2 ≤ G.request.taylorOrder

/-- An earlier-child upgrade from the upgrade and its source inputs. -/
def childUpgrade_of_transport {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    {G : SelectedCoupledPrefix V p ell} {a : ℝ}
    {earlier : EarlierChildrenUpgraded G a} {hp : p.val + 1 < m}
    (I : ChildIsolation G a earlier hp)
    (B : CoupledProxyFamily I.next.coupled)
    (upgrade : PrecedingTransitionUpgrade I.next.coupled B)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) a))
    (src : ChildUpgradeTransportSource I B upgrade zero) :
    EarlierChildUpgrade G a where
  zero := zero
  contourHistory := G.history
  contour_path := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  contour_order := src.contour_order
  contourLevel := p
  contour_level := le_rfl
  selected := src.selected
  domain := fun sign => precedingFringeTargets B () sign (Nat.succ_pos p.val)
  raw := fun sign =>
    { lift := ((I.next.evaluation ()).raw sign
        ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
          prefixCoefficients (Function.update ell p a) ⟨p.val + 1, hp⟩⟩).lift
      jet := ((I.next.evaluation ()).raw sign
        ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
          prefixCoefficients (Function.update ell p a) ⟨p.val + 1, hp⟩⟩).jet
      locally_represented := by
        intro z hz
        have hlab : PacketLabel.child p (prefixCoefficients ell p) a
            = ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
              prefixCoefficients (Function.update ell p a) ⟨p.val + 1, hp⟩⟩ :=
          child_label_next_prefix p ell a hp
        rw [hlab]
        obtain ⟨W, r, hWo, hzW, htag, h⟩ :=
          ((I.next.evaluation ()).raw sign
            ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
              prefixCoefficients (Function.update ell p a)
                ⟨p.val + 1, hp⟩⟩).locally_represented z
            (src.dom_agree sign z hz)
        refine ⟨W, r, hWo, hzW, htag, fun w hw => ?_⟩
        have hin : G.test.input = I.next.test.input :=
          samePacketPath_input_eq _ _ I.same_path
        rw [hin]
        exact h w ⟨hw.1, src.dom_agree sign w hw.2⟩ }
  lift := fun sign => by
    have hlab : PacketLabel.child p (prefixCoefficients ell p) a
        = ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
          prefixCoefficients (Function.update ell p a) ⟨p.val + 1, hp⟩⟩ :=
      child_label_next_prefix p ell a hp
    show ((I.next.evaluation ()).raw sign
        ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
          prefixCoefficients (Function.update ell p a) ⟨p.val + 1, hp⟩⟩).lift
      = ((G.evaluation ()).raw sign
        (PacketLabel.child p (prefixCoefficients ell p) a)).lift
    rw [hlab]
    have e1 := ((I.next.evaluation ()).raw_lift sign
      (⟨p.val + 1, hp⟩ : Fin m)
      (prefixCoefficients (Function.update ell p a) ⟨p.val + 1, hp⟩))
    have e2 := ((G.evaluation ()).raw_lift sign
      (⟨p.val + 1, hp⟩ : Fin m)
      (prefixCoefficients (Function.update ell p a) ⟨p.val + 1, hp⟩))
    have eI : ((I.next.evaluation ()).lift sign (⟨p.val + 1, hp⟩ : Fin m))
        = ((G.evaluation ()).lift sign (⟨p.val + 1, hp⟩ : Fin m)) :=
      congrFun (congrFun I.lifts sign) _
    rw [e1, eI]
    exact e2.symm
  constant := upgrade.constant
  constant_positive := upgrade.constant_positive
  precision := upgrade.precision
  precision_positive := upgrade.precision_positive
  far := src.far
  selected_ready := fun u hu => src.selected_ready u (G.test.geometry.path_start.trans_lt hu)
  covers_fringe := fun sign z hfr hgt hready =>
    src.room_agree sign z hfr hgt hready
  bound := fun sign z hfr hgt hready => by
    have hmem : z ∈ precedingFringeTargets B () sign (Nat.succ_pos p.val) :=
      src.room_agree sign z hfr hgt hready
    have hanchor : I.next.test.workingAnchor + upgrade.anchorMargin ≤ z.re :=
      src.re_floor sign z hfr hgt hready
    have htrans : upgrade.far.threshold.Ready I.next.test.path z.re :=
      samePathReady_of_thresholdDominance _ _ I.same_path _ _
        src.far_dominance _ hready
    have hb := upgrade.bound () sign (Nat.succ_pos p.val) z hmem hanchor
      htrans
    rw [previousLevel_succ_eq p hp (Nat.succ_pos p.val)] at hb
    have hb2 : ‖((I.next.evaluation ()).raw sign
          ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
            prefixCoefficients (Function.update ell p a) ⟨p.val + 1, hp⟩⟩).jet
          [] z‖ ≤ upgrade.constant * Real.exp
          (-upgrade.precision * (I.next.test.path.joinCost p z.re)) := hb
    have hjc : I.next.test.path.joinCost p z.re
        = G.test.path.joinCost p z.re :=
      (samePacketPath_joinCost_eq _ _ I.same_path p z.re).symm
    rw [hjc] at hb2
    exact hb2

#print axioms childUpgrade_of_transport

end Hilbert16.ZeroTargets
