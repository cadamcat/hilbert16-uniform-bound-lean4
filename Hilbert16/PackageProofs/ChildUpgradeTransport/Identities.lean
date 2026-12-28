import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.Isolation
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.SourceEnvelope.Top.SourceGeometry
/-!
# Labels, inputs, costs and raw-domain coverage

Source: 03-separation.tex:901–907,1045–1058,1065–1116,1243–1256.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.PackageProofs.ChildUpgradeTransport

/-- Appending one exponent gives exactly the next selected prefix label. -/
theorem child_label_next_prefix {m : ℕ} (p : Fin m) (ell : Space m) (a : ℝ)
    (hp : p.val + 1 < m) :
    PacketLabel.child p (prefixCoefficients ell p) a =
      ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
        prefixCoefficients (Function.update ell p a) ⟨p.val + 1, hp⟩⟩ := by
  classical
  have hcoeff : Fin.snoc (prefixCoefficients ell p) a =
      prefixCoefficients (Function.update ell p a) ⟨p.val + 1, hp⟩ := by
    funext j
    refine Fin.lastCases ?_ ?_ j
    · rw [Fin.snoc_last]
      change a = Function.update ell p a p
      simp
    · intro i
      rw [Fin.snoc_castSucc]
      have hne : (⟨i.val, lt_trans i.isLt p.isLt⟩ : Fin m) ≠ p := by
        intro heq
        have hv : i.val = p.val := congrArg Fin.val heq
        exact (ne_of_lt i.isLt) hv
      change ell ⟨i.val, lt_trans i.isLt p.isLt⟩ =
        Function.update ell p a ⟨i.val, lt_trans i.isLt p.isLt⟩
      simp only [Function.update_of_ne hne]
  change (⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
    Fin.snoc (prefixCoefficients ell p) a⟩ : PacketLabel m) = _
  rw [hcoeff]


/-- The previous level of a child is its parent level. -/
theorem previousLevel_succ_eq {m : ℕ} (p : Fin m) (hp : p.val + 1 < m)
    (hp' : 0 < (⟨p.val + 1, hp⟩ : Fin m).val) :
    previousLevel (⟨p.val + 1, hp⟩ : Fin m) hp' = p := by
  unfold previousLevel
  apply Fin.ext
  show p.val + 1 - 1 = p.val
  omega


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
    ⟨hdom, (Hilbert16.PackageProofs.SourceEnvelope.coupledDomain_below_outer_side _ hzc).le⟩
  exact (I.next.coupled.packet () sign).piece_domain ⟨p.val + 1, hp⟩ le_rfl z ⟨hbelow, hwin⟩
    (fun h => absurd h (lt_irrefl _))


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


/-- Tests on the same path inputs share their input function. -/
theorem samePacketPath_input_eq {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R R' : PacketRequest m n k b}
    (T : PacketTest F n b R) (U : PacketTest F n b R')
    (h : SamePacketPath T U) : T.input = U.input := by
  obtain ⟨hfree, _, _, _, _, hord⟩ := h
  funext z
  simp only [PacketTest.input, hfree, hord]

end Hilbert16.PackageProofs.ChildUpgradeTransport
