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
    ⟨hdom, (Hilbert16.Separation.coupledDomain_below_outer_side _ hzc).le⟩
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

end Hilbert16.ZeroTargets
