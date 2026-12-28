import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.Isolation
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-
Zero subtrees: the child's selected fringe lies among its preceding targets.

Mathematical names only. Let `N` be the narrowed geometry of a proxy family
on an isolated child coupling at level `p + 1`. A point of the level-`p`
fringe of `N` above the level-`p` collar lies in the level-`(p + 1)` coupled
domain of `N` (the fringe overlaps the next room, and the next side lies
above the nested contours), and in the level-`p` fringe of the child test's
own geometry above its collar (the narrowing keeps the inner good contour,
collar width and side of band `p < p + 1`, and its rooms are inside the
original rooms). Source: 03-separation.tex:93–94,105–106,270–294,901–907,
1065–1092.
-/
namespace Hilbert16.ZeroTargets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/- Proof sketch.
Write `N := (B.narrowing ()).geometry` and `N₀ := I.next.test.geometry`, so
`B.narrowing () : AngularNarrowing N₀ ⟨p.val + 1, hp⟩`. From `hfr` get
`z ∈ (N.room sign p).domain`, hence `(N.room sign p).start < z.re` and
`N.commonStart < z.re` (`N.common_start`).
(1) `z ∈ coupledDomain N sign ⟨p.val + 1, hp⟩`: take `j := ⟨p.val + 1, hp⟩`
(the `if` is false); `z ∈ (N.room sign j).domain` by `N.fringe_overlap sign p hp`;
`signedHeight sign z ≤ (N.room sign p).side z.re` (from `hfr`),
`side + sideWidth < good_{p+1} - collar_{p+1}` (`N.contours_nested sign p hp`),
`good_{p+1} + collar_{p+1} < side_{p+1} - sideWidth_{p+1}` (`(N.room sign j).ordered`),
and the widths are positive (`side_positive`, `collar_positive`).
(2) the level-`p` fringe/collar conditions of `N₀` (after rewriting
`previousLevel ⟨p.val + 1, hp⟩ _ = p`, e.g. by `Fin.ext` and `omega`, or
`ZeroTargets.previousLevel_succ_eq` once imported): domain by
`(B.narrowing ()).domains sign p`; `N₀.start < z.re` from that domain; then
`(B.narrowing ()).inner_joins sign p z.re` and `(B.narrowing ()).inner_rooms sign p z.re`
(with `p < ⟨p.val + 1, hp⟩`) give equal good, collarWidth and side at `z.re`. -/
/-- A point of the child narrowing's level-`p` fringe above its level-`p`
collar is a preceding-fringe target of the child coupling.
Source: 03-separation.tex:93–94,105–106,270–294,901–907,1065–1092. -/
theorem childNarrowingFringe_mem_precedingTargets {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    {G : SelectedCoupledPrefix V p ell} {a : ℝ}
    {earlier : EarlierChildrenUpgraded G a} {hp : p.val + 1 < m}
    (I : ChildIsolation G a earlier hp)
    (B : CoupledProxyFamily I.next.coupled) (sign : Bool) (z : ℂ)
    (hfr : z ∈ ((B.narrowing ()).geometry.room sign p).fringe)
    (hgt : ((B.narrowing ()).geometry.room sign p).good z.re +
      ((B.narrowing ()).geometry.room sign p).collarWidth z.re < signedHeight sign z) :
    z ∈ precedingFringeTargets B () sign (Nat.succ_pos p.val) := by
  let child : Fin m := ⟨p.val + 1, hp⟩
  let N := (B.narrowing ()).geometry
  have hprev : previousLevel child (Nat.succ_pos p.val) = p := by
    unfold previousLevel
    apply Fin.ext
    change p.val + 1 - 1 = p.val
    omega
  have hfrKeep : z ∈ (N.room sign p).fringe := hfr
  rcases hfr with ⟨hdom, hlow, hside⟩
  have hdom0 : z ∈ (I.next.test.geometry.room sign p).domain :=
    (B.narrowing ()).domains sign p hdom
  have hstart0 : (I.next.test.geometry.room sign p).start < z.re := hdom0.1
  have hjoin := (B.narrowing ()).inner_joins sign p z.re (by
    change p.val < p.val + 1
    omega) hdom.1 hstart0
  have hrooms := (B.narrowing ()).inner_rooms sign p z.re (by
    change p.val < p.val + 1
    omega) hdom.1 hstart0
  have hlow0 : (I.next.test.geometry.room sign p).good z.re -
      (I.next.test.geometry.room sign p).collarWidth z.re < signedHeight sign z := by
    rw [← hjoin, ← hrooms.1]
    exact hlow
  have hfr0 : z ∈ (I.next.test.geometry.room sign p).fringe := by
    refine ⟨hdom0, hlow0, ?_⟩
    rw [← hrooms.2]
    exact hside
  have hgt0 : (I.next.test.geometry.room sign p).good z.re +
      (I.next.test.geometry.room sign p).collarWidth z.re < signedHeight sign z := by
    rw [← hjoin, ← hrooms.1]
    exact hgt
  have hnextDom : z ∈ (N.room sign child).domain :=
    N.fringe_overlap sign p hp hfrKeep
  have hcommon : N.commonStart < z.re := by
    rw [← N.common_start sign p]
    exact hdom.1
  have hnest := N.contours_nested sign p hp z.re hcommon
  have hordered := (N.room sign child).ordered z.re hnextDom.1
  have hcollarPos := (N.room sign child).collar_positive z.re hnextDom.1
  have hwidthPos := (N.room sign child).side_positive z.re hnextDom.1
  have hparentWidthPos := (N.room sign p).side_positive z.re hdom.1
  have hnextSide : signedHeight sign z < (N.room sign child).side z.re := by
    rcases hordered with ⟨_, hordered, _⟩
    linarith
  have hcoupled : z ∈ coupledDomain N sign child := by
    change ∃ j : Fin m, j ≤ child ∧ z ∈ (N.room sign j).domain ∧
      (if j < child then signedHeight sign z <
        (N.room sign j).good z.re + (N.room sign j).collarWidth z.re
       else signedHeight sign z < (N.room sign child).side z.re)
    refine ⟨child, le_rfl, hnextDom, ?_⟩
    simpa using hnextSide
  change z ∈ coupledDomain N sign child ∧
    z ∈ (I.next.test.geometry.room sign (previousLevel child
      (Nat.succ_pos p.val))).fringe ∧
    (I.next.test.geometry.room sign (previousLevel child
      (Nat.succ_pos p.val))).good z.re +
      (I.next.test.geometry.room sign (previousLevel child
        (Nat.succ_pos p.val))).collarWidth z.re < signedHeight sign z
  exact ⟨hcoupled, by simpa only [hprev] using hfr0,
    by simpa only [hprev] using hgt0⟩

end Hilbert16.ZeroTargets
