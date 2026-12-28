import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Owning regions of the factors of graph sources -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {T : PacketTest F n b R}

private theorem ownerRegion_belowSide (T : PacketTest F n b R) (sign : Bool) (j : Fin m)
    (region : PacketRegion) : T.ownerRegion sign j region ⊆ (T.geometry.room sign j).belowSide := by
  cases region
  · exact Set.Subset.rfl
  · intro z hz
    have order := (T.geometry.room sign j).ordered z.re hz.1.1
    have side := (T.geometry.room sign j).side_positive z.re hz.1.1
    exact ⟨hz.1, by linarith [(abs_lt.mp hz.2).2, order.2.1]⟩
  · exact BandRoom.fringe_subset_belowSide _

private theorem fringe_belowSide_next (T : PacketTest F n b R) (sign : Bool) (j : Fin m)
    (next : j.val + 1 < m) {z : ℂ} (fringe : z ∈ (T.geometry.room sign j).fringe) :
    z ∈ (T.geometry.room sign ⟨j.val + 1, next⟩).belowSide := by
  let l : Fin m := ⟨j.val + 1, next⟩
  have room : z ∈ (T.geometry.room sign l).domain := T.geometry.fringe_overlap sign j next fringe
  have after : T.geometry.commonStart < z.re := by
    rw [← T.geometry.common_start sign j]
    exact fringe.1.1
  have nested := T.geometry.contours_nested sign j next z.re after
  have earlierWidth := (T.geometry.room sign j).side_positive z.re fringe.1.1
  have laterWidth := (T.geometry.room sign l).side_positive z.re room.1
  have collarWidth := (T.geometry.room sign l).collar_positive z.re room.1
  have order := (T.geometry.room sign l).ordered z.re room.1
  exact ⟨room, by change signedHeight sign z ≤ (T.geometry.room sign l).side z.re
                  change _ < (T.geometry.room sign l).good z.re - (T.geometry.room sign l).collarWidth z.re at nested
                  linarith [fringe.2.2, order.2.1]⟩

private theorem owned_use_belowSide (v : PacketDomainUse m) (owned : v.Owned)
    {j : Fin m} {a : Space j.val} (label : v.label = ⟨j.castSucc, a⟩) {z : ℂ}
    (atUse : z ∈ T.ownerRegion v.sign v.owner v.region) : z ∈ (T.geometry.room v.sign j).belowSide := by
  have depth : v.label.1.val = j.val := congrArg (fun p : PacketLabel m => p.1.val) label
  rcases owned with own | ⟨next, region⟩ | last
  · have owner : v.owner = j := Fin.ext (own.trans depth)
    exact owner ▸ ownerRegion_belowSide T v.sign v.owner v.region atUse
  · have bound : v.owner.val + 1 < m := (next.trans depth).symm ▸ j.isLt
    have nextBand : (⟨v.owner.val + 1, bound⟩ : Fin m) = j := Fin.ext (next.trans depth)
    have fringe : z ∈ (T.geometry.room v.sign v.owner).fringe := by
      simpa only [region, PacketTest.ownerRegion] using atUse
    exact nextBand ▸ fringe_belowSide_next T v.sign v.owner bound fringe
  · exact (j.isLt.ne (depth.symm.trans last)).elim

/-- A requested main coefficient in a nonterminal band occurs on its own band proper.
An occurrence on a preceding fringe is already inside that band proper.
Source: `03-separation.tex:115–147`; `04-calculus.tex:101–109,128–133`. -/
theorem mainDemandBelowSide {sign : Bool} {j : Fin m} {a : Space j.val} {z : ℂ}
    (use : T.MainDemandAt R sign ⟨j.castSucc, a⟩ z) : z ∈ (T.geometry.room sign j).belowSide := by
  rcases use with ⟨p, cp, label, _, room⟩ | ⟨v, _, _, sameSign, label, own, room⟩
  · have h : p = j := Fin.ext (congrArg (fun p : PacketLabel m => p.1.val) label.symm)
    exact h ▸ room
  · exact sameSign ▸ owned_use_belowSide v own label room

/-- A requested nonterminal background coefficient likewise occurs on its own band proper.
Source: `03-separation.tex:115–147`; `04-calculus.tex:128–158`. -/
theorem backgroundDemandBelowSide {l : Fin m} {sign : Bool} {j : Fin m} {a : Space j.val} {z : ℂ}
    (use : T.BackgroundDemandAt R l sign ⟨j.castSucc, a⟩ z) : z ∈ (T.geometry.room sign j).belowSide := by
  obtain ⟨v, _, sameSign, _, label, own, room⟩ := use
  exact sameSign ▸ owned_use_belowSide v own label room

private theorem laterRoom_lower_positive (T : PacketTest F n b R) (sign : Bool)
    (j : Fin m) (positive : 0 < j.val) {u : ℝ} (after : T.geometry.commonStart < u) :
    0 < (T.geometry.room sign j).lower u := by
  rw [T.geometry.entering_boundary sign j positive u after]
  have start : (T.geometry.room sign ⟨j.val - 1, by omega⟩).start < u := by
    rw [T.geometry.common_start]; exact after
  obtain ⟨good, collar⟩ := (T.geometry.room sign ⟨j.val - 1, by omega⟩).collar_small u start
  linarith

/-- At a selected join, every later room containing the point reads it below its
side. The nesting compares good collars with sides, and positive lower boundaries
exclude the opposite sign. Source: `02-flags.tex:581–634`; `03-separation.tex:115–147,187–204`. -/
theorem joinLaterRoom_belowSide {sign sign' : Bool} {j p : Fin m} {z : ℂ} (later : j < p)
    (join : z ∈ (T.geometry.room sign j).collar) (room : z ∈ (T.geometry.room sign' p).domain) :
    z ∈ (T.geometry.room sign' p).belowSide := by
  have after : T.geometry.commonStart < z.re := by
    rw [← T.geometry.common_start sign j]; exact join.1.1
  have starts (s : Bool) (l : Fin m) : (T.geometry.room s l).start < z.re := by
    rw [T.geometry.common_start]; exact after
  have atJoin : 0 < signedHeight sign z := by
    obtain ⟨good, small⟩ := (T.geometry.room sign j).collar_small z.re (starts sign j)
    linarith [(abs_lt.mp join.2).1]
  have pj : j.val < p.val := Fin.lt_def.mp later
  have atLater : 0 < signedHeight sign' z :=
    (laterRoom_lower_positive T sign' p ((Nat.zero_le _).trans_lt pj) after).trans room.2.1
  have same : sign' = sign := by
    by_contra opposite
    have negative : signedHeight sign' z = -signedHeight sign z := by
      cases sign <;> cases sign' <;> simp_all [signedHeight, lateralSign]
    linarith
  subst sign'
  let low (l : Fin m) := (T.geometry.room sign l).good z.re - (T.geometry.room sign l).collarWidth z.re
  have advance (l : Fin m) (next : l.val + 1 < m) :
      (T.geometry.room sign l).good z.re + (T.geometry.room sign l).collarWidth z.re <
        low ⟨l.val + 1, next⟩ := by
    have order := (T.geometry.room sign l).ordered z.re (starts sign l)
    have width := (T.geometry.room sign l).side_positive z.re (starts sign l)
    have nest := T.geometry.contours_nested sign l next z.re after
    dsimp [low]
    linarith [order.2.1]
  have next : j.val + 1 < m := by omega
  have lowMono : ∀ a (p' : Fin m), j.val + 1 ≤ a → p'.val = a → low ⟨j.val + 1, next⟩ ≤ low p' := by
    intro a p' ha hval
    induction a, ha using Nat.le_induction generalizing p' with
    | base =>
      have h : p' = (⟨j.val + 1, next⟩ : Fin m) := Fin.ext hval
      rw [h]
    | succ a ha ih =>
      have bound : a < m := by omega
      have next' : a + 1 < m := by omega
      let prev : Fin m := ⟨a, bound⟩
      have hi := ih prev rfl
      have step := advance prev next'
      have width := (T.geometry.room sign prev).collar_positive z.re (starts sign prev)
      have identify : (⟨prev.val + 1, next'⟩ : Fin m) = p' := Fin.ext hval.symm
      rw [identify] at step
      dsimp [low] at hi ⊢
      linarith
  have nested := lowMono p.val p (by omega) rfl
  have upper : signedHeight sign z < low ⟨j.val + 1, next⟩ :=
    by linarith [(abs_lt.mp join.2).2, advance j next]
  have wide := (T.geometry.room sign p).ordered z.re (starts sign p)
  have cp := (T.geometry.room sign p).collar_positive z.re (starts sign p)
  have sp := (T.geometry.room sign p).side_positive z.re (starts sign p)
  exact ⟨room, by dsimp [low] at nested upper; linarith [wide.2.1]⟩

#print axioms mainDemandBelowSide
#print axioms backgroundDemandBelowSide
#print axioms joinLaterRoom_belowSide

end Hilbert16.CleanRoom
