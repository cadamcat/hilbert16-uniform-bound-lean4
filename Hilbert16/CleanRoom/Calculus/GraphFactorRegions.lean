import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
/-! # Owning regions of the factors of graph sources -/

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

/-- A requested nonterminal background coefficient likewise occurs on its own band proper.
Source: `03-separation.tex:115–147`; `04-calculus.tex:128–158`. -/
theorem backgroundDemandBelowSide {l : Fin m} {sign : Bool} {j : Fin m} {a : Space j.val} {z : ℂ}
    (use : T.BackgroundDemandAt R l sign ⟨j.castSucc, a⟩ z) : z ∈ (T.geometry.room sign j).belowSide := by
  obtain ⟨v, _, sameSign, _, label, own, room⟩ := use
  exact sameSign ▸ owned_use_belowSide v own label room

end Hilbert16.CleanRoom
