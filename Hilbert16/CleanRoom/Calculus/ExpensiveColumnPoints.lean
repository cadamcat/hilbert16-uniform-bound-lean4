import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.OrdinaryColumnGrowth
/-! # The band of an expensive column point

A below-side point whose exceptional cost exceeds its owning scale
lies above the real ray in a band with an uncapped free predecessor.
This is the band whose graph and old column reads are needed.
Source: `02-flags.tex:581–612,842–877`;
`03-separation.tex:149–172`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}

/-- Every expensive below-side point at a large scale is an
off-ray target of one positive band with an uncapped predecessor. -/
theorem expensive_column_point
    (explicit : ∀ i, ExplicitRulesTo (A.test i).path ((A.test i).workingAnchor - R.backstep))
    {i : ι} {sign : Bool} {j : Fin m} {z : ℂ}
    (below : z ∈ ((A.test i).geometry.room sign j).belowSide)
    (large : 1 ≤ (((A.test i).geometry.determination sign j).scale j z).re)
    (costly : (((A.test i).geometry.determination sign j).scale j z).re < (A.test i).path.enteringExceptional j) :
    z ∈ usablePacketBand (A.test i) sign j ∧ 0 < signedHeight sign z ∧
      ∃ hj : 0 < j.val, (⟨j.val - 1, by omega⟩ : Fin m) ∈ range F.freeNode ∧
        ∃ x, (A.test i).path.uncappedAnchor ⟨j.val - 1, by omega⟩ = some x := by
  obtain ⟨hj, free, mark⟩ := free_predecessor_of_expensive_column (A := A) explicit large costly
  let G := (A.test i).geometry
  let p : Fin m := ⟨j.val - 1, by omega⟩
  have started : G.commonStart < z.re := (G.common_start sign j).symm.trans_lt below.1.1
  have past : (G.room sign p).start < z.re := (G.common_start sign p).trans_lt started
  have edge := G.entering_boundary sign j hj z.re started
  have lower := below.1.2.1
  change (G.room sign j).lower z.re < signedHeight sign z at lower
  rw [edge] at lower
  refine ⟨⟨below.1, below.2⟩, ?_, hj, free, mark⟩
  have collar := (G.room sign p).collar_small z.re past
  have width := (G.room sign p).collar_positive z.re past
  change (G.room sign p).good z.re - (G.room sign p).collarWidth z.re < signedHeight sign z at lower
  linarith

#print axioms expensive_column_point

end Hilbert16.CleanRoom.Series
