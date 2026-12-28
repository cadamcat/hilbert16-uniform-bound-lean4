import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ReadyAngularGrowth
import Hilbert16.CleanRoom.Calculus.ResponseBand
/-! # Evaluation in the forward room from the prescribed backstep -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {tests : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (tests.test i)}

/-- Each original owning fringe is inside the corresponding band's
usable response room once the original backstep and rate test hold.
Source: `03-separation.tex:93–109,132–147`; `04-calculus.tex:839–869`. -/
theorem response_own_fringe_fromBackstep (response : FlagPacketResponse tests seed)
    (i : ι) (sign : Bool) (band : Fin m) (z : ℂ)
    (fringe : z ∈ ((tests.test i).geometry.room sign band).fringe)
    (keptJoins : ∀ j : Fin m, j.val + 1 = band.val → j ∈ R.retainedJoins)
    (anchor : (tests.test i).workingAnchor - R.backstep ≤ z.re)
    (far : response.threshold.Ready (tests.test i).path z.re) :
    z ∈ ((response.family.test i).geometry.room sign band).belowSide := by
  let G := (tests.test i).geometry
  have starts : G.commonStart < z.re := (G.common_start sign band) ▸ fringe.1.1
  have start (j : Fin m) : (G.room sign j).start < z.re :=
    (G.common_start sign j).symm ▸ starts
  have positive : 0 < signedHeight sign z := by
    obtain ⟨good, width⟩ := (G.room sign band).collar_small z.re (start band)
    linarith [fringe.2.1]
  apply response_belowSide_fromBackstep response i sign band z
    ((G.room sign band).fringe_subset_belowSide fringe) positive _ keptJoins anchor far
  intro later
  let prev : Fin m := ⟨band.val - 1, by omega⟩
  have next : prev.val + 1 < m := by dsimp [prev]; omega
  have index : (⟨prev.val + 1, next⟩ : Fin m) = band := by
    apply Fin.ext
    change band.val - 1 + 1 = band.val
    omega
  have between := G.contours_nested sign prev next z.re starts
  rw [index] at between
  have order := ((G.room sign prev).ordered z.re (start prev)).2.1
  have collar := (G.room sign prev).collar_positive z.re (start prev)
  have side := (G.room sign prev).side_positive z.re (start prev)
  change (G.room sign prev).good z.re ≤ signedHeight sign z
  linarith [fringe.2.1]

/-- Above the retained good contour and below the same side, the next
room covers the owning target of the original response.
Source: `03-separation.tex:106–112,159–172`; `04-calculus.tex:839–869`. -/
theorem response_next_fringe_aboveGood_fromBackstep (response : FlagPacketResponse tests seed)
    (i : ι) (sign : Bool) (band : Fin m) (next : band.val + 1 < m) (z : ℂ)
    (fringe : z ∈ ((tests.test i).geometry.room sign band).fringe)
    (above : ((tests.test i).geometry.room sign band).good z.re ≤ signedHeight sign z)
    (keptJoin : band ∈ R.retainedJoins)
    (anchor : (tests.test i).workingAnchor - R.backstep ≤ z.re)
    (far : response.threshold.Ready (tests.test i).path z.re) :
    z ∈ ((response.family.test i).geometry.room sign ⟨band.val + 1, next⟩).belowSide := by
  let G := (tests.test i).geometry
  let successor : Fin m := ⟨band.val + 1, next⟩
  have starts : G.commonStart < z.re := (G.common_start sign band) ▸ fringe.1.1
  have start (j : Fin m) : (G.room sign j).start < z.re :=
    (G.common_start sign j).symm ▸ starts
  have ordered := ((G.room sign successor).ordered z.re (start successor)).2.1
  have nested := G.contours_nested sign band next z.re starts
  have collar := (G.room sign successor).collar_positive z.re (start successor)
  have side (j : Fin m) := (G.room sign j).side_positive z.re (start j)
  have below : z ∈ (G.room sign successor).belowSide :=
    ⟨G.fringe_overlap sign band next fringe, by linarith [fringe.2.2, side band, side successor]⟩
  have positive : 0 < signedHeight sign z :=
    ((G.room sign band).collar_small z.re (start band)).1.trans_le above
  have keptJoins : ∀ j : Fin m, j.val + 1 = successor.val → j ∈ R.retainedJoins := by
    intro j hj
    have hj' : j.val + 1 = band.val + 1 := hj
    have same : j = band := Fin.ext (by omega)
    exact same ▸ keptJoin
  apply response_belowSide_fromBackstep response i sign successor z below positive _ keptJoins anchor far
  intro h
  have pred : (⟨successor.val - 1, by omega⟩ : Fin m) = band := by
    apply Fin.ext
    exact Nat.add_sub_cancel band.val 1
  rw [pred]
  exact above

#print axioms response_own_fringe_fromBackstep
#print axioms response_next_fringe_aboveGood_fromBackstep

end Hilbert16.CleanRoom
