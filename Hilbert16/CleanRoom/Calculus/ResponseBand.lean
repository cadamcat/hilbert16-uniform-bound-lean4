import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Usable bands retained by a planned packet response -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {tests : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (tests.test i)}

/-- The selected response preserves its own-band sample at positive
height. At a proper band the sample is taken above the lower joining
contour. The forward threshold precedes every sample.
Source: `03-separation.tex:93–109,132–147`; `04-calculus.tex:839–869`. -/
theorem response_belowSide_fromBackstep (response : FlagPacketResponse tests seed)
    (i : ι) (sign : Bool) (band : Fin m) (z : ℂ)
    (original : z ∈ ((tests.test i).geometry.room sign band).belowSide)
    (positive : 0 < signedHeight sign z)
    (entering : ∀ h : 0 < band.val,
      ((tests.test i).geometry.room sign ⟨band.val - 1, by omega⟩).good z.re ≤ signedHeight sign z)
    (retained : ∀ j : Fin m, j.val + 1 = band.val → j ∈ R.retainedJoins)
    (anchor : (tests.test i).workingAnchor - R.backstep ≤ z.re)
    (far : response.threshold.Ready (tests.test i).path z.re) :
    z ∈ ((response.family.test i).geometry.room sign band).belowSide := by
  let T := (tests.test i).geometry
  let G := (response.family.test i).geometry
  have ray := response.full_forward_ray i z.re
    ((tests.test i).cut_lt_re_of_mem_room original.1) far sign
  have startOld : T.commonStart < z.re := (T.common_start sign band) ▸ original.1.1
  have startNew : G.commonStart < z.re := (G.common_start sign C.firstBand) ▸ ray.1
  have start (j : Fin m) : (G.room sign j).start < z.re := (G.common_start sign j).symm ▸ startNew
  have contours (j : Fin m) := response.contours i sign j z.re (start j)
    ((T.common_start sign j).symm ▸ startOld)
  have below : signedHeight sign z ≤ (G.room sign band).side z.re := by
    rw [(contours band).2]
    exact original.2
  refine ⟨⟨start band, ?_, ?_⟩, below⟩
  · by_cases first : band.val = 0
    · have real := (G.root_ray band first sign z.re (start band)).2.1
      have zero : signedHeight sign (z.re : ℂ) = 0 := by simp [signedHeight]
      rw [zero] at real
      exact real.trans positive
    · have later : 0 < band.val := Nat.pos_of_ne_zero first
      rw [G.entering_boundary sign band later z.re startNew]
      have matchGood := (contours (⟨band.val - 1, by omega⟩ : Fin m)).1.2
        (retained _ (show band.val - 1 + 1 = band.val by omega))
      have collar := (G.room sign ⟨band.val - 1, by omega⟩).collar_positive z.re (start _)
      linarith [entering later]
  · have width := (G.room sign band).side_positive z.re (start band)
    have order := ((G.room sign band).ordered z.re (start band)).2.2
    linarith

/-- The preserved response band for the forward window after the original anchor.
Source: `03-separation.tex:93–109,132–147`; `04-calculus.tex:839–869`. -/
theorem response_belowSide (response : FlagPacketResponse tests seed)
    (i : ι) (sign : Bool) (band : Fin m) (z : ℂ)
    (original : z ∈ ((tests.test i).geometry.room sign band).belowSide)
    (positive : 0 < signedHeight sign z)
    (entering : ∀ h : 0 < band.val,
      ((tests.test i).geometry.room sign ⟨band.val - 1, by omega⟩).good z.re ≤ signedHeight sign z)
    (retained : ∀ j : Fin m, j.val + 1 = band.val → j ∈ R.retainedJoins)
    (anchor : (tests.test i).workingAnchor ≤ z.re)
    (far : response.threshold.Ready (tests.test i).path z.re) :
    z ∈ ((response.family.test i).geometry.room sign band).belowSide :=
  response_belowSide_fromBackstep response i sign band z original positive entering retained
    ((sub_le_self _ R.backstep_nonnegative).trans anchor) far

#print axioms response_belowSide_fromBackstep
#print axioms response_belowSide

end Hilbert16.CleanRoom
