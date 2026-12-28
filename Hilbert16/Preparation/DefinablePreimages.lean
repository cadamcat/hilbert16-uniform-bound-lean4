import Hilbert16.Preparation.DefinableCoordinates
import Hilbert16.Preparation.DefinableFunctions
import Hilbert16.Preparation.DefinableImages
import Hilbert16.Preparation.Statements
/-!
# Preimages under maps with definable coordinates

The joint graph of a map is the image of its domain under its graph map.
Intersecting that graph with a definable target condition and projecting
to the source gives a definable preimage within the original domain.
-/

namespace Hilbert16.Preparation

open Set

/-- A definable target condition has a definable preimage under a map with
definable scalar coordinates on its specified domain. -/
theorem GloballySubanalytic.preimage_of_coordinatewise {n m : ℕ}
    {B : Set (Space n)} {T : Set (Space m)}
    (hT : GloballySubanalytic T) (hB : GloballySubanalytic B)
    (F : Space n → Space m)
    (hF : ∀ j, GloballySubanalyticOn B (fun x => F x j)) :
    GloballySubanalytic {x | x ∈ B ∧ F x ∈ T} := by
  let H : Space n → Space (n + m) := fun x => Fin.append x (F x)
  have hH (k : Fin (n + m)) : GloballySubanalyticOn B (fun x => H x k) := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simpa only [H, Fin.append_left] using GloballySubanalyticOn.coordinate hB i
    · simpa only [H, Fin.append_right] using hF j
  let P : Set (Space (n + m)) := {w | (fun j => w (j.natAdd n)) ∈ T}
  have hP : GloballySubanalytic P := hT.coordinatePreimage (fun j => j.natAdd n)
  let R : Set (Space (n + m)) := (H '' B) ∩ P
  have hR : GloballySubanalytic R := (hB.image_of_coordinatewise H hH).inter hP
  let A : Space (n + m) → Space n := fun w i => w (i.castAdd m)
  have hA (i : Fin n) : GloballySubanalyticOn R (fun w => A w i) :=
    GloballySubanalyticOn.coordinate hR (i.castAdd m)
  have hAH (x : Space n) : A (H x) = x := by
    funext i
    simp only [A, H, Fin.append_left]
  have hPH (x : Space n) : H x ∈ P ↔ F x ∈ T := by
    change (fun j => (Fin.append x (F x)) (j.natAdd n)) ∈ T ↔ F x ∈ T
    simp only [Fin.append_right]
  convert hR.image_of_coordinatewise A hA using 1
  ext x
  constructor
  · rintro ⟨hx, hFx⟩
    exact ⟨H x, ⟨⟨x, hx, rfl⟩, (hPH x).mpr hFx⟩, hAH x⟩
  · rintro ⟨w, ⟨⟨u, hu, huW⟩, hwP⟩, hwx⟩
    have hux : u = x := (hAH u).symm.trans ((congrArg A huW).trans hwx)
    have huT : F u ∈ T := (hPH u).mp (huW.symm ▸ hwP)
    rcases hux with rfl
    exact ⟨hu, huT⟩

end Hilbert16.Preparation
