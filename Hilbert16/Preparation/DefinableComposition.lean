import Hilbert16.Preparation.DefinableCoordinates
import Hilbert16.Preparation.DefinableFunctions
import Hilbert16.Preparation.DefinablePreimages
import Hilbert16.Preparation.Statements
/-!
# Composition of definable scalar functions

Pulling back a scalar graph along a definable vector map preserves its
specified source domain. The image condition on that domain ensures
that the outer function is evaluated within its definability domain.
-/

namespace Hilbert16.Preparation

open Set

/-- Composition with a map having definable coordinates preserves scalar definability. -/
theorem GloballySubanalyticOn.comp {n m : ℕ}
    {B : Set (Space n)} {D : Set (Space m)} {g : Space m → ℝ}
    (hg : GloballySubanalyticOn D g) (hB : GloballySubanalytic B)
    (F : Space n → Space m)
    (hF : ∀ j, GloballySubanalyticOn B (fun x => F x j))
    (hFD : MapsTo F B D) : GloballySubanalyticOn B (fun x => g (F x)) := by
  let Bplus : Set (Space (n + 1)) := {z | Fin.init z ∈ B}
  have hBplus : GloballySubanalytic Bplus := hB.coordinatePreimage Fin.castSucc
  let G : Space (n + 1) → Space (m + 1) :=
    fun z => Fin.snoc (F (Fin.init z)) (z (Fin.last n))
  have hG (k : Fin (m + 1)) : GloballySubanalyticOn Bplus (fun z => G z k) := by
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simpa only [G, Fin.snoc_last] using
        GloballySubanalyticOn.coordinate hBplus (Fin.last n)
    · simpa only [Bplus, G, Fin.snoc_castSucc, Fin.init_def] using
        (hF j).coordinatePreimage Fin.castSucc
  have hpre := GloballySubanalytic.preimage_of_coordinatewise hg hBplus G hG
  unfold GloballySubanalyticOn
  convert hpre using 1
  ext z
  simp only [Bplus, G, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
  constructor
  · rintro ⟨hz, hvalue⟩
    exact ⟨hz, hFD hz, hvalue⟩
  · rintro ⟨hz, _hD, hvalue⟩
    exact ⟨hz, hvalue⟩

end Hilbert16.Preparation
