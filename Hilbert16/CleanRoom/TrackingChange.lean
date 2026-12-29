import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.FreeInputs
/-! # Tracking through changes of the reference sequence

The free displacements of two successive tracking sequences add.
Consequently corrections tending to zero can be made or undone on the
reference sequence without moving the evaluation points. For ordinary
changes, the input map preserves tracking in the reverse direction.
Source: `05-elimination.tex:138–155,254–262,387–400,425–435`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {n k : ℕ} {a t y : ℕ → Space (n + k)} {b : Space n} {s u : ℕ → ℕ}

theorem Tracks.trans (h : Tracks a b t s) (g : Tracks t b y u) :
    Tracks a b y (s ∘ u) := by
  refine ⟨h.1.comp g.1, g.2.1, fun ε hε => ?_⟩
  filter_upwards [g.2.2 _ (half_pos hε), g.1.eventually (h.2.2 _ (half_pos hε))] with i hy ht j
  exact lt_of_le_of_lt (abs_sub_le _ (t (u i) (Fin.natAdd n j)) _)
    ((add_lt_add (hy j) (ht j)).trans_eq (add_halves ε))

end Hilbert16.CleanRoom
