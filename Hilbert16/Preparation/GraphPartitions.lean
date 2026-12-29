import Hilbert16.Preparation.RootCells
/-!
# Cylindrical partitions by ordered analytic graphs

Ordered definable analytic graphs over a common analytic base cell form
a finite cylindrical partition of their union. This gives a degree bound
for partitions of simple polynomial roots in a compact scalar window.
-/

namespace Hilbert16.Preparation

open Filter Set
open scoped Topology

/-- Initial projections below the last coordinate depend only on the image of the base projection. -/
theorem initialCoordinates_image_of_init_image_eq {n m : ℕ}
    {C : Set (Space (n + 1))} {B : Set (Space n)}
    (hinit : (fun z : Space (n + 1) => (Fin.init z : Space n)) '' C = B)
    (hm : m ≤ n) (hm' : m ≤ n + 1) :
    initialCoordinates m hm' '' C = initialCoordinates m hm '' B := by
  have hfactor : (initialCoordinates m hm' : Space (n + 1) → Space m) =
      (initialCoordinates m hm : Space n → Space m) ∘
        (fun z : Space (n + 1) => (Fin.init z : Space n)) := by
    funext z j
    rfl
  rw [hfactor, Set.image_comp, hinit]

end Hilbert16.Preparation
