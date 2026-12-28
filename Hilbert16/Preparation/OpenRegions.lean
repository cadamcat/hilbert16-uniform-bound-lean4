import Mathlib.Topology.Constructions
import Hilbert16.Preparation.Statements
/-!
# Open cylindrical regions

Open scalar conditions on the difference between a final coordinate
and a continuous boundary function define open regions over an open base.
-/

namespace Hilbert16.Preparation

open Set

/-- An open scalar condition relative to a continuous boundary gives an open region. -/
theorem ContinuousOn.isOpen_last_sub_preimage {n : ℕ}
    {B : Set (Space n)} {f : Space n → ℝ} {t : Set ℝ}
    (hf : ContinuousOn f B) (hB : IsOpen B) (ht : IsOpen t) :
    IsOpen {z : Space (n + 1) |
      Fin.init z ∈ B ∧ z (Fin.last n) - f (Fin.init z) ∈ t} := by
  have hi : Continuous (Fin.init : Space (n + 1) → Space n) :=
    (continuous_id : Continuous (fun z : Space (n + 1) => z)).finInit
  let D : Set (Space (n + 1)) := Fin.init ⁻¹' B
  have hD : IsOpen D := hB.preimage hi
  have hc : ContinuousOn (fun z : Space (n + 1) =>
      z (Fin.last n) - f (Fin.init z)) D :=
    (continuous_apply (Fin.last n)).continuousOn.sub
      (hf.comp hi.continuousOn (fun _ hz => hz))
  change IsOpen (D ∩
    (fun z : Space (n + 1) => z (Fin.last n) - f (Fin.init z)) ⁻¹' t)
  exact hc.isOpen_inter_preimage hD ht

end Hilbert16.Preparation
