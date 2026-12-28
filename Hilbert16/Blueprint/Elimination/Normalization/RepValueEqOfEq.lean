import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests

/-!
# `rep_value_eq_of_eq`

One declaration of `Hilbert16.Blueprint.Elimination.Normalization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}

end Elimination

namespace Packages

open Elimination

end Packages

namespace Elimination

open Set Filter
open scoped Topology

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}

theorem rep_value_eq_of_eq {Tag : Type} {d : ℕ}
    {g₁ g₂ : LiftedFunction Tag d} (hg : g₁ = g₂)
    {l₁ l₂ : Tag} (hl : l₁ = l₂) {x : ComplexSpace d}
    (r₁ : RepresentativeAt g₁ l₁ x) (r₂ : RepresentativeAt g₂ l₂ x) :
    r₁.value = r₂.value := by
  subst hg; subst hl
  exact g₁.overlap r₁.representative r₂.representative
    (r₁.same_lift.trans r₂.same_lift.symm) ⟨r₁.contains, r₂.contains⟩
