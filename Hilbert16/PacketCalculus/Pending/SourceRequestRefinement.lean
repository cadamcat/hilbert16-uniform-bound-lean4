import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.SourceRequirements
noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Set

/-- Finite source preparation retains all original demands.
Source: 04-calculus.tex:95–127,245–313.
Unfold Refines and polySourceRequest. Labels embed in the left union,
domain uses in the left append; every other field is unchanged, so use
reflexivity/subset reflexivity for the remaining eleven components. -/
theorem polySourceRequest_refines
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {s : ℕ}
    (A : PacketTuple C s) (p : PacketPolynomial s) (R : PacketRequest m n k b) :
    R.Refines (polySourceRequest A p R) := by
  refine ⟨Finset.subset_union_left, Subset.rfl, Subset.rfl, ?_,
    le_rfl, fun _ => le_rfl, fun _ h => List.mem_append_left _ h, Subset.rfl, le_rfl, le_rfl,
    le_rfl, Subset.rfl, Subset.rfl, fun _ h => h⟩
  intro u hu
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hu))

end Hilbert16.PacketCalculus
