import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.Pending.RequestUnderPrefix
import Hilbert16.OwningSymbols.PrefixLabels
/-! # The common prefix of a selected child request

Source: 03-separation.tex:132–147 and 04-calculus.tex:280–304.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint
open private transInChild from Hilbert16.OwningSymbols.Pending.BandTailCore

variable {m n k : ℕ} {b : Space n}

private theorem underPrefix_of_inChild {i : Fin m} {π : Space i.val} {a : ℝ} {α : PacketLabel m}
    (inside : InChild i π a α) : UnderPrefix i π α :=
  ⟨inside.choose.le, inside.choose_spec.1⟩

/-- All the listed items of a child selection have the parent's prefix. -/
theorem childReq_underPrefix (i : Fin m) (π : Space i.val) (a : ℝ) (R : PacketRequest m n k b) :
    RequestUnderPrefix i π (childReq i π a R) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro x asked
    exact underPrefix_of_inChild (Finset.mem_filter.mp asked).2
  · intro u asked
    have inside : u.backgroundNode = none ∧ InChild i π a u.label :=
      of_decide_eq_true (List.mem_filter.mp asked).2
    exact underPrefix_of_inChild inside.2
  · intro t asked
    have inside : transInChild i π a t := of_decide_eq_true (List.mem_filter.mp asked).2
    exact underPrefix_of_inChild inside

#print axioms childReq_underPrefix

end Hilbert16.OwningSymbols
