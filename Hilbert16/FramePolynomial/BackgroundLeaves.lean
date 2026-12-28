import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-!
# Terminal leaves of background source truncations

Source: 04-calculus.tex:46–49,101–109,141–158,288–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set
open Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore Tag F n b) (R : PacketRequest m n k b)

/-- The ordinary coefficient leaves of every canonical zero-prefix background truncation. -/
def frameBackgroundTerminalLeaves : List (Fin m × Bool × Space m) :=
  (List.finRange m).flatMap fun l : Fin m => [true, false].flatMap fun sign =>
    (List.finRange m).flatMap fun j : Fin m => R.transitions.flatMap fun t =>
      if hlast : j.val + 1 = m then
        (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms.toList.map
          fun a => (l, sign, castLeaf (PacketLabel.child j 0 a) (by simpa only [PacketLabel.child] using hlast))
      else []

/-- Every last-band canonical child is among the fixed ordinary leaves. -/
theorem frameBackgroundTerminalLeaves_mem
    (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
    (ht : t ∈ R.transitions) (hlast : j.val + 1 = m) (a : ℝ)
    (ha : a ∈ (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms) :
    (l, sign, castLeaf (PacketLabel.child j 0 a) hlast) ∈ frameBackgroundTerminalLeaves C R := by
  unfold frameBackgroundTerminalLeaves
  apply List.mem_flatMap.mpr
  refine ⟨l, List.mem_finRange l, List.mem_flatMap.mpr ?_⟩
  refine ⟨sign, by cases sign <;> simp, List.mem_flatMap.mpr ?_⟩
  refine ⟨j, List.mem_finRange j, List.mem_flatMap.mpr ⟨t, ht, ?_⟩⟩
  rw [dite_eq_left hlast]
  exact List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩

end Hilbert16.FramePolynomial
