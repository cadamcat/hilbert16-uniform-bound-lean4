import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Transition data of polynomial preparations

Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:245–285,291–313`. -/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- The polynomial expansion only changes the prefix and budget
of a transition. All factor entries are determined by that single
transition and remain on its band.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:245–285,291–313`. -/
theorem polySourceRequest_transitions (A : PacketTuple C s) (p : PacketPolynomial s)
    (L R : PacketRequest m n k b) :
    TransitionOrigins L.transitions R.transitions (polySourceRequest A p L).transitions
      (polySourceRequest A p R).transitions := by
  have leaf : TransitionOrigins L.transitions R.transitions
      (polySourceTransitions A p L) (polySourceTransitions A p R) := by
    unfold polySourceTransitions
    refine TransitionOrigins.flatMap _ ?_
    intro u t ht
    obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp ht
    split at hq
    · obtain rfl := List.mem_singleton.mp hq
      rfl
    all_goals exact (List.not_mem_nil hq).elim
  exact (TransitionOrigins.identity _ _).append leaf

end Hilbert16.PacketCalculus
