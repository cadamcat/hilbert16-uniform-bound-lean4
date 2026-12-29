import Hilbert16.Separation.Pending.UniformMemberTransportFar
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeOnTail
import Hilbert16.CleanRoom.Calculus.NumberMembersUpgrade
/-! # The donor of an earlier child along the retained tail

The donor is upgraded on its own sufficiently late family. On the
corresponding tail of the parent it provides the estimate of the same
evaluated coefficient, on its selected contour.
Source: `03-separation.tex:91–112,1065–1116,1211–1287,1335–1427`.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation Filter Set
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {ell : Space m}

namespace UniformPrefixTail

variable {P Q : UniformPrefixFamily D p ell} {N : ℕ}

end UniformPrefixTail

/-- The selected relative-gap estimate reads the global free rules also
used by the tube of a preceding free node. -/
theorem precedingFreeRules_of_follows {R : PacketRequest m n k b}
    {A : ControlledPacketTests F b R ℕ} (h : ∀ i, FollowsFreeRules (A.test i).path) :
    A.PrecedingFreeRules p := by
  intro i hp t eq
  exact (h i).exists_freeNodeRule t

private theorem clockValue_le_of_bound {H : RateThreshold m} {v : ℝ}
    (positive : 0 ≤ v) (cap : ClockValuesAtMost H v) : clockValue H ≤ v := by
  unfold clockValue
  have fold (l : List ℝ) (entries : ∀ a ∈ l, a ≤ v) : l.foldr max 0 ≤ v := by
    induction l with
    | nil => exact positive
    | cons a l ih =>
      exact max_le (entries a List.mem_cons_self) (ih (fun x hx => entries x (List.mem_cons_of_mem _ hx)))
  apply fold
  intro a mem
  obtain ⟨entry, h, rfl⟩ := List.mem_map.mp mem
  exact cap entry (List.mem_filter.mp h).1 (isClock_eq (List.mem_filter.mp h).2)

end Hilbert16.CleanRoom
