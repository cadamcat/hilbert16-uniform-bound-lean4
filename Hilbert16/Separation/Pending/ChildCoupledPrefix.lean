import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.ChildCollarChoice
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.Pending.ChildCollarChoiceNext
import Hilbert16.Separation.Pending.ChildEpsilon
import Hilbert16.Separation.Pending.ChildNextPrefix
import Hilbert16.Separation.Pending.ChildRequestExtension
/-!
# The coupling at the next level on the later state

The finite transition requests a later state on the same path with the collar
choice of `ChildCollarChoice`, multiplies the coupled function of the inner
bands by `exp (a Z_{p,j})` and switches on the new level-`p` collar to the
selected child. Old joins keep their parameters and good contours; every join
of the later state carries a fresh seam cutoff.
Source: 03-separation.tex:270–294,1065–1111.
-/

noncomputable section

namespace Hilbert16.Separation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

/-- The child coupling: the child request with a join-parameter ceiling below the
earlier children (`exists_child_epsilon`), its extension of the parent request, the collar
choice on its later state, and the coupled prefix at level `p + 1` there
(`exists_child_next_prefix`; its seam cutoffs need `horizontal_phase`).
The real-ray identity with the old coupling is the separate `child_real_identity`.
Source: 03-separation.tex:1080–1111. -/
theorem exists_child_coupled_prefix {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (a : ℝ) (earlier : EarlierChildrenUpgraded G a)
    (hp : p.val + 1 < m) :
    ∃ (R' : PacketRequest m n k b) (hr : LaterRequestExtension G.request R')
      (words : HeldDemandsKept G.request R')
      (next : SelectedCoupledPrefix V ⟨p.val + 1, hp⟩ (Function.update ell p a)),
      next.history = V.next G.history R' hr words ∧ ChildCollarChoice G a earlier next.history := by
  obtain ⟨ε, hε, hsmall⟩ := exists_child_epsilon G a earlier
  have hchoice := childCollarChoice_next G a earlier ε hε hp hsmall
  obtain ⟨next, hnext⟩ := exists_child_next_prefix G a earlier hp ε hε hchoice
  refine ⟨childRequest G a ε hε, childRequest_extension G a ε hε,
    childRequest_heldDemandsKept G a ε hε hp, next, hnext, ?_⟩
  rw [hnext]
  exact hchoice

end Hilbert16.Separation
