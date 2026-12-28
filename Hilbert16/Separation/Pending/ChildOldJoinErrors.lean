import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.ChildOldJoinErrors
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.FamilyCoupling
import Hilbert16.Separation.Pending.ChildRequestExtension
import Hilbert16.Separation.Pending.CoupledPieceSmooth
import Hilbert16.Separation.Pending.ReadyFilterAtTop
import Hilbert16.Separation.Pending.StatePacket
import Hilbert16.Separation.UniformFamilies
/-!
# The old join errors of a child coupling

At an old join `j < p` the adjacent pieces of the child coupling on the later
state differ by `O(exp (−c · joinCost j))`: the old join error of the parent
coupling holds on the later state (same path, same lifts, backgrounds agreeing to
Taylor order two), and the extra normalization factors by `a` of the two adjacent
bands differ by the background join.
Source: 03-separation.tex:270–294, 1065–1111.
-/

noncomputable section

namespace Hilbert16.Separation

open Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

/-- The selected predecessor and successor read their common collars
on the retained piece domains, with the same finite comparison threshold.
Source: 03-separation.tex:91–147,270–294,1065–1136. -/
theorem child_old_join_errors {p : Fin m} {ell : Space m} (G : SelectedCoupledPrefix V p ell)
    (a ε : ℝ) (hε : 0 < ε) (hp : p.val + 1 < m) :
    ∃ H₀ : RateThreshold m, familyGate (V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).family H₀ ∧
      ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ H : RateThreshold m, ThresholdAbove (V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).family H H₀ →
      ∀ (sign : Bool) (piece : ∀ j : Fin m, j ≤ ⟨p.val + 1, hp⟩ → FormulaEvaluation
          ((V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).evaluation ())
          (coupledFormula sign j ⟨p.val + 1, hp⟩ (Function.update ell p a))
          ((((V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).family.test ()).geometry.room sign j).domain ∩
            ((V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).evaluation ()).domain sign
              ⟨j.castSucc, prefixCoefficients (Function.update ell p a) j⟩))
        (j : Fin m) (hj : j < p) (z : ℂ),
        z ∈ (((V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).family.test ()).geometry.room sign j).collar →
        H.Ready ((V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).family.test ()).path z.re →
        ‖(piece j (by change j.val ≤ p.val + 1; have := hj; change j.val < p.val at this; omega)).jet [] z -
          (piece ⟨j.val + 1, by omega⟩ (by change j.val + 1 ≤ p.val + 1; have := hj; change j.val < p.val at this; omega)).jet [] z‖ ≤
          K * Real.exp (-c * ((V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).family.test ()).path.joinCost j z.re) :=
  Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.child_old_join_errors G a ε hε hp

end Hilbert16.Separation
