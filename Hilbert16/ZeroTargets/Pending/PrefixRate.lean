import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.Isolation
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ZeroTargets.RoomRay
/-
Zero subtrees: prefix packet rates equal determination scales on the real ray.

Mathematical names only. Prefix-level analogue of
`packetRate_eq_detScale_on_ray`: at a zeroth-index piece the real ray is
interior, so the selected prefix packet rate is the prefix determination
scale there. Needed for the growth-to-rate link at the isolated child
prefix (the family-level identity does not apply to prefix packets).
-/
namespace Hilbert16.ZeroTargets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- Prefix packet rates are determination scales at real points of a zeroth piece.
Proof sketch:
- Copy `packetRate_eq_detScale_on_ray` (`RateIdentify.lean`), replacing
  `(A.test i)` by `H.test` and `(G.packet i sign)` by
  `(H.coupled.packet () sign)` throughout; `hj0p`, interior via
  `real_mem_piece_interior`, coupled-domain membership from room-domain plus
  positivity in both `if` branches (else-branch: derive `j0 = q` by
  antisymmetry), then `rate_piece`. -/
theorem prefixRate_eq_detScale_on_ray {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D}
    {q : Fin m} {mu : Space m} {H : SelectedCoupledPrefix V q mu}
    (sign : Bool) (j0 : Fin m) (h0 : j0.val = 0)
    {l : Fin m} (hl : q ≤ l) (u : ℝ)
    (hrd : (((u : ℝ)) : ℂ) ∈ ((H.test.geometry.room sign j0).domain)) :
    (H.coupled.packet () sign).rate l (((u : ℝ)) : ℂ)
      = ((H.test.geometry.determination sign j0).scale l (((u : ℝ)) : ℂ)) := by
  have hj0q : j0 ≤ q := by
    rw [Fin.le_def]
    have hpos := q.isLt
    omega
  have hint : (((u : ℝ)) : ℂ)
      ∈ coupledInterior H.test.geometry sign j0 q :=
    real_mem_piece_interior _ _ j0 h0 u hrd
  have hdom : (((u : ℝ)) : ℂ) ∈ coupledDomain H.test.geometry sign q := by
    refine ⟨j0, hj0q, hrd, ?_⟩
    have hstart : (H.test.geometry.room sign j0).start < u := hrd.1
    have hc := (H.test.geometry.room sign j0).collar_small u hstart
    have hcp := (H.test.geometry.room sign j0).collar_positive u hstart
    have hheight : signedHeight sign (((u : ℝ)) : ℂ) = 0 := by
      unfold signedHeight
      simp
    by_cases hlt : j0 < q
    · simp only [hlt, ite_true, Complex.ofReal_re]
      rw [hheight]
      linarith
    · simp only [hlt, ite_false, Complex.ofReal_re]
      have hord := (H.test.geometry.room sign j0).ordered u hstart
      have hs := (H.test.geometry.room sign j0).side_positive u hstart
      have hj0eq : j0 = q := le_antisymm hj0q (not_lt.mp hlt)
      rw [hj0eq] at hc hcp hord hs
      rw [hheight]
      linarith
  exact (H.coupled.packet () sign).rate_piece j0 hj0q l _ hl hint hdom

#print axioms prefixRate_eq_detScale_on_ray

end Hilbert16.ZeroTargets
