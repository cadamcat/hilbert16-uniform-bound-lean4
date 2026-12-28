import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CommonMultiplier
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryGrowth
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionTools
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RoomRestrict
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionPolynomial
import Hilbert16.Retest.PrefixSupport
/-! # The unit error for an inverted monomial

Multiply by the nonnegative monomial at the current stage to
compare the multiplier itself to the old factor divided by
the current factor. This uses exactly the same exponent of
accuracy as the comparison of the reciprocal expressions.
Source: `05-elimination.tex:264–281,283–317,451–462,508–526`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k pw order accuracy : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E : Endpoint source}
  {slice : ℕ → Set (Space (E.n + E.k))} {ρ : ℕ → ℝ}
  {f : PacketFormula (E.d + 1) E.n E.m E.k} {g : Space (E.n + E.k) → ℝ}

theorem Endpoint.grow_monomial (E : Endpoint source)
    (calculus : Packages.FormulaPacketClosure source)
    (ν : Space E.m) (nn : 0 ≤ exponentOfCoordinates E.m ν)
    (lim : Tendsto ρ atTop (𝓝 0)) (units : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    {slice : ℕ → Set (Space (E.n + E.k))}
    (room : RoomIn E.anchors.point ρ pw slice E.field.core.realDomain) (order : ℕ) :
    GrowIn E.anchors.point ρ pw slice order 0 (fun _ => monomialValue E.field ν) := by
  obtain ⟨ok, pos⟩ := E.nonnegative_packet calculus ν nn
  have cut := (E.history.packet_result (.monomial ν) (Option.some_get ok).symm).1
  have sub := RoomIn.of_restriction cut E.anchors room (units.mono fun _ h => ⟨h.1.le, h.2⟩)
  exact E.history.growIn_value (.monomial ν) ok pos order lim (units.mono fun _ h => h.1) slice sub

theorem NearIn.cancel_divisor (calculus : Packages.FormulaPacketClosure source)
    (ν : Space E.m) (nn : 0 ≤ exponentOfCoordinates E.m ν)
    (lim : Tendsto ρ atTop (𝓝 0)) (units : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (room : RoomIn E.anchors.point ρ pw slice E.field.core.realDomain)
    (near : NearIn E.anchors.point ρ pw slice order accuracy
      (fun _ => E.history.value (f.mul (.monomial (-ν)))) (fun _ => g)) :
    NearIn E.anchors.point ρ pw slice order accuracy (fun _ => E.history.value f)
      (fun _ x => g x / E.history.value (.monomial (-ν)) x) := by
  have grow := E.grow_monomial calculus ν nn lim units room order
  have mul := near.mul_shared grow (Nat.zero_le accuracy) (units.mono fun _ h => h.1)
  have read (x) : E.history.value (.monomial (-ν)) x = (monomialValue E.field ν x)⁻¹ := by
    change Real.exp (-(∑ j, (-ν) j * E.field.scale x j)) = _
    simp only [monomialValue, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_neg,
      Real.exp_neg, inv_inv]
  refine mul.congr ⟨1, one_pos, Eventually.of_forall fun _ _ _ => ?_⟩
    (units.mono fun _ h => h.1.le)
  constructor
  · exact Eventually.of_forall fun y => by
      change E.history.value f y * E.history.value (.monomial (-ν)) y * monomialValue E.field ν y = _
      rw [read, mul_assoc, inv_mul_cancel₀ (show monomialValue E.field ν y ≠ 0 from (Real.exp_pos _).ne'),
        mul_one]
  · exact Eventually.of_forall fun y => by
      change g y * monomialValue E.field ν y = g y / E.history.value (.monomial (-ν)) y
      rw [read, div_inv_eq_mul]

#print axioms Endpoint.grow_monomial
#print axioms NearIn.cancel_divisor

end Hilbert16.CleanRoom
