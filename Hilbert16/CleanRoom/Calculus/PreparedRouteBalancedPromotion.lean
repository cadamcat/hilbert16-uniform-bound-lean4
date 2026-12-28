import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteBalancedFloor
import Hilbert16.CleanRoom.Calculus.PreparedRoutePromotionRoot
import Hilbert16.CleanRoom.Calculus.PreparedRoutePromotionRootRead
import Hilbert16.CleanRoom.Calculus.PreparedRouteSignedFloor
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.SelectedFloor
import Hilbert16.CleanRoom.Tools.ResidualGraphTrace
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.Retest.PrefixSupport
/-! # The single degree of a signed promotion at the root -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

/-- Taking an earlier subsequence changes the reference clock and keeps
the residual rows. Source: `05-elimination.tex:233–239`. -/
def PreparedResidualChain.overOriginal {O : OrdinaryFlag F n} {s : ℕ → ℕ} {strict : StrictMono s}
    {S : FlagSaturation (restrictFlag O s strict)} {ν : Space S.scaleCount} {c : ℝ} {r : Space S.ordinaryCount}
    (chain : PreparedResidualChain S ν c r) :
    PreparedResidualChain (FloorPlan.overOriginal S) ν c r :=
  ⟨chain.last, chain.ordinary, chain.graph, chain.terminal, chain.ordinaryFresh, chain.scalar, chain.row⟩

/-- The selected signed width and its normalized residual chain use
one root-eligible extension with exactly one additional independent
coordinate and one composite clock. Source:
`02-flags.tex:94–130,159–188`; `05-elimination.tex:103–118,233–239`. -/
theorem prepared_chain_root_promotion_exists (index : ℕ → ℕ) (grows : StrictMono index)
    (v : ℕ → ℝ) (zero : Tendsto v atTop (𝓝 0)) (ne : ∀ᶠ a in atTop, v a ≠ 0) :
    ∃ R : PreparedRootPromotion (P := P) (A := A) index v,
      R.extension.ordinaryCount + R.extension.freeCount = n + k + 1 ∧
      Nonempty (PreparedResidualChain R.extension R.exponent R.constant R.remainder) := by
  obtain ⟨sign, s, strict, width, reads⟩ := prepared_signed_width v zero ne
  let O := packetOrdinaryFlag P.core A
  let J := restrictFlag O (index ∘ s) (grows.comp strict)
  obtain ⟨S, free, ν, c, r, eligible, balance, positive, exactWidth, ⟨chain⟩⟩ :=
    prepared_chain_floor J width (A.flag_saturated.reindex (index ∘ s) (grows.comp strict))
  let extended : FlagSaturation O := FloorPlan.overOriginal S
  refine ⟨⟨extended, free, eligible, sign, s ∘ S.subsequence, strict.comp S.strictMono,
    rfl, ν, positive, c, r, ?_⟩, balance, ⟨chain.overOriginal⟩⟩
  exact fun a => (reads (S.subsequence a)).trans (congrArg (lateralSign sign * ·) (exactWidth a))

/-- The numerical root promotion with its exact dimension balance.
Source: `05-elimination.tex:103–118,233–239`. -/
theorem prepared_balanced_root_promotion_exists (index : ℕ → ℕ) (grows : StrictMono index)
    (v : ℕ → ℝ) (zero : Tendsto v atTop (𝓝 0)) (ne : ∀ᶠ a in atTop, v a ≠ 0) :
    ∃ R : PreparedRootPromotion (P := P) (A := A) index v,
      R.extension.ordinaryCount + R.extension.freeCount = n + k + 1 := by
  obtain ⟨R, balance, _⟩ := prepared_chain_root_promotion_exists (P := P) (A := A) index grows v zero ne
  exact ⟨R, balance⟩

variable {index : ℕ → ℕ} {v : ℕ → ℝ} (R : PreparedRootPromotion (P := P) (A := A) index v)

/-- The single replacement is either one bounded ordinary residual or
one restored free scale. Every old ordinary and free coordinate is
retained before solving the physical transverse equation.
Source: `05-elimination.tex:103–118,138–155`. -/
theorem PreparedRootPromotion.replacement_degree
    (balance : R.extension.ordinaryCount + R.extension.freeCount = n + k + 1) :
    (R.extension.ordinaryCount = n + 1 ∧ R.extension.freeCount = k) ∨
    (R.extension.ordinaryCount = n ∧ R.extension.freeCount = k + 1) := by
  have ordinary : n ≤ R.extension.ordinaryCount := by
    simpa using Fintype.card_le_of_injective R.extension.retainedOrdinary R.extension.retainedOrdinary.injective
  have free : k ≤ R.extension.freeCount := by
    simpa using Fintype.card_le_of_injective R.free R.free.injective
  omega

#print axioms prepared_chain_root_promotion_exists
#print axioms prepared_balanced_root_promotion_exists
#print axioms PreparedRootPromotion.replacement_degree

end Hilbert16.CleanRoom.Route
