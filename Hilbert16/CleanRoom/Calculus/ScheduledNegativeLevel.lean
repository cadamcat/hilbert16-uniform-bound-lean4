import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveNegativeAfter
import Hilbert16.CleanRoom.Calculus.PositiveNegativeJoin
import Hilbert16.CleanRoom.Calculus.PositiveNegativeRate
import Hilbert16.CleanRoom.Calculus.PositiveNegativeReduction
import Hilbert16.CleanRoom.Calculus.PositiveNegativeSubseq
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The common threshold for the individual negative child jets

The subsequence estimate has a fixed exponent. Failure at successive
levels with increasing prefactors contradicts that estimate along
one subsequence. The resulting threshold precedes the choice of
normalization for each band.
Source: `03-separation.tex:1335–1354`, `04-calculus.tex:494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.CoreConfiguration

open Set Filter Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {S : RoomComplexPathSupply C D}
  {room : Set (ComplexSpace n)} {words : PacketRequest m n k b}

def ChildJetsAt (c : CoreConfiguration D S room words) (rate K : ℝ) (p : c.Point) : Prop :=
  ∀ a ∈ ((D.plan c.Q).truncation p.t p.ht).terms, a < 0 →
    ∀ u : List (ComplexDerivativeSlot (n + k)), u.Sublist p.word →
      ‖((c.O.evaluation p.i).raw p.t.sign (PacketLabel.child p.t.band p.t.prefixValues a)).jet u p.z‖ ≤
        K * Real.exp (-rate * c.joinAt p)

theorem exists_child_level (c : CoreConfiguration D S room words) {rate : ℝ} {selected : c.Point → Prop}
    (decay : c.ChildDecayAtOn rate selected) :
    ∃ q₀ : ℕ, ∀ p : c.Point, p.t.band.val + 1 < m → selected p →
      ForwardTarget c.A (rateGapLevelThreshold m (q₀ : ℝ)) p.i p.z →
      c.ChildJetsAt rate q₀ p := by
  by_contra h
  push Not at h
  choose p next select target bad using h
  obtain ⟨L, cost⟩ := c.exists_level_join
  let seq := fun q => p (q + L)
  have fwd (q : ℕ) : ForwardTarget c.A (rateGapLevelThreshold m (q : ℝ)) (seq q).i (seq q).z :=
    (target (q + L)).level_mono (by exact_mod_cast Nat.le_add_right q L)
  have large (q : ℕ) : (q : ℝ) ≤ c.joinAt (seq q) :=
    le_trans (by exact_mod_cast Nat.le_add_right q L) (cost (q + L) (Nat.le_add_left L q) _ (target (q + L)))
  obtain ⟨ψ, mono, K, _, read⟩ := decay seq (fun q => next _) (fun q => select _) fwd large
  obtain ⟨q, ok, enough⟩ := (read.and (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop K))).exists
  apply bad (ψ q + L)
  intro a mem neg u sub
  exact (ok a mem neg u sub).trans
    (mul_le_mul_of_nonneg_right (enough.trans (by exact_mod_cast (mono.id_le q).trans (Nat.le_add_right _ L)))
      (Real.exp_pos _).le)

#print axioms exists_child_level

end Hilbert16.CleanRoom.CoreConfiguration
