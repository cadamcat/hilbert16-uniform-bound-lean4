import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveNegativeNormal
import Hilbert16.CleanRoom.Calculus.PositiveNegativeReduction
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The deleted children from their decay along subsequences

The normalized smallness of the deleted children is an eventual statement without constants, so it suffices that
every subsequence of configurations and points has a further subsequence along which the children decay against the
join cost with some constants, the join cost tending to infinity. A subsequence keeps the hypotheses: the angles are
below `1 / (q + 1)` at a later index, the points are ready at a later level, and the scale comparison is pointwise.
Source: `03-separation.tex:1335–1354`; `04-calculus.tex:504–534`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b}

/-- Angles below a bound are below every larger bound. -/
theorem CoreConfiguration.AnglesBelow.mono {c : CoreConfiguration D continuation room words} {x y : ℝ} (hxy : x ≤ y)
    (h : c.AnglesBelow x) : c.AnglesBelow y :=
  ⟨fun j hj => (h.1 j hj).trans hxy, fun j hj => (h.2 j hj).trans hxy⟩

/-- A forward target ready at a level is ready at every lower level. -/
theorem ForwardTarget.level_mono {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {q q' : ℝ} {i : ι} {z : ℂ} (h : q ≤ q') (target : ForwardTarget A (rateGapLevelThreshold m q') i z) :
    ForwardTarget A (rateGapLevelThreshold m q) i z :=
  ⟨target.1, target.2.1, rateGapLevelThreshold_ready_mono h target.2.2⟩

/-- The decay of the deleted children along subsequences (named premise): every sequence of configurations with their
angles below `1 / (q + 1)` and points ready at the level `q`, where the scale is at most twice the angle times the
join cost, has a subsequence along which the join cost tends to infinity and the jets of the deleted children along
the subwords are at most `K exp (-c₀ V)`. Source: `03-separation.tex:228–262,1065–1110`; `04-calculus.tex:504–534`. -/
def ChildDecaySubsequences (D : PacketData C) (continuation : RoomComplexPathSupply C D) (room : Set (ComplexSpace n))
    (words : PacketRequest m n k b) : Prop :=
  ∀ (c : ℕ → CoreConfiguration D continuation room words) (p : ∀ q, (c q).Point),
    (∀ q : ℕ, (c q).AnglesBelow (1 / ((q : ℝ) + 1))) →
    (∀ q : ℕ, ForwardTarget (c q).A (rateGapLevelThreshold m (q : ℝ)) (p q).i (p q).z) →
    (∀ q : ℕ, (c q).scaleAt (p q) ≤ 2 * (c q).epsAt (p q) * (c q).joinAt (p q)) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ K c₀ : ℝ, 0 < K ∧ 0 < c₀ ∧
      Tendsto (fun q => (c (ψ q)).joinAt (p (ψ q))) atTop atTop ∧
      ∀ᶠ q in atTop, ∀ a ∈ ((D.plan (c (ψ q)).Q).truncation (p (ψ q)).t (p (ψ q)).ht).terms, a < 0 →
        ∀ u : List (ComplexDerivativeSlot (n + k)), u.Sublist (p (ψ q)).word →
          ‖(((c (ψ q)).O.evaluation (p (ψ q)).i).raw (p (ψ q)).t.sign
            (PacketLabel.child (p (ψ q)).t.band (p (ψ q)).t.prefixValues a)).jet u (p (ψ q)).z‖ ≤
            K * Real.exp (-c₀ * (c (ψ q)).joinAt (p (ψ q)))

/-- Normalized deleted children along sequences from their decay along subsequences.
Source: `03-separation.tex:1335–1354`; `04-calculus.tex:504–534`. -/
theorem negativeChildSequences_of_subsequences (decay : ChildDecaySubsequences D continuation room words) :
    NegativeChildSequences D continuation room words := by
  intro c p angles targets scale
  refine eventually_of_further_subsequence (fun q => (c q).ChildrenNormalized (p q)) (fun φ hφ => ?_)
  have anglesφ : ∀ q : ℕ, (c (φ q)).AnglesBelow (1 / ((q : ℝ) + 1)) := fun q =>
    (angles (φ q)).mono (one_div_le_one_div_of_le (by positivity)
      (by have := hφ.id_le q; exact_mod_cast Nat.add_le_add_right this 1))
  have targetsφ : ∀ q : ℕ, ForwardTarget (c (φ q)).A (rateGapLevelThreshold m (q : ℝ))
      (p (φ q)).i (p (φ q)).z := fun q =>
    (targets (φ q)).level_mono (by exact_mod_cast hφ.id_le q)
  obtain ⟨ψ, hψ, K, c₀, hK, hc, far, small⟩ :=
    decay (fun q => c (φ q)) (fun q => p (φ q)) anglesφ targetsφ (fun q => scale (φ q))
  refine ⟨ψ, hψ, ?_⟩
  have anglesφψ : ∀ q : ℕ, (c (φ (ψ q))).AnglesBelow (1 / ((q : ℝ) + 1)) := fun q =>
    (anglesφ (ψ q)).mono (one_div_le_one_div_of_le (by positivity)
      (by have := hψ.id_le q; exact_mod_cast Nat.add_le_add_right this 1))
  exact eventually_normalized_of_decay (fun q => c (φ (ψ q))) (fun q => p (φ (ψ q))) anglesφψ
    (fun q => scale (φ (ψ q))) hK hc far small

#print axioms CoreConfiguration.AnglesBelow.mono
#print axioms ForwardTarget.level_mono
#print axioms negativeChildSequences_of_subsequences

end Hilbert16.CleanRoom
