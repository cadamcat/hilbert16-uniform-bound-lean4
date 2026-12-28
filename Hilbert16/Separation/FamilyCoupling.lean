import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.Pending.StatePacket
import Hilbert16.Separation.StateSeams
import Hilbert16.Separation.UniformFamilies
/-!
# Family-level coupling data (region-local carriers, not frozen)

The family-level coupling of an ℕ-indexed controlled family is glued member by member exactly
as the coupling of one state (`coupledPacketOfSeams`), but its seams, join errors and sources
carry common constants. Every family-level estimate holds at the points ready for one gated
threshold of the family (`readyFilter`); the coupling's bounds are then raised to a gated
threshold above all of them, so the estimates hold at every ready point of the coupling.
This file has the definitions only:

* `ThresholdAbove A H H₀`: readiness for `H` implies readiness for `H₀` on every member;
* `PieceSourcesAt`, `SeamJoinSourceAt`: the source parts of one coupled packet
  (`PieceSources`, `SeamJoinSource` of Pending/StateSourceParts.lean) for an arbitrary test,
  evaluation and threshold instead of a path-supply state;
* `sourceWithin s c K`: precision and cost comparison at least `c`, prefactor at most `K`.

Source: 03-separation.tex:91–112,174–205,270–294,379–411,1336–1427.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Readiness for `H` implies readiness for `H₀` on every member of the family.
Source: 03-separation.tex:91–112. -/
def ThresholdAbove {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (H H₀ : RateThreshold m) : Prop :=
  ∀ i u, H.Ready (A.test i).path u → H₀.Ready (A.test i).path u

/-- A source with precision and cost comparison at least `c` and prefactor at most `K`. -/
def sourceWithin {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (s : PacketSource E sign j H) (c K : ℝ) : Prop :=
  c ≤ s.precision ∧ s.prefactor ≤ K ∧ c ≤ s.costLower

/-- Supported sources on band `j` whose sum is the derivative defect on the usable band,
for one test, evaluation and threshold (`PieceSources` without a path-supply state).
Source: 03-separation.tex:174–205. -/
structure PieceSourcesAt {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (H : RateThreshold m) (sign : Bool) (j : Fin m)
    (f : ℂ → ℂ) where
  count : ℕ
  source : Fin count → PacketSource E sign j H
  support : ∀ q, Function.support (source q).value ⊆ (T.geometry.room sign j).domain
  /-- Read the defect only where the actual piece is available.
  Source: 03-separation.tex:174–205,270–294 and 04-calculus.tex:46–77. -/
  exact : ∀ z ∈ T.admittedRegion H sign j .band,
    fderiv ℝ f z Complex.I - Complex.I * fderiv ℝ f z 1 = ∑ q, (source q).value z

/-- The join source of the collar of join `j` in the gluing by seams, for one test, evaluation
and threshold (`SeamJoinSource` without a path-supply state).
Source: 03-separation.tex:270–294,379–411. -/
structure SeamJoinSourceAt {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) {H : RateThreshold m} (sign : Bool) {p : Fin m}
    (σ : StateSeams T H p) (lower upper : ℂ → ℂ) (j : Fin m) (hj : j < p) where
  source : PacketSource E sign ⟨j.val + 1, by omega⟩ H
  mechanism : source.mechanism =
    .join j (show j < (⟨j.val + 1, by omega⟩ : Fin m) from Nat.lt_succ_self _)
  /-- The two jets contribute together on the admitted part of the collar.
  Source: 03-separation.tex:91–147,270–294. -/
  value_on_collar : ∀ z ∈ (T.geometry.room sign j).collar, T.InWindow H z.re →
    source.value z = (upper z - lower z) *
      (fderiv ℝ (σ.rule sign j hj).value z Complex.I -
        Complex.I * fderiv ℝ (σ.rule sign j hj).value z 1)

end Hilbert16.Separation
