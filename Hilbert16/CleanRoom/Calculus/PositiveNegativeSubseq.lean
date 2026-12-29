import Hilbert16.CleanRoom.Calculus.PositiveNegativeNormal
/-! # The deleted children from their decay along subsequences

The normalized smallness of the deleted children is an eventual statement without constants, so it suffices that
every subsequence of configurations and points has a further subsequence along which the children decay against the
join cost with some constants, the join cost tending to infinity. A subsequence keeps the hypotheses: the angles are
below `1 / (q + 1)` at a later index, the points are ready at a later level, and the scale comparison is pointwise.
Source: `03-separation.tex:1335–1354`; `04-calculus.tex:504–534`. -/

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

end Hilbert16.CleanRoom
