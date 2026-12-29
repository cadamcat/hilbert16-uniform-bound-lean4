import Hilbert16.CleanRoom.Calculus.PositiveReadCases
import Hilbert16.CleanRoom.Calculus.PositiveCertifiedInputs
import Hilbert16.CleanRoom.Calculus.PositiveReadFree
import Hilbert16.CleanRoom.Calculus.PositiveSubseqJoint
/-! # The bounds inside the contours from a joint source of placed leaves

Along a sequence of inside points of one side and band `j`, ready at the levels `q`, first a subsequence lies in the
member's fringe of the band before at every point or at none (`exists_subseq_cases`). Off that fringe (and at the first
band) the joint source can only read band `j`; on it, the growth exponents at both bands are fixed and the joint source
reads band `j` or the band before, carried over by the gap (`CoreConfiguration.exists_subseq_bounded_of_cases`). So a
joint source of placed leaves, with representatives and growth at usable target points and the gaps of the response,
gives the bounds inside the contours along sequences (`CoreConfiguration.insideBoundSequences_of_joint`).
Source: `03-separation.tex:1128–1209,1335–1354`; `04-calculus.tex:95–109,494–537,561–575`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.FlagContours Hilbert16.OwningSymbols
  Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b} {hm : 0 < m} {Lf Lc : ℝ}

/-- Along inside points ready at the levels `q`, the members' errors are eventually at most `1 / 10`, and the points
are eventually targets of every common threshold. -/
theorem CoreConfiguration.eventually_err_and_targets (c : CoreConfiguration D continuation room words)
    {far : RateThreshold m} {sign : Bool} {j : Fin m} (i : ℕ → c.ι) (z : ℕ → ℂ)
    (inside : ∀ q, InsidePoint c.O far (i q, sign, j) (z q))
    (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re) :
    (∀ᶠ q in atTop, (c.O.family.test (i q)).geometry.error.value (z q).re ≤ 1 / 10) ∧
    ∀ far' : RateThreshold m, CommonFar c.A far' →
      ∀ᶠ q in atTop, ForwardTarget c.A far' (i q) (z q) := by
  refine ⟨?_, fun far' common => ?_⟩
  · filter_upwards [c.eventually_side_parts one_pos i (fun q => (z q).re) ready] with q hq
    exact (hq (((c.O.family.test (i q)).geometry).commonStart_lt_of_mem_room (inside q).1.1)).1
  · filter_upwards [eventually_ready_of_levels (P := fun q => (c.A.test (i q)).path) (u := fun q => (z q).re) ready
      far' common] with q hq
    exact ⟨(inside q).2.2.1.1, (inside q).2.2.1.2.1, hq⟩

end Hilbert16.CleanRoom
