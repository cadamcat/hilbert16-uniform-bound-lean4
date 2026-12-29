import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.CleanRoom.Calculus.PositiveJointSmall
import Hilbert16.CleanRoom.Calculus.PositiveReadAssembly
import Hilbert16.CleanRoom.Calculus.PositiveJointCases
/-! # The joint source of the bounds from the joint premises

Along a sequence of inside points of band `j`, the joint transport gives one subsequence and certified families of the
data of all words up to the bound of the request on the same tests; the tests of the read word carry the points. The
terminal families along them at the leaves of band `j` (a special leaf and prefixed leaves, finitely many) are
asked at half the members' angle at band `j`; their smallest angle at band `j - 1` fixes the angle asked of the leaves
of band `j - 1`, a quarter of it and half the members'. Their angles fix the bound of the side cosines, and one tail
passes all tails of the leaves and the small errors and side cosines. Along a further subsequence the points lie above
the good contour plus collar of band `j - 1` of every next test of the first set (case A, band `j` read) or at every
member at or below it for one leaf (case B, the fringe and band `j - 1` read). At the first band only case A arises
(`CoreConfiguration.jointSource_general`). With the zero leaf of the word this is the joint source of the bounds
(`CoreConfiguration.jointBoundSource_of_premises`), with the leaf of exponent `1` at the node of the earliest free
index and the prefixed leaves of the node the joint source after a free derivative
(`CoreConfiguration.jointFreeSource_of_premises`). Source: `03-separation.tex:78–112,1128–1147,1211–1299,1335–1427`;
`04-calculus.tex:494–537`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b} {hm : 0 < m} {Lf Lc : ℝ}

/-- A point of the usable band of a member of a response lies at most at the side of that band of the member of the
tests: the room of the response lies in the member's, past both starts, with the same side.
Source: `03-separation.tex:115–117`; `04-calculus.tex:93–122`. -/
theorem FlagPacketResponse.height_le_member_side {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)} (O : FlagPacketResponse A seed)
    {i : ι} {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ usablePacketBand (O.family.test i) sign j) :
    signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re := by
  have hA := O.domain_subset i sign j hz.1
  rw [← (O.contours i sign j z.re hz.1.1 hA.1).2]
  exact hz.2

end Hilbert16.CleanRoom
