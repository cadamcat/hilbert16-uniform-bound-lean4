import Hilbert16.Blueprint.Controls
import Hilbert16.CleanRoom.Calculus.PositiveInsideWords
import Hilbert16.CleanRoom.Calculus.PositiveSideParts
import Hilbert16.CleanRoom.Calculus.PositiveDerivTransfer
import Hilbert16.CleanRoom.Calculus.PositiveFreeLeaf
/-! # The supplies of the inside points from the terminal families of the derivative packets

The named premises for the bounds and for the decay after a free derivative ask, at the inside points, a terminal
family of the derivative packet of the word with the clauses of the side point of the previous band, the band
logarithms and the identity of the raws. All clauses which compare with the response are read off from smaller ones.
The selected tests of the family have the lifts of the response and its inputs at the points, so the band logarithms
agree at common points of the rooms, and the zero-prefix raws of the derivative packet are the word jets of those of
the response up to the deleted terms at negative prefixes, which decay fast along the points (the asymptotic form of
the cleanup identity, from the premises of the decay along the points). The angles of the response are its common angles, so far out its error, its angles over the rates and
its side cosines are small, and the angle of the family at the previous band, at least a positive number fixed with
the configuration and at least `51 / 20` times the common angle, meets the clauses of the side point. What is left is
the source: one terminal family per sequence, anchored at the points, keeping the points in the narrowing's room,
with its window, its raw domains and small errors there, and with half the angle of the response at the band.
Source: `03-separation.tex:44–50,78–86,106–112,1128–1209,1288–1299,1335–1354,1409–1427`;
`04-calculus.tex:52–54,356–402,494–605`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.FlagContours
  Hilbert16.InversePackets.DatumEstimates
  Hilbert16.PackageProofs.FirstLeafProbeFamilies.CollarComparison.Goods

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b} {hm : 0 < m} {Lf Lc : ℝ}

/-- The clauses of the source at one point `z` of band `j`, for a terminal isolation of a packet with the same tags and
a member of the response with its evaluation: the point in the narrowing's room of the band with small errors there,
half the angle of the member at the band, the lifts of the member, its input at the point and its rates there, the
terminal coupled domain of the narrowing in the window of the selected test, the point in the raw domain of the band
of the selected test at a prefix `μ` (zero for the zero leaf), and, after the first band, the point clear of the
collar of the selected test at the previous band. -/
def SourcePointClauses {R : PacketRequest m n k b} (O : PacketTest F n b R) (EO : PacketEvaluation C O)
    {C' : PacketCore Tag F n b} {D' : PacketData C'} {V : PacketPathSupply C' D'} {p : Fin m} {ell : Space m}
    {G : SelectedCoupledPrefix V p ell} {a : ℝ} {last : p.val + 1 = m} {e : EarlierTerminalZero G a}
    (I : TerminalIsolation G a last e) (sign : Bool) (j : Fin m) (z : ℂ) (μ : Space j.val) : Prop :=
  z ∈ (I.narrowing.geometry.room sign j).domain ∧
  2 * I.narrowing.geometry.epsilon j ≤ O.geometry.epsilon j ∧
  I.narrowing.geometry.error.value z.re ≤ 1 / 10 ∧
  I.next.test.input z = O.input z ∧
  (∀ l : Fin m, I.next.test.path.rate l z.re = O.path.rate l z.re) ∧
  (I.next.evaluation ()).lift = EO.lift ∧
  (∀ v ∈ terminalCoupledDomain I.narrowing.geometry sign p,
    I.next.test.InWindow I.next.coupled.bounds.threshold v.re) ∧
  z ∈ (I.next.evaluation ()).domain sign ⟨j.castSucc, μ⟩ ∧
  ∀ h : 0 < j.val, z ∉ (I.next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collar

/-- A bound of the lengths of the derivative words of a request: the sum of their lengths. -/
def wordBound {m n k : ℕ} {b : Space n} (R : PacketRequest m n k b) : ℕ := R.derivatives.sum List.length

theorem length_le_wordBound {m n k : ℕ} {b : Space n} {R : PacketRequest m n k b}
    {w : List (ComplexDerivativeSlot (n + k))} (hw : w ∈ R.derivatives) : w.length ≤ wordBound R :=
  Finset.single_le_sum (f := List.length) (fun _ _ => Nat.zero_le _) hw

end Hilbert16.CleanRoom
