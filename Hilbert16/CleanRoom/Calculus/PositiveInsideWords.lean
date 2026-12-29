import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveSideClear
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
/-! # The inside limits and bounds of the ordinary words from terminal supplies

The named premise of the inside part for every ordinary word, by the side point of the previous band: along every
sequence of inside points of one side and band of a response, ready at the levels `q`, a subsequence is carried by a
terminal family of a packet (the derivative packet of the word; the packet itself for the empty word) with a real
limit, anchored at the real parts of the points. At the points its selected tests have the same band logarithm as the
response at the band, the points in the room of the band of the narrowing, the narrowing at least twice as vertical at
the band, the point clear of the selected collar of the previous band and small errors. The
zero-prefix value of the band of the selected test differs from the jet of the word of the zero-prefix raw of the
response by an error which tends to zero, and the terminal coefficient at the ordinary value of the selected test is the
jet of the word of the exponent-zero germ.

From it the jets of the ordinary words of the zero-prefix raws converge to those of the exponent-zero germ along every
sequence of inside points ready at the levels `q`, and they are eventually bounded along every such sequence.
Source: `03-separation.tex:1148–1166,1288–1299,1335–1354,1409–1427`; `04-calculus.tex:494–502,561–575`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.FlagContours

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {seed : ∀ i, PacketFlagEvaluation C (A.test i)} {Lf Lc : ℝ}

/-- Some class of a sequence in a finite type occurs infinitely often. -/
theorem exists_frequently_class {κ : Type} [Finite κ] (cls : ℕ → κ) : ∃ c : κ, ∃ᶠ q in atTop, cls q = c := by
  by_contra h
  push Not at h
  have hall : ∀ᶠ q in atTop, ∀ c : κ, ¬ cls q = c := by
    rw [Filter.eventually_all]
    intro c
    exact h c
  obtain ⟨q, hq⟩ := hall.exists
  exact hq (cls q) rfl

end Hilbert16.CleanRoom
