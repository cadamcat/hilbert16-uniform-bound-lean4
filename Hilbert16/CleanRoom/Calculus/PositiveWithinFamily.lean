import Hilbert16.CleanRoom.Calculus.CarriedOnInputs
import Hilbert16.CleanRoom.Calculus.PositiveRepliesAfter
/-! # One family of all members within the controls

For a set of controls `K` (`FamilyControls`) and a Taylor constant `c` with moduli `μ`, the single members within the
controls form one controlled family: its index is the set of single carried families within `K` whose Taylor controls
are within `c` and `μ`, with a seed whose lifts are the marks of the free logarithms. Its common constants are those of
the controls and its threshold is the one of a family within the controls, whose comparisons are those of the
controls. Every family within the controls is a reindexing of it, member by member. Its growth comes from the Taylor
remainder, the common bound and the buffer exponent (`RateFamily.exists_derivative_bound`).
Source: `03-separation.tex:36–54,91–101,191–204`; `04-calculus.tex:34–62,746–786`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.InversePackets.DatumEstimates
open Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Taylor control passes to every reindexing of a family. -/
def taylorControlReindex {R : PacketRequest m n k b} {ι κ : Type} {A : ControlledPacketTests F b R ι} {M : ℕ}
    (T : OrdinaryTaylorControl A M) (index : κ → ι) : OrdinaryTaylorControl (A.reindex index) M where
  constant := T.constant
  constant_positive := T.constant_positive
  smallJets := T.smallJets
  real_jet_bound i := T.real_jet_bound (index i)
  positive_jet_small L i := T.positive_jet_small L (index i)
  comparison i := T.comparison (index i)

section Family

variable {C : PacketCore Tag F n b} (D : PacketData C) (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag)
  (W : PacketRequest m n k b) {Q : PacketRequest m n k b} (fit : Q.Refines W)
  (K : FamilyControls m) (c : ℝ) (μ : ℝ → VanishingModulus)

variable {ι₀ : Type} (A₀ : ControlledPacketTests F b W ι₀) (h₀ : A₀.WithinControls K)
  (rates₀ : ∀ e ∈ A₀.threshold.comparisons, RateGapExpression e.1)

end Family

end Hilbert16.CleanRoom
