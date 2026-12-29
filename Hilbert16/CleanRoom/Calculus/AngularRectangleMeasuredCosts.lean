import Hilbert16.CleanRoom.Calculus.AngularMeasuredRectanglePayment
/-! # The common rectangle cost from the critical sources

A fixed precision-cost product is required for joins and for the
small-reference later-child cutoffs. The other cutoffs absorb the
chosen coefficient by increasing the far threshold. Their actual
precision and cost still pay the strip weight.
Source: 03-separation.tex:959–1053,1335–1389.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The coordinate cost at the proxy, measured in time at the preceding rate. -/
private def precedingProxyCost (B : CoupledProxyFamily G) (hp : 0 < p.val) (i : ι) (z : ℂ) : ℝ :=
  Real.exp (B.logarithm i (previousLevel p hp) z).re / (A.test i).path.rate (previousLevel p hp) z.re

end Hilbert16.CleanRoom
