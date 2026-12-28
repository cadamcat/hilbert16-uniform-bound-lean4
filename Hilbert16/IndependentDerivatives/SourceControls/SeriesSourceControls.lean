import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
/-! # Source controls for the actual coefficients of a band series

Source: 03-separation.tex:174–204; 04-calculus.tex:245–313,356–402,403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A positive request factor is fixed for the actual coefficient before any
controlled family. On a longer backward interval the underlying formula
retains its demands, domains and side estimate.
Source: 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:46–77,245–313,407–429. -/
def CoefTailSourceControls {C : PacketCore Tag F n b} {D : PacketData C}
    {p : Fin m} {π : Space p.val} (x : CoefTail C D p π) : Prop :=
  ∃ theta : PacketRequest m n k b → ℝ,
    (∀ R, 0 < theta R) ∧ TailFactorTransport x.tail theta ∧ TailBackstepStable x.tail

/-- Every actual coefficient has its own positive early request factor. The
factor function may depend on the coefficient, but never on a later family. -/
def TailSeriesSourceControls {C : PacketCore Tag F n b} {D : PacketData C}
    {i : Fin m} {hi : i.val + 1 < m} (s : TailSeries C D i hi) : Prop :=
  ∀ a : ℝ, CoefTailSourceControls (s.coef a)

/-- Each selected coefficient can use the backward interval of the original
family. Source: 03-separation.tex:1380–1392 and 04-calculus.tex:46–77,245–313. -/
theorem tailSeries_backstep {C : PacketCore Tag F n b} {D : PacketData C}
    {i : Fin m} {hi : i.val + 1 < m} {s : TailSeries C D i hi}
    (h : TailSeriesSourceControls s) (a : ℝ) : TailBackstepStable (s.coef a).tail :=
  (h a).choose_spec.2.2

end Hilbert16.IndependentDerivatives
