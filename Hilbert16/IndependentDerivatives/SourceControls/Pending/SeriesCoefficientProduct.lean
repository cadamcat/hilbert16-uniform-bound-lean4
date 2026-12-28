import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.ArithmeticBackstep
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.InstalledProductTransport
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.Pending.TailNormal
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.Tails
/-! # Source controls for coefficient operations in band series

Source: 03-separation.tex:174–204; 04-calculus.tex:245–313,356–402,403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}

/-- The relative estimates of these two specific coefficients
provide the two multiplier bounds. Source: 04-calculus.tex:407–429. -/
theorem coefficientProductControl {p : Fin m} {π π' : Space p.val}
    {x : CoefTail C D p π} {y : CoefTail C D p π'}
    (hx : CoefTailSourceControls x) (hy : CoefTailSourceControls y) :
    TailProductControl x.tail y.tail := by
  obtain ⟨_, _, h₁, _⟩ := hx
  obtain ⟨_, _, h₂, _⟩ := hy
  exact tailProductControl_of_origins h₁ h₂

/-- The actual coefficient product has a positive factor before any family. -/
theorem coefTailProduct_source_controls {p : Fin m} {π π' : Space p.val}
    (x : CoefTail C D p π) (y : CoefTail C D p π')
    (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l)
    (hx : CoefTailSourceControls x) (hy : CoefTailSourceControls y) :
    CoefTailSourceControls (x.mul y hπ hπ' (coefficientProductControl hx hy)) := by
  have ctl := coefficientProductControl hx hy
  rcases hx with ⟨theta₁, htheta₁, hx_trans, bx⟩
  rcases hy with ⟨theta₂, htheta₂, hy_trans, byStable⟩
  refine ⟨fun R =>
    min (theta₁ (factorRequest (normalTailCoreOf x.tail).atlas
        (normalTailCoreOf y.tail).atlas true R))
      (theta₂ (factorRequest (normalTailCoreOf x.tail).atlas
        (normalTailCoreOf y.tail).atlas false R)) / 2,
    fun R => div_pos (lt_min (htheta₁ _) (htheta₂ _)) (by norm_num),
    coefTailMul_factorTransport x y hπ hπ' theta₁ theta₂ hx_trans hy_trans,
    productTail_backstep x.tail y.tail hπ hπ' ctl bx byStable⟩

end Hilbert16.IndependentDerivatives
