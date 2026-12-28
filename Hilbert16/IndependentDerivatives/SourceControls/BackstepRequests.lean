import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.LeafRoom
import Hilbert16.OwningSymbols.LeafRoomDemand
import Hilbert16.OwningSymbols.RequestUnion
import Hilbert16.OwningSymbols.SelectedLeafRoom
/-! # Backward intervals and finite request operations

Source: 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:46–77,245–313.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Update only the backward interval of a request.
Source: 03-separation.tex:1380–1392 and 04-calculus.tex:46–77. -/
def setBackstep (c : ℝ) (hc : 0 < c) (R : PacketRequest m n k b) : PacketRequest m n k b :=
  { R with backstep := c, backstep_positive := hc }

/-- Each summand is evaluated on the same interval.
Source: 03-separation.tex:91–112 and 04-calculus.tex:46–77,245–268. -/
theorem setBackstep_union (c : ℝ) (hc : 0 < c) (R L : PacketRequest m n k b) :
    unionReq (setBackstep c hc R) (setBackstep c hc L) = setBackstep c hc (unionReq R L) := by
  classical
  cases R
  cases L
  simp only [unionReq, setBackstep, max_self]

/-- The selected terminal coefficient domains and their cuts do not read
the backward interval. Source: 04-calculus.tex:46–77,157–158,280–313. -/
theorem setBackstep_leaf (c : ℝ) (hc : 0 < c) (Vs : List (PacketAtlas Tag F n b))
    (labels : Finset (Bool × PacketLabel m)) (R : PacketRequest m n k b) :
    leafRoomRequestSelected Vs labels (setBackstep c hc R) =
      setBackstep c hc (leafRoomRequestSelected Vs labels R) := by
  have hall : ∀ S : PacketRequest m n k b,
      leafRoomRequestAll Vs (setBackstep c hc S) = setBackstep c hc (leafRoomRequestAll Vs S) := by
    induction Vs with
    | nil => intro S; rfl
    | cons V Vs ih =>
      intro S
      change leafRoomRequest V (leafRoomRequestAll Vs (setBackstep c hc S)) =
        setBackstep c hc (leafRoomRequest V (leafRoomRequestAll Vs S))
      rw [ih]
      rfl
  have eq := congrArg PacketRequest.ordinary (hall { R with labels := labels })
  exact congrArg (fun O => (setBackstep c hc R).withRoom O) eq

end Hilbert16.IndependentDerivatives
