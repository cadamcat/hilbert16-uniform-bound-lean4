import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.RecursionOrder
/-! # The projected center, its clock and its numerical floor

The value used in the center call is the even sum in the
distinguished stored slot. Both the transverse coordinate and
the old floor are read at the corresponding original indices.
Source: `05-elimination.tex:710–748,818–877`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

def lower (source : RootCertificate P A) (d : ℕ) : Prop :=
  ∀ a < d, EliminationAssertion source a

def axis (X : Endpoint source) (i : Fin (X.d+1)) (r : ℕ)
    (Y : Endpoint source) (z : Fin Y.n) : Prop :=
  X.Earlier Y ∧ Y.n = X.n ∧ Y.NormalizedDirection i.val z r ∧
  z.val + 1 = Y.n ∧
  ∃ (nz : ¬ (X.slots i).core.tree.array.IsZero)
    (c : Space X.n) (L : Space X.n ≃L[ℝ] Space X.n),
      Y.instructions = X.instructions ++ [.absorb (X.division i nz),.affine X.b c L]

def derivativeValues (Y : Endpoint source) (z : Fin Y.n) (r : ℕ) : ℕ → ℝ :=
  let w := ((PacketFormula.deriv z)^[r-1]
    (PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k))
  Y.history.value w ∘ Y.anchors.point

/-- Select exactly the zero hits of the regular coordinate.
Source: `05-elimination.tex:710–726`. -/
def restrictible (X : Endpoint source) (i : Fin (X.d+1)) (r : ℕ) (mode : Mode) : Prop :=
  mode = .zeros ∧ Reached source fun Y =>
    ∃ z, axis X i r Y z ∧ ∃ᶠ a in atTop, derivativeValues Y z r a = 0

def projected (X : Endpoint source) (i : Fin (X.d+1)) (r : ℕ)
    (Z : Endpoint source) (j : Fin (Z.d+1)) (l : ℕ) (s : ℕ → ℕ) (w : ℕ → ℝ) : Prop :=
  Z.n < X.n ∧ StrictMono s ∧ (∀ a, Z.index a = X.index (s a)) ∧
  0 < l ∧ (∀ t, 1 ≤ t → t ≤ r → t ∣ l) ∧ Tendsto w atTop (𝓝 0) ∧
  Reached source fun Y => Reached source fun W => Reached source fun J =>
    ∃ (z : Fin Y.n) (j₀ : Fin (J.d+1)) (a : ℕ) (b : Space a) (u : Space 1)
      (start : Y.Earlier W) (step : W.Earlier J) (pick : J.Earlier Z),
      axis X i r Y z ∧ W.DerivativeCenter J i.val j₀ l ∧
      J.n = a ∧ Y.n = a + 1 ∧ j₀.val = Y.d + 1 ∧ j.val = j₀.val ∧
      W.instructions = Y.instructions ++
        [.absorb ((PacketFormula.base (Fin.last Y.d) :
          PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z r l (r-1))] ++
        Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last a))^[r-1]
          (PacketFormula.base (Fin.last Y.d).castSucc :
            PacketFormula (Y.d+2) (a+1) Y.m Y.k)) ∧
      J.instructions = W.instructions ++ [.restrict a] ∧
      (∃ tail : List Instruction, Z.instructions = J.instructions ++ tail ∧
        ∀ x ∈ tail, x = .select) ∧
      ∀ q, w q = derivativeValues Y z r
        (Y.indexAt W start (W.indexAt J step (J.indexAt Z pick q)))

def inherited (mode : Mode) (s : ℕ → ℕ) (θ : NumericalWidth) : Prop :=
  ∃ δ, (mode = .visible δ ∨ mode = .coarse δ) ∧ θ.value = δ.value ∘ s

def transverse (mode : Mode) (s : ℕ → ℕ) (w : ℕ → ℝ) (θ : NumericalWidth) : Prop :=
  (∀ a, θ.value a = |w a|) ∧
    (mode = .zeros ∨ ∃ (δ : NumericalWidth) (h : StrictMono s),
      (mode = .visible δ ∨ mode = .coarse δ) ∧ Visible (alongFloor δ s h) w)

def floorChoice (mode : Mode) (s : ℕ → ℕ) (w : ℕ → ℝ) (θ : NumericalWidth) : Prop :=
  transverse mode s w θ ∨ (inherited mode s θ ∧ FloorNegligible θ w)

end Hilbert16.CleanRoom.InductionCases
