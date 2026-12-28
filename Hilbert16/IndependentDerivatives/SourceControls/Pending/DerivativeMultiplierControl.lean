import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.TailSourceMultipliers
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.Pending.DerivativeContributions
import Hilbert16.IndependentDerivatives.SourceControls.Pending.MultiplierControl
import Hilbert16.IndependentDerivatives.SourceControls.SharedTailBounds
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.Pending.DerivOccurrences
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OutputEstimates
/-! # The factors multiplying a derivative source

Source: 03-separation.tex:91–112,174–205 and 04-calculus.tex:245–268,356–402,407–429.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R S W : PacketRequest m n k b}
  {V V' : PacketAtlas Tag F n b} {ι : Type}
  {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {L : ∀ i, TailEvalOn R V (E i)} {M : ∀ i, TailEvalOn S V' (E i)}
  {B : DifferentiatedPacketBounds A E}

/-- The two jets occur only in a live split of the requested mixed fiber
at this point, 04-calculus.tex:245–268,356–402. -/
def DerivativeJetAt (A : ControlledPacketTests F b W ι)
    (V : PacketAtlas Tag F n b) (U : Fin m → PacketAtlas Tag F n b)
    (p : Fin m) (π : Space p.val) (q : Fin m) (P : PacketRequest m n k b)
    (i : ι) (s : Bool) (j : Fin m) (a b' : Space j.val)
    (u v : List (ComplexDerivativeSlot (n+k))) (z : ℂ) : Prop :=
  ∃ (α : Space j.val) (w : List (ComplexDerivativeSlot (n+k))),
    (A.test i).MainDemandAt P s ⟨j.castSucc, α⟩ z ∧ w ∈ P.derivatives ∧
    q.val < j.val ∧ (a, b') ∈ mixedFiber V U p π q s j.castSucc α ∧
    UnderPrefix p π ⟨j.castSucc, a⟩ ∧ UnderPrefix q 0 ⟨j.castSucc, b'⟩ ∧
    (u, v) ∈ wordSplits w

/-- At each live mixed term one jet multiplies the other jet's defect.
Only these two multipliers use an estimate, 04-calculus.tex:356–402,407–429. -/
structure DerivativeMultiplierControl (U : Fin m → PacketAtlas Tag F n b)
    (p : Fin m) (π : Space p.val) (q : Fin m) (P : PacketRequest m n k b)
    (X : TailLabelBoundsOn R V A E B L) (Y : Blueprint.TailBoundsOn S V' A E B M) : Prop where
  /-- Evaluate the selected symbol with the packet's other factors.
  Source: 04-calculus.tex:356–402,407–429. -/
  pointwise : SymbolPointwiseBounds B Y
  /-- The right jet multiplies the left defect. Source: 04-calculus.tex:407–415. -/
  left : TailMultiplierControl X (derivativeSymbolLabels Y pointwise)
    (DerivativeJetAt A V U p π q P)
  /-- The left jet multiplies the right defect. Source: 04-calculus.tex:407–415. -/
  right : TailMultiplierControl (derivativeSymbolLabels Y pointwise) X
    (fun i s j a b' v u z => DerivativeJetAt A V U p π q P i s j b' a u v z)

/-- The selected origins supply both bounds on the actual intersection,
03-separation.tex:174–205 and 04-calculus.tex:407–429. -/
theorem derivativeMultiplierControl_of_origins (U : Fin m → PacketAtlas Tag F n b)
    (p : Fin m) (π : Space p.val) (q : Fin m) (P : PacketRequest m n k b)
    {X : TailLabelBoundsOn R V A E B L} {Y : Blueprint.TailBoundsOn S V' A E B M}
    {θ φ : ℝ} (hx : TailSourceFactorOutput B X θ) (hy : SharedTailSourceFactorOutput B Y φ) :
    DerivativeMultiplierControl U p π q P X Y :=
  ⟨hy.pointwise, hx.multiplier_control _ _, hy.derivativeLabels.multiplier_control _ _⟩

/-- The exponent weight only enlarges the additive logarithmic constant.
Source: 04-calculus.tex:245–268,356–402,407–415. -/
theorem derivative_weighted_bound {T : PacketTest F n b W} {E : PacketEvaluation C T}
    {s : Bool} {j : Fin m} {H : RateThreshold m} {a : PacketSource E s j H}
    {f : ℂ → ℂ} {c : ℂ} {keep K K' : ℝ}
    (h : SourceMultiplierBound a f keep K) (hc : logPlusNorm c + K ≤ K') :
    SourceMultiplierBound a (fun z => c * f z) keep K' := by
  intro z hz hr hn
  exact (logPlusNorm_mul_le _ _).trans (by linarith [h z hz hr hn])

end Hilbert16.IndependentDerivatives
