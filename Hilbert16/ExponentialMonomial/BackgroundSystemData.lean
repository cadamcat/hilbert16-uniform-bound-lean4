import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.AtlasChildSeries
import Hilbert16.ExponentialMonomial.Pending.BackgroundPositiveRoomJet
import Hilbert16.ExponentialMonomial.Pending.RestrictedTaylorValues
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.ScaleJetSystemData
/-! # Explicit data for the actual differentiated background transition -/

noncomputable section

open Classical
open scoped BigOperators

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {sign : Bool} {j : Fin m}

/-- The complete finite child lists of all original background transitions,
chosen before any derivative word. No child or occurrence is discarded.
Source: 04-calculus.tex:141–158,356–385. -/
def backgroundSystemTerms (j : Fin m) (children : Fin m → Finset ℝ) :
    List (TaylorTerm m (j.val + 1)) :=
  Finset.univ.toList.flatMap fun l => atlasChildTerms l (0 : Space j.val) (children l)

/-- The original extracted exponential weight at the current room.
Source: 04-calculus.tex:141–158,356–385. -/
def backgroundSystemWeight (R : CurrentRoom C sign j) (a : ℝ)
    (x : ComplexSpace (n + k)) : ℂ :=
  TaylorSeries.weight (R.scaleValue j x) a

/-- A next-band child in the common complete room. The system uses this
function only for children in the original finite lists.
Source: 04-calculus.tex:141–158,356–385. -/
def backgroundSystemChild (hnext : j.val + 1 < m)
    {children : Fin m → Finset ℝ}
    (S : TaylorRoom C sign ⟨j.val + 1, hnext⟩ (backgroundSystemTerms j children))
    (l : Fin m) (a : ℝ) (x : ComplexSpace (n + k)) : ℂ :=
  (S.valuation x).factor (l, Fin.snoc (0 : Space j.val) a)

/-- Explicit coefficients of the highest background jets in one weight jet.
They use only the original weight and the finite scale-elimination matrix.
Source: 04-calculus.tex:356–385. -/
def backgroundWeightCoefficients (R : CurrentRoom C sign j) (a : ℝ)
    (x : ComplexSpace (n + k)) (q : Fin m) : ℂ :=
  backgroundSystemWeight R a x * (-(a : ℂ)) * R.scaleBackgroundCoefficients x j q

/-- Known forcing in a weight jet: the actual scale forcing and the literal
proper-word tail of the original exponential jet form.
Source: 04-calculus.tex:356–385. -/
def backgroundWeightLower (R : CurrentRoom C sign j)
    (w : List (ComplexDerivativeSlot (n + k))) (a : ℝ)
    (x : ComplexSpace (n + k)) : ℂ :=
  backgroundSystemWeight R a x *
    ((-(a : ℂ)) * R.scaleLowerForcing w x j +
      expJetEval (expJetForm w).tail (fun y => -(a : ℂ) * R.scaleValue j y) x)

/-- Every original Leibniz occurrence except the unique full-word weight
term. The remaining weight words are proper; child jets are in the next band.
Source: 04-calculus.tex:356–385. -/
def backgroundLeibnizTail (R : CurrentRoom C sign j) (hnext : j.val + 1 < m)
    {children : Fin m → Finset ℝ}
    (S : TaylorRoom C sign ⟨j.val + 1, hnext⟩ (backgroundSystemTerms j children))
    (w : List (ComplexDerivativeSlot (n + k))) (l : Fin m)
    (x : ComplexSpace (n + k)) : ℂ :=
  ∑ a ∈ (children l).filter (0 < ·),
    (((wordSplits w).tail).map fun uv =>
      complexIndependentJet uv.1 (backgroundSystemWeight R a) x *
        complexIndependentJet uv.2 (backgroundSystemChild hnext S l a) x).sum

/-- The actual background matrix obtained after eliminating the highest
scale derivatives. Each summand retains its strictly positive child exponent.
It contains no unknown derivative, residual or chosen forcing.
Source: 04-calculus.tex:356–385. -/
def backgroundTransitionMatrix (R : CurrentRoom C sign j) (hnext : j.val + 1 < m)
    {children : Fin m → Finset ℝ}
    (S : TaylorRoom C sign ⟨j.val + 1, hnext⟩ (backgroundSystemTerms j children))
    (x : ComplexSpace (n + k)) : Matrix (Fin m) (Fin m) ℂ :=
  fun l q => ∑ a ∈ (children l).filter (0 < ·),
    backgroundWeightCoefficients R a x q * backgroundSystemChild hnext S l a x

/-- Explicit known forcing from next-band highest jets, proper-word
Leibniz terms and the original lower weight forcing. No current highest
background derivative or transition residual is used to define it.
Source: 04-calculus.tex:356–385. -/
def backgroundTransitionForcing (R : CurrentRoom C sign j) (hnext : j.val + 1 < m)
    {children : Fin m → Finset ℝ}
    (S : TaylorRoom C sign ⟨j.val + 1, hnext⟩ (backgroundSystemTerms j children))
    (w : List (ComplexDerivativeSlot (n + k))) (x : ComplexSpace (n + k)) : Fin m → ℂ :=
  fun l => complexIndependentJet w
      ((C.background sign ⟨j.val + 1, hnext⟩ l).value (S.room.background l)) x +
    backgroundLeibnizTail R hnext S w l x +
    ∑ a ∈ (children l).filter (0 < ·),
      backgroundWeightLower R w a x * backgroundSystemChild hnext S l a x

/-- The original finite transition evaluation jet, with its original member,
word and point. It is not defined by subtracting the other system terms.
Source: 04-calculus.tex:141–158,356–385. -/
def backgroundOriginalResidual {Q : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b Q ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {M : ℝ} {H : RateThreshold m} {K : ℝ}
    (P : ∀ l, UniformBackgroundTransition A E l sign j M H K)
    (idx : ι) (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : Fin m → ℂ :=
  fun l => ((P l).evaluation idx).jet w z

end Hilbert16.ExponentialMonomial
