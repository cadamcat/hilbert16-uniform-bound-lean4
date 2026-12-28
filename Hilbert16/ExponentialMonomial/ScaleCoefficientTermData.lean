import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.ScaleCoefficientPathData
/-! # Actual current-room terms of the finite scale coefficients -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {m k : ℕ}

/-- The EXISTING dependent-scale term, with its empty factor list transported
to the requested depth. Its coefficient, background powers and rate vector
are literal field copies, not a second dependent-power formula.
Source: 04-calculus.tex:315–336,356–378. -/
def dependentScaleCoefficientTerm (F : FlagSignature m k) (d : ℕ) (i : Fin m) :
    TaylorTerm m d where
  -- Original coefficient; source: 04-calculus.tex:315–336.
  coeff := (BandExpansion.dependentScale F (d := d) i).coeff
  -- The original factor list is empty at every depth; source: 04-calculus.tex:315–336.
  factors := []
  -- Original dependent background power; source: 04-calculus.tex:315–336.
  background := (BandExpansion.dependentScale F (d := d) i).background
  -- Original strictly later shift; source: 04-calculus.tex:315–336.
  rate := (BandExpansion.dependentScale F (d := d) i).rate

/-- Fold the original ordered path through the existing Taylor product,
then multiply by its original scalar coefficient. No path is regrouped.
Source: 04-calculus.tex:315–336,356–378. -/
def scaleCoefficientPathTerm (F : FlagSignature m k) (d : ℕ)
    (t : ℂ × List (Fin m)) : TaylorTerm m d :=
  TaylorTerm.smul t.1 (t.2.foldr
    (fun i τ => (dependentScaleCoefficientTerm F d i).mul τ) TaylorTerm.one)

/-- The finite terms of the SAME original scale coefficient entry.
Source: 04-calculus.tex:315–336,356–378. -/
def scaleCoefficientTerms (F : FlagSignature m k) (d : ℕ) (i q : Fin m) :
    List (TaylorTerm m d) :=
  (scaleBackgroundPaths F i q).map (scaleCoefficientPathTerm F d)

/-- Literal values of the SAME current room, for its factor-free coefficient
terms. The factor field is unused because every generated factor list is empty;
no next-band representative or independent valuation is chosen.
Source: 04-calculus.tex:315–336,356–378. -/
def coefficientTermValuation {Tag : Type} {n : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}
    (R : CurrentRoom C sign band) (x : ComplexSpace (n + k)) : TermValuation m band.val where
  -- Unused on the empty factor lists; source: 04-calculus.tex:315–336.
  factor := fun _ => 0
  -- SAME original current background values; source: 04-calculus.tex:315–336.
  background := fun l => (C.background sign band l).value (R.background l) x
  -- SAME original current scale values; source: 04-calculus.tex:315–336.
  scale := fun l => R.scaleValue l x

end Hilbert16.ExponentialMonomial
