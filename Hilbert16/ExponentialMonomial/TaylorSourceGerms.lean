import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedSourceFormulas
import Hilbert16.ExponentialMonomial.SourceJetForms
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.LiftedDerivatives
/-! # Actual ambient representatives for Taylor source formulas -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- The same ambient source operator in an independent direction or after
substituting the original path. Source: 04-calculus.tex:356–367,407–452. -/
def evaluatedAmbientSourceDefect {d : ℕ} (input : ℂ → ComplexSpace d) (z : ℂ)
    (f : ComplexSpace d → ℂ) (word : List (ComplexDerivativeSlot d)) :
    DefectDirection d → ℂ
  | .independent j => ambientSourceDefect (Pi.single j Complex.I) (Pi.single j 1)
      (fun x : ComplexSpace d => x) (input z) f word
  | .path => ambientSourceDefect Complex.I 1 input z f word

/-- All atoms and the formula are realized on the original Taylor room.
Representatives keep its lift, and every equality holds on that actual open
ambient domain, so all requested independent jets and path defects can be
compared locally. Source: 04-calculus.tex:95–109,315–354,407–452. -/
structure TaylorSourceRealization {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {sign : Bool} {band : Fin m} {terms : List (TaylorTerm m band.val)}
    (S : TaylorRoom C sign band terms) where
  valuation : PacketAtom C → ComplexSpace (n + k) → ℂ
  atom_rep : ∀ a ∈ (sourceTaylorSeriesFormula C sign band terms).atoms,
    a.function.Representative
  same_lift : ∀ (a : PacketAtom C) (ha : a ∈ (sourceTaylorSeriesFormula C sign band terms).atoms), a.function.tag (atom_rep a ha) = S.room.lift
  contains : ∀ (a : PacketAtom C) (ha : a ∈ (sourceTaylorSeriesFormula C sign band terms).atoms), S.domain ⊆ a.function.domain (atom_rep a ha)
  atom_value : ∀ (a : PacketAtom C) (ha : a ∈ (sourceTaylorSeriesFormula C sign band terms).atoms), Set.EqOn (valuation a) (a.function.value (atom_rep a ha)) S.domain
  smooth : ∀ a ∈ (sourceTaylorSeriesFormula C sign band terms).atoms,
    ContDiffOn ℝ (⊤ : ℕ∞) (valuation a) S.domain
  formula_value : Set.EqOn ((sourceTaylorSeriesFormula C sign band terms).eval valuation)
    S.value S.domain

end Hilbert16.ExponentialMonomial
