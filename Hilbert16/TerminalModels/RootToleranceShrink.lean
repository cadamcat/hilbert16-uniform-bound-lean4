import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame2
import Hilbert16.TerminalModels.MixedSignSmall
import Hilbert16.ScalarSubdivision.DefinableComplexProducts
/-! # A simple-root box on a later subpiece

The derivative margin and the root function are fixed before the later
tolerance. A coordinate-preserving subpiece that already meets the profile
bound and the root gap at that tolerance inherits the box. The same frame
still fits.
Source: 09-subdivision.tex:365–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.ScalarSubdivision Set
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A simple-root box passes to a coordinate-preserving subpiece at a
tolerance that already controls every profile and the root gap. The
derivative margin does not use the later tolerance.
Source: 09-subdivision.tex:365–401. -/
def terminalBoxForm_shrink_root {P Q : ScalarIdentityPiece A} {ε η : ℝ}
    (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
    (hscalar : Q.scalar = P.scalar) (N : TerminalBoxForm P ε)
    (hsmall : ∀ x ∈ Q.region, ∀ j,
      |N.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1 j| < η)
    (root : Space a → Space N.profiles.count → ℝ) (c : ℝ) (hc : 0 < c)
    (hroot : ∀ x ∈ P.region,
      let p := fun j : Fin a => x (Fin.castAdd 2 j)
      let X := N.profiles.value p (P.coordinate x).1 1
      N.factor.value p X (root p X) = 0 ∧
        c ≤ |deriv (N.factor.value p X) (root p X)| ∧
        |(P.coordinate x).2 - root p X| < ε ∧
        N.factor.value p 0 (root p 0) = 0 ∧
        c ≤ |deriv (N.factor.value p 0) (root p 0)|)
    (hclose : ∀ x ∈ Q.region,
      let p := fun j : Fin a => x (Fin.castAdd 2 j)
      let X := N.profiles.value p (P.coordinate x).1 1
      |(P.coordinate x).2 - root p X| < η)
    (hprofile : ScalarRootProfileRoom P N.profiles N.factor root c) :
    TerminalBoxForm Q η where
  profiles := N.profiles
  pure_time := N.pure_time
  factor := N.factor
  amplitude := N.amplitude
  amplitude_positive := fun x hx => N.amplitude_positive x (hsub hx)
  clockPower := N.clockPower
  profile_small := fun x hx j => by
    rw [hcoord]
    exact hsmall x hx j
  room := fun x hx => by
    rw [hcoord]
    exact N.room x (hsub hx)
  identity := fun x hx => by
    rw [hcoord, hscalar]
    exact N.identity x (hsub hx)
  alternative := by
    refine Or.inr ⟨root, c, hc, ?_, scalarRootProfileRoom_restrict hsub hcoord hprofile⟩
    intro x hx
    rw [hcoord]
    have hx' := hroot x (hsub hx)
    dsimp only at hx'
    have hnear := hclose x hx
    dsimp only at hnear
    exact ⟨hx'.1, hx'.2.1, hnear, hx'.2.2.2.1, hx'.2.2.2.2⟩

/-- The shrunk simple-root box fits any frame that already records the
original exponents, the factor room, and a regular margin at most the
derivative margin. Source: 09-subdivision.tex:380–398. -/
theorem terminalBoxForm_shrink_root_fits {P Q : ScalarIdentityPiece A} {ε η : ℝ}
    {F : TerminalAnalyticFrame}
    (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
    (hscalar : Q.scalar = P.scalar) (N : TerminalBoxForm P ε)
    (hsmall : ∀ x ∈ Q.region, ∀ j,
      |N.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1 j| < η)
    (root : Space a → Space N.profiles.count → ℝ) (c : ℝ) (hc : 0 < c)
    (hroot : ∀ x ∈ P.region,
      let p := fun j : Fin a => x (Fin.castAdd 2 j)
      let X := N.profiles.value p (P.coordinate x).1 1
      N.factor.value p X (root p X) = 0 ∧
        c ≤ |deriv (N.factor.value p X) (root p X)| ∧
        |(P.coordinate x).2 - root p X| < ε ∧
        N.factor.value p 0 (root p 0) = 0 ∧
        c ≤ |deriv (N.factor.value p 0) (root p 0)|)
    (hclose : ∀ x ∈ Q.region,
      let p := fun j : Fin a => x (Fin.castAdd 2 j)
      let X := N.profiles.value p (P.coordinate x).1 1
      |(P.coordinate x).2 - root p X| < η)
    (hprofile : ScalarRootProfileRoom P N.profiles N.factor root c)
    (hprofiles : N.profiles.FitsFrame F) (hfactor : N.factor.FitsFrame F)
    (hclock : N.clockPower ∈ F.clockPowers) (hmargin : F.regularMargin ≤ c) :
    (terminalBoxForm_shrink_root hsub hcoord hscalar N hsmall root c hc hroot
      hclose hprofile).FitsFrame F := by
  refine terminalBoxForm_fits_of_root
    (terminalBoxForm_shrink_root hsub hcoord hscalar N hsmall root c hc hroot hclose hprofile)
    hprofiles hfactor hclock root hmargin ?_
    (scalarRootProfileRoom_restrict hsub hcoord hprofile)
  intro x hx
  rw [hcoord]
  have hx' := hroot x (hsub hx)
  dsimp only at hx'
  have hnear := hclose x hx
  dsimp only at hnear
  exact ⟨hx'.1, hx'.2.1, hnear, hx'.2.2.2.1, hx'.2.2.2.2⟩

end Hilbert16.TerminalModels
