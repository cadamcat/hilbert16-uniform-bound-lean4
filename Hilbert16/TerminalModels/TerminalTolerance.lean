import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Smallness.FramedScalarCover
/-! # Larger tolerances keep a framed scalar cover -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint

/-- A smaller derivative margin keeps the same profile radius.
Source: 09-subdivision.tex:370–399. -/
theorem scalarRootProfileRoom_anti {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {profiles : ScalarProfiles a}
    {factor : ScalarFactor a profiles.count}
    {root : Space a → Space profiles.count → ℝ} {c c' : ℝ}
    (hle : c' ≤ c) (hprofile : ScalarRootProfileRoom P profiles factor root c) :
    ScalarRootProfileRoom P profiles factor root c' := by
  rcases hprofile with ⟨radius, hradius, hroom⟩
  refine ⟨radius, hradius, ?_⟩
  intro x hx
  have h := hroom x hx
  dsimp only at h ⊢
  intro Y hY
  have h' := h Y hY
  exact ⟨h'.1, hle.trans h'.2⟩

/-- A profile room passes to a coordinate-preserving subpiece.
Source: 09-subdivision.tex:370–399. -/
theorem scalarRootProfileRoom_restrict {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P Q : ScalarIdentityPiece A} {profiles : ScalarProfiles a}
    {factor : ScalarFactor a profiles.count}
    {root : Space a → Space profiles.count → ℝ} {c : ℝ}
    (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
    (hprofile : ScalarRootProfileRoom P profiles factor root c) :
    ScalarRootProfileRoom Q profiles factor root c := by
  rcases hprofile with ⟨radius, hradius, hroom⟩
  refine ⟨radius, hradius, ?_⟩
  intro x hx
  have h := hroom x (hsub hx)
  dsimp only at h ⊢
  rw [hcoord]
  exact h

/-- A simple-root terminal box fits the frame once the frame's regular margin
is at most the box's derivative margin. The root gap is already the box
tolerance. The profile room weakens to that same margin.
Source: 09-subdivision.tex:380–398. -/
theorem terminalBoxForm_fits_of_root {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {ε : ℝ} {F : TerminalAnalyticFrame}
    (N : TerminalBoxForm P ε) (hprofiles : N.profiles.FitsFrame F)
    (hfactor : N.factor.FitsFrame F) (hclock : N.clockPower ∈ F.clockPowers)
    (root : Space a → Space N.profiles.count → ℝ) {c : ℝ} (hc : F.regularMargin ≤ c)
    (hroot : ∀ x ∈ P.region,
      let p := fun j : Fin a => x (Fin.castAdd 2 j)
      let X := N.profiles.value p (P.coordinate x).1 1
      N.factor.value p X (root p X) = 0 ∧
      c ≤ |deriv (N.factor.value p X) (root p X)| ∧
      |(P.coordinate x).2 - root p X| < ε ∧
      N.factor.value p 0 (root p 0) = 0 ∧
      c ≤ |deriv (N.factor.value p 0) (root p 0)|)
    (hprofile : ScalarRootProfileRoom P N.profiles N.factor root c) : N.FitsFrame F := by
  refine ⟨hprofiles, hfactor, hclock, Or.inr ⟨root, ?_, scalarRootProfileRoom_anti hc hprofile⟩⟩
  intro x hx
  have hx' := hroot x hx
  dsimp only at hx'
  exact ⟨hx'.1, le_trans hc hx'.2.1, hx'.2.2.1, hx'.2.2.2.1, le_trans hc hx'.2.2.2.2⟩

/-- A nozero terminal box fits the frame when the state coordinate already
stays within the tolerance of a parameter-only center. The lower bound on
the factor is the box's constant. Source: 09-subdivision.tex:365–390. -/
theorem terminalBoxForm_fits_of_nozero {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {ε : ℝ} {F : TerminalAnalyticFrame}
    (N : TerminalBoxForm P ε) (hprofiles : N.profiles.FitsFrame F)
    (hfactor : N.factor.FitsFrame F) (hclock : N.clockPower ∈ F.clockPowers)
    (center : Space a → ℝ)
    (hclose : ∀ x ∈ P.region,
      |(P.coordinate x).2 - center (fun i => x (Fin.castAdd 2 i))| < ε)
    {c : ℝ} (hc : F.regularMargin ≤ c)
    (hbound : ∀ x ∈ P.region,
      let p := fun j : Fin a => x (Fin.castAdd 2 j)
      let X := N.profiles.value p (P.coordinate x).1 1
      c ≤ |N.factor.value p X (P.coordinate x).2|) : N.FitsFrame F := by
  refine ⟨hprofiles, hfactor, hclock, Or.inl ⟨center, ?_⟩⟩
  intro x hx
  have hb := hbound x hx
  dsimp only at hb
  exact ⟨hclose x hx, le_trans hc hb⟩

end Hilbert16.TerminalModels
