import Hilbert16.Blueprint.Pending.RootRoomBaseline
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
/-!
# Simple-root data of a framed terminal box

A terminal box on the simple-root side of an analytic frame carries a
parameter-dependent root. The factor vanishes at the realized profile and at
the zero profile, the derivative stays at least the frame margin, and the
chart state stays within `ε` of the root. One positive profile radius,
fixed with the root, preserves the root equation and the margin on a
neighborhood of each realized profile.
Source: 09-subdivision.tex:365–401; 10-terminal.tex:197–214.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A derivative whose absolute value is at least the frame margin is nonzero. -/
theorem deriv_ne_zero_of_regular_margin
    (F : TerminalAnalyticFrame) {g : ℝ → ℝ} {z : ℝ}
    (hmargin : F.regularMargin ≤ |deriv g z|) : deriv g z ≠ 0 := by
  intro hz
  rw [hz, abs_zero] at hmargin
  exact not_le_of_gt F.regularMargin_positive hmargin

/-- The simple-root disjunct of a framed terminal box supplies the root, the
factor equations, the derivative margin, the state proximity, and a positive
profile radius before any subarc. -/
theorem exists_framed_simple_root
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (F : TerminalAnalyticFrame)
    (N : TerminalBoxForm P ε)
    (hsimple : ∃ root : Space a → Space N.profiles.count → ℝ, (∀ x ∈ P.region,
        let p := fun j : Fin a => x (Fin.castAdd 2 j)
        let X := N.profiles.value p (P.coordinate x).1 1
        N.factor.value p X (root p X) = 0 ∧
        F.regularMargin ≤ |deriv (N.factor.value p X) (root p X)| ∧
        |(P.coordinate x).2 - root p X| < ε ∧
        N.factor.value p 0 (root p 0) = 0 ∧
        F.regularMargin ≤ |deriv (N.factor.value p 0) (root p 0)|) ∧
        ScalarRootProfileRoom P N.profiles N.factor root F.regularMargin) :
    ∃ (root : Space a → Space N.profiles.count → ℝ)
      (_hpoint : ∀ x ∈ P.region,
        let p := fun j : Fin a => x (Fin.castAdd 2 j)
        let X := N.profiles.value p (P.coordinate x).1 1
        N.factor.value p X (root p X) = 0 ∧
        F.regularMargin ≤ |deriv (N.factor.value p X) (root p X)| ∧
        |(P.coordinate x).2 - root p X| < ε ∧
        N.factor.value p 0 (root p 0) = 0 ∧
        F.regularMargin ≤ |deriv (N.factor.value p 0) (root p 0)|)
      (radius : ℝ) (_hradius : 0 < radius),
      ∀ (p : Space a) (Y : Space N.profiles.count),
        (∃ x ∈ P.region,
          (fun j : Fin a => x (Fin.castAdd 2 j)) = p ∧
          ‖Y - N.profiles.value p (P.coordinate x).1 1‖ < radius) →
        N.factor.value p Y (root p Y) = 0 ∧
          F.regularMargin ≤ |deriv (N.factor.value p Y) (root p Y)| := by
  obtain ⟨root, hpoint, hroom⟩ := hsimple
  obtain ⟨radius, hradius, hbase⟩ :=
    scalar_root_profile_room_baseline P N.profiles N.factor root F.regularMargin hroom
  exact ⟨root, hpoint, radius, hradius, hbase⟩

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.deriv_ne_zero_of_regular_margin
#print axioms Hilbert16.BoxKernels.exists_framed_simple_root
