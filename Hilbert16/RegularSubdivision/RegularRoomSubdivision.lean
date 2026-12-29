import Hilbert16.Blueprint.Subdivision.Covers.RootStateRoom
import Hilbert16.RegularSubdivision.RegularRooms
/-! # Terminal subdivisions on regular argument rooms

The terminal boxes produced from regular rooms keep, in the simple-root
branch, the state room of the root: the real state window between the root
and the actual state lies in the factor ball and keeps half the derivative
margin. Source: 09-subdivision.tex:365–401.
-/

noncomputable section

namespace Hilbert16.RegularSubdivision

open Set Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A terminal box whose alternative is a nonvanishing lower bound, or a
simple root that also has its state room. This is `TerminalBoxForm.Regular`
without the definability of the parameter data.
Source: 09-subdivision.tex:365–401. -/
def BoxStateRegular {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∀ x ∈ P.region,
    c ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
      (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
      (P.coordinate x).2|) ∨
  (∃ (root : Space a → Space N.profiles.count → ℝ) (c : ℝ), 0 < c ∧
    (∀ x ∈ P.region,
      let p := fun j : Fin a => x (Fin.castAdd 2 j)
      let X := N.profiles.value p (P.coordinate x).1 1
      N.factor.value p X (root p X) = 0 ∧
      c ≤ |deriv (N.factor.value p X) (root p X)| ∧
      |(P.coordinate x).2 - root p X| < ε ∧
      N.factor.value p 0 (root p 0) = 0 ∧ c ≤ |deriv (N.factor.value p 0) (root p 0)|) ∧
    ScalarRootProfileRoom P N.profiles N.factor root c ∧
    N.RootStateRoom root c)

end Hilbert16.RegularSubdivision
