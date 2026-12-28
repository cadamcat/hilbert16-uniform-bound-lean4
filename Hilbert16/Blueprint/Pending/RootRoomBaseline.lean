import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
namespace Hilbert16.Blueprint

/-- Extract the one positive radius from room. For each supplied realized
point, rewrite its parameter tuple to p and apply that same room at Y.
The baseline-closeness hypothesis is retained explicitly; the root equation
and derivative margin are not inferred at an arbitrary unrealized profile.
Source: 09-subdivision.tex:377–399. -/
theorem scalar_root_profile_room_baseline
    {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) (profiles : ScalarProfiles a)
    (factor : ScalarFactor a profiles.count)
    (root : Space a → Space profiles.count → ℝ) (margin : ℝ)
    (room : ScalarRootProfileRoom P profiles factor root margin) :
    ∃ radius : ℝ, 0 < radius ∧
      ∀ (p : Space a) (Y : Space profiles.count),
        (∃ x ∈ P.region,
          (fun j : Fin a => x (Fin.castAdd 2 j)) = p ∧
          ‖Y - profiles.value p (P.coordinate x).1 1‖ < radius) →
        factor.value p Y (root p Y) = 0 ∧
          margin ≤ |deriv (factor.value p Y) (root p Y)| := by
  rcases room with ⟨radius, hradius, hroom⟩
  refine ⟨radius, hradius, ?_⟩
  intro p Y h
  rcases h with ⟨x, hx, hp, hnear⟩
  subst p
  exact hroom x hx Y hnear

end Hilbert16.Blueprint
