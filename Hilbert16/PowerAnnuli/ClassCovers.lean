import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.PowerPresentations
import Hilbert16.TerminalAnnuli.CatalogPack
/-!
# Covers of classes of subarcs

A class of subarcs of a piece is covered when finitely many terminal letters
represent every actual subarc of the class. Covers combine along finite
unions of classes and pass to smaller classes.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Letters representing every subarc of a piece in a given class. -/
def CoversClass (P : ScalarIdentityPiece A)
    (cls : PolynomialVectorField → (ℝ → Plane) → ℝ → ℝ → Prop) : Prop :=
  ∃ letters : List TerminalLetter, ∀ V curve start finish,
    ScalarSubarc P V curve start finish → cls V curve start finish →
      ∃ L ∈ letters, Nonempty (TerminalSubarc L V curve start finish)

/-- A cover of a class covers every smaller class. -/
theorem CoversClass.mono {P : ScalarIdentityPiece A}
    {c c' : PolynomialVectorField → (ℝ → Plane) → ℝ → ℝ → Prop} (h : CoversClass P c)
    (himp : ∀ V curve start finish, ScalarSubarc P V curve start finish →
      c' V curve start finish → c V curve start finish) : CoversClass P c' := by
  obtain ⟨letters, hl⟩ := h
  exact ⟨letters, fun V curve start finish hs hc => hl V curve start finish hs
    (himp V curve start finish hs hc)⟩

/-- Covers of two classes cover every class contained in their union. -/
theorem CoversClass.union {P : ScalarIdentityPiece A}
    {c₁ c₂ c : PolynomialVectorField → (ℝ → Plane) → ℝ → ℝ → Prop}
    (h₁ : CoversClass P c₁) (h₂ : CoversClass P c₂)
    (himp : ∀ V curve start finish, ScalarSubarc P V curve start finish →
      c V curve start finish → c₁ V curve start finish ∨ c₂ V curve start finish) :
    CoversClass P c := by
  obtain ⟨l₁, k₁⟩ := h₁
  obtain ⟨l₂, k₂⟩ := h₂
  refine ⟨l₁ ++ l₂, fun V curve start finish hs hc => ?_⟩
  rcases himp V curve start finish hs hc with h | h
  · obtain ⟨L, hL, hr⟩ := k₁ V curve start finish hs h
    exact ⟨L, List.mem_append_left _ hL, hr⟩
  · obtain ⟨L, hL, hr⟩ := k₂ V curve start finish hs h
    exact ⟨L, List.mem_append_right _ hL, hr⟩

/-- The prepared clock at a point of a trajectory of a field. -/
def clockAt (P : ScalarIdentityPiece A) (V : PolynomialVectorField) (z : Plane) : ℝ :=
  (P.coordinate (Fin.append (A.parameter V) (planeCoordinates z))).1

/-- The logarithmic clock length of a subarc. -/
def logLength (P : ScalarIdentityPiece A) (V : PolynomialVectorField) (curve : ℝ → Plane)
    (start finish : ℝ) : ℝ :=
  |Real.log (clockAt P V (curve finish)) - Real.log (clockAt P V (curve start))|

end Hilbert16.PowerAnnuli
