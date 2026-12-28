import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceCatalog
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.Challenge
/-!
# Finite letter families for subarc classes

A class of actual subarcs of a piece is covered when finitely many terminal
letters represent each subarc of the class. Covers of finitely many classes
combine, and a cover of every subarc is a terminal catalog.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Finitely many letters represent every actual subarc of the class `S`. -/
def SubarcCover (P : ScalarIdentityPiece A)
    (S : PolynomialVectorField → (ℝ → Plane) → ℝ → ℝ → Prop) : Prop :=
  ∃ (n : ℕ) (letter : Fin n → TerminalLetter), ∀ V curve start finish,
    ScalarSubarc P V curve start finish → S V curve start finish →
      ∃ j, Nonempty (TerminalSubarc (letter j) V curve start finish)

/-- Covers of two classes cover their union. -/
theorem SubarcCover.union {P : ScalarIdentityPiece A}
    {S T : PolynomialVectorField → (ℝ → Plane) → ℝ → ℝ → Prop}
    (hS : SubarcCover P S) (hT : SubarcCover P T) :
    SubarcCover P (fun V curve start finish => S V curve start finish ∨ T V curve start finish) := by
  obtain ⟨n, ℓ, hℓ⟩ := hS
  obtain ⟨m, κ, hκ⟩ := hT
  refine ⟨n + m, Fin.append ℓ κ, ?_⟩
  intro V curve start finish h hc
  rcases hc with hc | hc
  · obtain ⟨j, hj⟩ := hℓ V curve start finish h hc
    exact ⟨Fin.castAdd m j, by rwa [Fin.append_left]⟩
  · obtain ⟨j, hj⟩ := hκ V curve start finish h hc
    exact ⟨Fin.natAdd n j, by rwa [Fin.append_right]⟩

/-- A cover of a larger class covers a smaller one. -/
theorem SubarcCover.mono {P : ScalarIdentityPiece A}
    {S T : PolynomialVectorField → (ℝ → Plane) → ℝ → ℝ → Prop}
    (hS : SubarcCover P S)
    (hTS : ∀ V curve start finish, ScalarSubarc P V curve start finish →
      T V curve start finish → S V curve start finish) :
    SubarcCover P T := by
  obtain ⟨n, ℓ, hℓ⟩ := hS
  exact ⟨n, ℓ, fun V curve start finish h hc => hℓ V curve start finish h (hTS _ _ _ _ h hc)⟩

/-- Covers of finitely many classes cover their union. -/
theorem SubarcCover.iUnion_fin {P : ScalarIdentityPiece A} {n : ℕ}
    {S : Fin n → PolynomialVectorField → (ℝ → Plane) → ℝ → ℝ → Prop}
    (h : ∀ i, SubarcCover P (S i)) :
    SubarcCover P (fun V curve start finish => ∃ i, S i V curve start finish) := by
  choose m ℓ hℓ using h
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ i, Fin (m i))
  set L : (Σ i, Fin (m i)) → TerminalLetter := fun t => ℓ t.1 t.2 with hL
  refine ⟨k, fun t => L (e.symm t), fun V curve start finish hs ⟨i, hi⟩ => ?_⟩
  obtain ⟨j, hj⟩ := hℓ i V curve start finish hs hi
  refine ⟨e ⟨i, j⟩, ?_⟩
  show Nonempty (TerminalSubarc (L (e.symm (e ⟨i, j⟩))) V curve start finish)
  rw [Equiv.symm_apply_apply]
  exact hj

/-- A cover of every subarc is a terminal catalog. -/
theorem SubarcCover.catalog {P : ScalarIdentityPiece A}
    {S : PolynomialVectorField → (ℝ → Plane) → ℝ → ℝ → Prop} (hS : SubarcCover P S)
    (hall : ∀ V curve start finish, ScalarSubarc P V curve start finish → S V curve start finish) :
    Nonempty (TerminalPieceCatalog P) := by
  obtain ⟨n, ℓ, hℓ⟩ := hS
  exact ⟨⟨n, ℓ, fun V curve start finish h => hℓ V curve start finish h (hall _ _ _ _ h)⟩⟩

end Hilbert16.BoxKernels
