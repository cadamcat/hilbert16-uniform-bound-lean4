import Hilbert16.Blueprint.Subdivision.Covers.Regular3
import Hilbert16.ScalarSubdivision.BoxRecursion
import Hilbert16.ScalarSubdivision.ResonanceMargins
/-! # Regular later data on the pieces of a terminal cover

A piece has regular later data when a rate margin and an amplitude bound are
fixed first, and then every sufficiently small tolerance admits a finite
physical subdivision of the piece whose subpieces are zero pieces, regular
terminal boxes, or regular annuli; a linear zero-time annulus keeps the fixed
rate margin and the fixed amplitude bound. Regular later data on every piece
of a cover give a regular resonance subdivision: the tolerance is chosen after
the finitely many margins and bounds.
Source: 09-subdivision.tex:50–67,365–401,597–657.
-/

noncomputable section

namespace Hilbert16.ResonantRedo

open Set
open Hilbert16.Blueprint
open Hilbert16.ScalarSubdivision

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A regular terminal alternative at tolerance `η`. A linear zero-time
annulus has rate margin `δ` and amplitude bound `B`.
Source: 09-subdivision.tex:50–67,365–401,597–650. -/
def RegularPieceForm (Q : ScalarIdentityPiece A) (η δ B : ℝ) : Prop :=
  ((∀ x ∈ Q.region, Q.scalar (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x) = 0) ∧
      Q.HasLiteralStateAtlas) ∨
    (∃ N : TerminalBoxForm Q η, N.Regular ∧ Q.HasLiteralChartAtlas) ∨
    ∃ N : AnnulusForm Q η, N.Regular ∧ Q.HasLiteralChartAtlas ∧
      (N.statePower = 1 → N.clockPower = 0 → ∀ x ∈ Q.region,
        (∀ q, N.profiles.clockPower q ≠ 0 →
          δ ≤ |(N.profiles.clockPower q : ℝ) +
            (N.profiles.statePower q : ℝ) * N.amplitude (fun i => x (Fin.castAdd 2 i))|) ∧
        |N.amplitude (fun i => x (Fin.castAdd 2 i))| ≤ B ∧
        ∀ q, N.profiles.clockPower q ≠ 0 →
          |(N.profiles.statePower q : ℝ) * N.amplitude (fun i => x (Fin.castAdd 2 i))| ≤ B)

/-- A smaller rate margin and a larger amplitude bound are weaker. -/
theorem RegularPieceForm.mono {Q : ScalarIdentityPiece A} {η δ B δ' B' : ℝ}
    (h : RegularPieceForm Q η δ B) (hδ : δ' ≤ δ) (hB : B ≤ B') :
    RegularPieceForm Q η δ' B' := by
  rcases h with hz | hb | ⟨N, hN, hat, hlin⟩
  · exact Or.inl hz
  · exact Or.inr (Or.inl hb)
  · refine Or.inr (Or.inr ⟨N, hN, hat, fun hs ht x hx => ?_⟩)
    obtain ⟨hm, hA, hSA⟩ := hlin hs ht x hx
    exact ⟨fun q hq => hδ.trans (hm q hq), hA.trans hB, fun q hq => (hSA q hq).trans hB⟩

/-- Regular alternatives on per-piece subdivisions, at a tolerance at most
`1 / 4` whose fourfold multiple of the amplitude bound lies below the rate
margin, assemble into a regular resonance subdivision. No piece is weighted
here: weighted children enter through their own charts.
Source: 09-subdivision.tex:597–657. -/
theorem regular_resonance_of_pieceForms (S : ScalarCover A)
    (D : ∀ j, ScalarPieceSubdivision (S.piece j)) {η δ B : ℝ} (hδ : 0 < δ)
    (hη4 : η ≤ 1 / 4) (hsmall : 4 * η * B ≤ δ) (hη : 0 ≤ η)
    (hD : ∀ j l, RegularPieceForm ((D j).piece l) η δ B) :
    ∃ R : ResonanceSubdivision S η, R.Regular := by
  classical
  let T := assembledCover S D
  have hpiece : ∀ k : Fin T.count, RegularPieceForm (T.piece k) η δ B := by
    intro k
    let I := (j : Fin S.count) × Fin (D j).count
    let e := Fintype.equivFin I
    exact hD (e.symm k).1 (e.symm k).2
  have hsel : ∀ k : Fin T.count, ∃ o : Option (AnnulusForm (T.piece k) η),
      (o = none →
        ((∀ x ∈ (T.piece k).region,
          (T.piece k).scalar (fun i => x (Fin.castAdd 2 i)) ((T.piece k).coordinate x) = 0) ∧
          (T.piece k).HasLiteralStateAtlas) ∨
        ∃ N : TerminalBoxForm (T.piece k) η, N.Regular ∧ (T.piece k).HasLiteralChartAtlas) ∧
      ∀ N : AnnulusForm (T.piece k) η, o = some N → N.Regular ∧
        (T.piece k).HasLiteralChartAtlas ∧
        (N.statePower = 1 → N.clockPower = 0 → ∀ x ∈ (T.piece k).region,
          (∀ q, N.profiles.clockPower q ≠ 0 →
            δ ≤ |(N.profiles.clockPower q : ℝ) +
              (N.profiles.statePower q : ℝ) * N.amplitude (fun i => x (Fin.castAdd 2 i))|) ∧
          |N.amplitude (fun i => x (Fin.castAdd 2 i))| ≤ B ∧
          ∀ q, N.profiles.clockPower q ≠ 0 →
            |(N.profiles.statePower q : ℝ) *
              N.amplitude (fun i => x (Fin.castAdd 2 i))| ≤ B) := by
    intro k
    rcases hpiece k with hz | hb | ⟨N, hN, hat, hlin⟩
    · exact ⟨none, fun _ => Or.inl hz, fun _ h => by simp at h⟩
    · exact ⟨none, fun _ => Or.inr hb, fun _ h => by simp at h⟩
    · refine ⟨some N, fun h => by simp at h, fun M hM => ?_⟩
      obtain rfl := Option.some_inj.mp hM
      exact ⟨hN, hat, hlin⟩
  choose sel hnone hsome using hsel
  have hforms : T.TerminalForms η := by
    intro k
    cases hk : sel k with
    | none =>
      rcases hnone k hk with hz | ⟨N, _⟩
      · exact Or.inl hz.1
      · exact Or.inr (Or.inl ⟨N⟩)
    | some N => exact Or.inr (Or.inr ⟨N⟩)
  let R : ResonanceSubdivision S η :=
    { cover := T
      refinement := assembledRefinement S D
      forms := hforms
      rateMargin := δ
      rateMargin_positive := hδ
      redoCount := fun _ => 0
      redo_once := fun _ => Nat.zero_le 1
      weight := fun _ => 0
      weightedState := fun _ _ => 0
      weighting_identity := fun _ _ _ h => by simp at h
      annulus := sel
      other_cases := fun k hk => by
        rcases hnone k hk with hz | ⟨N, _⟩
        · exact Or.inl hz.1
        · exact Or.inr ⟨N⟩
      no_second_resonance := fun k N hN hs ht x hx q hq =>
        ((hsome k N hN).2.2 hs ht x hx).1 q hq }
  refine ⟨R, hη4, fun k hk => hnone k hk, fun k N hN =>
    ⟨(hsome k N hN).1, (hsome k N hN).2.1, ?_⟩⟩
  intro hs ht x hx
  obtain ⟨-, hA, hSA⟩ := (hsome k N hN).2.2 hs ht x hx
  have h4 : 0 ≤ 4 * η := by linarith
  refine ⟨(mul_le_mul_of_nonneg_left hA h4).trans hsmall, fun q hq => ?_⟩
  exact (mul_le_mul_of_nonneg_left (hSA q hq) h4).trans hsmall

end Hilbert16.ResonantRedo
