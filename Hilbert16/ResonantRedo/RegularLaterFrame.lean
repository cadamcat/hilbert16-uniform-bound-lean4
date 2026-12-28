import Hilbert16.Blueprint.Subdivision.Covers.Regular
import Hilbert16.Blueprint.Subdivision.Covers.Regular2
import Hilbert16.Blueprint.Subdivision.Covers.Regular3
import Hilbert16.Blueprint.Subdivision.Covers.ResonanceSubdivision
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCoverRefinement
import Hilbert16.Blueprint.Subdivision.Covers.TerminalForms
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.ScalarSubdivision.BoxRecursion
import Hilbert16.ScalarSubdivision.CoverAssembly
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

/-- A rate margin, an amplitude bound and a tolerance ceiling are fixed
first; every smaller tolerance then admits a finite subdivision into regular
terminal alternatives with that margin and bound.
Source: 09-subdivision.tex:597–657. -/
def RegularLaterFrame (P : ScalarIdentityPiece A) : Prop :=
  ∃ δ B η₀ : ℝ, 0 < δ ∧ 0 ≤ B ∧ 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
    ∃ D : ScalarPieceSubdivision P, ∀ k, RegularPieceForm (D.piece k) η δ B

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

/-- A zero piece has regular later data. -/
theorem regularLaterFrame_of_zero {P : ScalarIdentityPiece A}
    (hzero : ∀ x ∈ P.region, P.scalar (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) = 0)
    (hatlas : P.HasLiteralStateAtlas) :
    RegularLaterFrame P :=
  ⟨1, 0, 1, one_pos, le_rfl, one_pos, fun _ _ _ =>
    ⟨identityPieceSubdivision P, fun _ => Or.inl ⟨hzero, hatlas⟩⟩⟩

/-- Regular later data on the pieces of a subdivision give regular later data
on the piece: the margins and bounds are fixed per subpiece first, and the
subdivisions at a common tolerance compose. Source: 09-subdivision.tex:543–555. -/
theorem regularLaterFrame_of_subdivision {P : ScalarIdentityPiece A}
    (D : ScalarPieceSubdivision P) (h : ∀ k, RegularLaterFrame (D.piece k)) :
    RegularLaterFrame P := by
  classical
  choose δ B η₀ hδ hB hη₀ hE using h
  obtain ⟨δm, hδm, hδle⟩ := finite_positive_floor δ hδ
  obtain ⟨ηm, hηm, hηle⟩ := finite_positive_floor η₀ hη₀
  let Bs : ℝ := ∑ k, B k
  have hBs : 0 ≤ Bs := Finset.sum_nonneg fun k _ => hB k
  have hBle : ∀ k, B k ≤ Bs := fun k =>
    Finset.single_le_sum (fun i _ => hB i) (Finset.mem_univ k)
  refine ⟨δm, Bs, ηm, hδm, hBs, hηm, fun η hη hηm' => ?_⟩
  choose E hEk using fun k => hE k η hη (hηm'.trans (hηle k))
  obtain ⟨R, hR⟩ := ScalarPieceSubdivision.exists_compose D E
  refine ⟨R, fun k => ?_⟩
  obtain ⟨j, l, heq⟩ := hR k
  rw [heq]
  exact (hEk j l).mono (hδle j) (hBle j)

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

/-- Regular later data on every piece of a cover give a regular resonance
subdivision at a tolerance chosen after the finitely many rate margins and
amplitude bounds. Source: 09-subdivision.tex:617–657. -/
theorem regular_resonance_of_laterFrames (S : ScalarCover A) (ε : ℝ) (hε : 0 < ε)
    (h : ∀ j, RegularLaterFrame (S.piece j)) :
    ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε ∧ ∃ R : ResonanceSubdivision S ε', R.Regular := by
  classical
  choose δ B η₀ hδ hB hη₀ hD using h
  obtain ⟨δm, hδm, hδle⟩ := finite_positive_floor δ hδ
  obtain ⟨ηm, hηm, hηle⟩ := finite_positive_floor η₀ hη₀
  let Bs : ℝ := ∑ j, B j
  have hBs : 0 ≤ Bs := Finset.sum_nonneg fun j _ => hB j
  have hBle : ∀ j, B j ≤ Bs := fun j =>
    Finset.single_le_sum (fun i _ => hB i) (Finset.mem_univ j)
  obtain ⟨ε', hε'pos, hε'le, hε'4, hsmall⟩ :
      ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ min ε ηm ∧ ε' ≤ 1 / 4 ∧ 4 * ε' * Bs ≤ δm := by
    have h41 : (0 : ℝ) < 4 * Bs + 1 := by linarith
    refine ⟨min (min (min ε ηm) (1 / 4)) (δm / (4 * Bs + 1)),
      lt_min (lt_min (lt_min hε hηm) (by norm_num)) (div_pos hδm h41),
      (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    have hle : min (min (min ε ηm) (1 / 4)) (δm / (4 * Bs + 1)) ≤ δm / (4 * Bs + 1) :=
      min_le_right _ _
    have hpos : 0 ≤ min (min (min ε ηm) (1 / 4)) (δm / (4 * Bs + 1)) :=
      (lt_min (lt_min (lt_min hε hηm) (by norm_num)) (div_pos hδm h41)).le
    calc 4 * min (min (min ε ηm) (1 / 4)) (δm / (4 * Bs + 1)) * Bs
        ≤ 4 * (δm / (4 * Bs + 1)) * Bs := by
          apply mul_le_mul_of_nonneg_right _ hBs
          exact mul_le_mul_of_nonneg_left hle (by norm_num)
      _ = δm * (4 * Bs / (4 * Bs + 1)) := by ring
      _ ≤ δm * 1 := by
          apply mul_le_mul_of_nonneg_left _ hδm.le
          rw [div_le_one h41]
          linarith
      _ = δm := mul_one δm
  have hε'η : ∀ j, ε' ≤ η₀ j := fun j => (hε'le.trans (min_le_right _ _)).trans (hηle j)
  choose E hE using fun j => hD j ε' hε'pos (hε'η j)
  refine ⟨ε', hε'pos, hε'le.trans (min_le_left _ _), ?_⟩
  exact regular_resonance_of_pieceForms S E hδm hε'4 hsmall hε'pos.le
    (fun j l => (hE j l).mono (hδle j) (hBle j))

end Hilbert16.ResonantRedo
