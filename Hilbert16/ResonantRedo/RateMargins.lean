import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.Covers.ResonanceSubdivision
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.Covers.TerminalForms
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.ScalarSubdivision.ResonanceMargins
/-! # Rate margins away from generator resonances

A linear annulus whose amplitude stays a fixed distance from every nonzero
generator resonance has a uniform positive slope margin. The same cover is
already a resonance subdivision when every linear annulus has some positive
margin.
Source: 09-subdivision.tex:607–635.
-/

noncomputable section

namespace Hilbert16.ResonantRedo

open Hilbert16.Blueprint
open Hilbert16.ScalarSubdivision

theorem slope_abs_of_resonanceDistance {a b δ c : ℝ} (hb : b ≠ 0) (_hδ : 0 ≤ δ)
    (hc : δ ≤ |c + a / b|) : |b| * δ ≤ |a + b * c| := by
  have heq : b * (c + a / b) = a + b * c := by
    rw [mul_add, mul_comm b (a / b), div_mul_cancel₀ a hb]
    ring
  rw [← heq, abs_mul]
  exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)

/-- Any positive distance from the finite resonance list fixes a positive
slope margin, before a resonance width is chosen.
Source: 09-subdivision.tex:623–635. -/
theorem exists_profileAwayMargin {a : ℕ} (X : ScalarProfiles a) {δ : ℝ} (hδ : 0 < δ) :
    ∃ margin : ℝ, 0 < margin ∧
      ∀ c : ℝ,
        (∀ j, X.clockPower j ≠ 0 → X.statePower j ≠ 0 →
          δ ≤ |c + (X.clockPower j : ℝ) / (X.statePower j : ℝ)|) →
        ∀ j, X.clockPower j ≠ 0 →
          margin ≤ |(X.clockPower j : ℝ) + (X.statePower j : ℝ) * c| := by
  classical
  let v (j : Fin X.count) : ℝ :=
    if X.clockPower j = 0 then 1
    else if X.statePower j = 0 then |(X.clockPower j : ℝ)|
    else |(X.statePower j : ℝ)| * δ
  have hv (j : Fin X.count) : 0 < v j := by
    dsimp only [v]
    split_ifs with h0 h1
    · exact zero_lt_one
    · exact abs_pos.mpr (by exact_mod_cast h0)
    · exact mul_pos (abs_pos.mpr (by exact_mod_cast h1)) hδ
  obtain ⟨margin, hm, hb⟩ := finite_positive_floor v hv
  refine ⟨margin, hm, fun c hc j hj => ?_⟩
  by_cases hs : X.statePower j = 0
  · have hvj : margin ≤ |(X.clockPower j : ℝ)| := by
      simpa only [v, ite_eq_right hj, ite_eq_left hs] using hb j
    simpa only [hs, Rat.cast_zero, zero_mul, add_zero] using hvj
  · have hstep := slope_abs_of_resonanceDistance
      (show (X.statePower j : ℝ) ≠ 0 by exact_mod_cast hs) hδ.le
      (hc j hj hs)
    have hvj : margin ≤ |(X.statePower j : ℝ)| * δ := by
      simpa only [v, ite_eq_right hj, ite_eq_right hs] using hb j
    exact hvj.trans hstep

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem exists_linearAnnulus_small_margin {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : AnnulusForm P ε) :
    ∃ threshold margin : ℝ, 0 < threshold ∧ 0 < margin ∧
      ((∀ x ∈ P.region, |N.amplitude (fun i => x (Fin.castAdd 2 i))| < threshold) →
        ∀ x ∈ P.region, ∀ q, N.profiles.clockPower q ≠ 0 →
          margin ≤ |(N.profiles.clockPower q : ℝ) +
            (N.profiles.statePower q : ℝ) * N.amplitude (fun i => x (Fin.castAdd 2 i))|) := by
  obtain ⟨threshold, margin, ht, hm, hb⟩ := exists_profileRateMargins N.profiles
  exact ⟨threshold, margin, ht, hm, fun hsmall x hx q hq => hb _ (hsmall x hx) q hq⟩

theorem linearAnnulus_away_margin {P : ScalarIdentityPiece A} {ε δ : ℝ}
    (N : AnnulusForm P ε) (hδ : 0 < δ)
    (hsep : ∀ x ∈ P.region, ∀ j, N.profiles.clockPower j ≠ 0 →
      N.profiles.statePower j ≠ 0 →
      δ ≤ |N.amplitude (fun i => x (Fin.castAdd 2 i)) +
        (N.profiles.clockPower j : ℝ) / (N.profiles.statePower j : ℝ)|) :
    ∃ margin : ℝ, 0 < margin ∧
      ∀ x ∈ P.region, ∀ q, N.profiles.clockPower q ≠ 0 →
        margin ≤ |(N.profiles.clockPower q : ℝ) +
          (N.profiles.statePower q : ℝ) *
            N.amplitude (fun i => x (Fin.castAdd 2 i))| := by
  obtain ⟨margin, hm, hb⟩ := exists_profileAwayMargin N.profiles hδ
  exact ⟨margin, hm, fun x hx q hq => hb _ (fun j hj hs => hsep x hx j hj hs) q hq⟩

/-- On a state-power-one, time-exponent-zero annulus the quotient of the
scalar by the state is the amplitude times the normalized factor.
Source: 09-subdivision.tex:591–612. -/
theorem linearAnnulus_observed_eq {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : AnnulusForm P ε) (hs : N.statePower = 1) (ht : N.clockPower = 0)
    {x : Space (a + 2)} (hx : x ∈ P.region) :
    P.scalar (fun j : Fin a => x (Fin.castAdd 2 j)) (P.coordinate x) / (P.coordinate x).2 =
      N.amplitude (fun j : Fin a => x (Fin.castAdd 2 j)) *
        N.factor.value (fun j : Fin a => x (Fin.castAdd 2 j))
          (N.profiles.value (fun j : Fin a => x (Fin.castAdd 2 j))
            (P.coordinate x).1 (P.coordinate x).2) 0 := by
  have hid := N.identity x hx
  simp only [hs, ht, Rat.cast_zero, zpow_one, Real.rpow_eq_pow, Real.rpow_zero, mul_one] at hid
  have hz : (P.coordinate x).2 ≠ 0 := ne_of_gt (N.positive_state x hx)
  rw [hid, mul_assoc]
  field_simp

theorem AnnulusForm.factor_near_one {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : AnnulusForm P ε) {x : Space (a + 2)} (hx : x ∈ P.region) :
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    |N.factor.value p (N.profiles.value p (P.coordinate x).1 (P.coordinate x).2) 0 - 1| < ε := by
  have hb := (N.bounds x hx).2.2
  have hnonneg : 0 ≤ |∑ j, (N.profiles.statePower j : ℝ) *
      N.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 (P.coordinate x).2 j *
      fderiv ℝ (fun Y => N.factor.value (fun i => x (Fin.castAdd 2 i)) Y 0)
        (N.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1
          (P.coordinate x).2) (Pi.single j 1)| := abs_nonneg _
  linarith

theorem observed_amplitude_gap {A F η : ℝ} (_hη : 0 ≤ η) (hF : |F - 1| ≤ η) :
    |A - A * F| ≤ |A| * η := by
  have heq : A - A * F = A * (1 - F) := by ring
  rw [heq, abs_mul, abs_sub_comm (1 : ℝ) F]
  exact mul_le_mul_of_nonneg_left hF (abs_nonneg A)

/-- An observed ratio sufficiently far from a resonance forces the amplitude
itself at least `δ` away from that resonance. Source: 09-subdivision.tex:613–635. -/
theorem amplitude_separated_of_observed {A F φ α η δ : ℝ} (hη : 0 ≤ η)
    (hF : |F - 1| ≤ η) (hφ : φ = A * F)
    (hsep : |α| * η + δ * (1 + η) ≤ |φ - α|) : δ ≤ |A - α| := by
  have hgap : |A - φ| ≤ |A| * η := by
    simpa only [hφ] using observed_amplitude_gap hη hF
  have hA : |A| ≤ |α| + |A - α| := by
    have hsum : A = α + (A - α) := by ring
    exact (congrArg abs hsum).trans_le (abs_add_le α (A - α))
  have htri : |φ - α| ≤ |A - α| + |A - φ| := by
    have hsub : φ - α = (A - α) + (φ - A) := by rw [hφ]; ring
    exact (congrArg abs hsub).trans_le
      (by simpa only [abs_sub_comm φ A] using abs_add_le (A - α) (φ - A))
  have hupper : |φ - α| ≤ |α| * η + |A - α| * (1 + η) := by
    nlinarith [hgap, htri, hA]
  by_contra hlt
  have hd : |A - α| < δ := lt_of_not_ge hlt
  have hpos : 0 < 1 + η := by linarith
  have hprod : |A - α| * (1 + η) < δ * (1 + η) := mul_lt_mul_of_pos_right hd hpos
  have hshift : |α| * η + |A - α| * (1 + η) < |α| * η + δ * (1 + η) := by
    linarith
  exact absurd hsep (not_le_of_gt (lt_of_le_of_lt hupper hshift))

/-- Inside an observed resonance neighborhood, amplitude stays controlled
when the factor is within distance `η < 1` of 1.
Source: 09-subdivision.tex:613–635. -/
theorem amplitude_near_of_observed {A F φ α η ρ : ℝ} (hη : 0 ≤ η) (hη1 : η < 1)
    (hF : |F - 1| ≤ η) (hφ : φ = A * F) (hnear : |φ - α| ≤ ρ) :
    |A - α| ≤ (ρ + |α| * η) / (1 - η) := by
  have hgap : |A - φ| ≤ |A| * η := by
    simpa only [hφ] using observed_amplitude_gap hη hF
  have hA : |A| ≤ |α| + |A - α| := by
    have hsum : A = α + (A - α) := by ring
    exact (congrArg abs hsum).trans_le (abs_add_le α (A - α))
  have hrev : |A - α| - |A - φ| ≤ |φ - α| := by
    have hsub : (A - α) - (A - φ) = φ - α := by rw [hφ]; ring
    simpa only [hsub] using abs_sub_abs_le_abs_sub (A - α) (A - φ)
  have hden : 0 < 1 - η := by linarith
  have hcoeff : |A - α| * (1 - η) ≤ ρ + |α| * η := by
    nlinarith [hgap, hA, hrev, hnear]
  rw [le_div_iff₀ hden]
  exact hcoeff

/-- The same analytic data remain an annulus on any subpiece with the same
coordinate and scalar. -/
def AnnulusForm.restrict {P Q : ScalarIdentityPiece A} {ε : ℝ}
    (N : AnnulusForm P ε) (hsub : Q.region ⊆ P.region)
    (hcoord : Q.coordinate = P.coordinate) (hscalar : Q.scalar = P.scalar) :
    AnnulusForm Q ε where
  profiles := N.profiles
  factor := N.factor
  amplitude := N.amplitude
  clockPower := N.clockPower
  statePower := N.statePower
  amplitude_nonzero x hx := N.amplitude_nonzero x (hsub hx)
  positive_state x hx := by simpa only [hcoord] using N.positive_state x (hsub hx)
  normalized := N.normalized
  profile_only := N.profile_only
  bounds x hx := by simpa only [hcoord] using N.bounds x (hsub hx)
  identity x hx := by simpa only [hcoord, hscalar] using N.identity x (hsub hx)

/-- A terminal cover whose every linear annulus already has a positive rate
margin is a resonance subdivision at the same tolerance, with no weighting.
Source: 09-subdivision.tex:597–635. -/
theorem resonant_scalar_redo_of_linear_margins (S : ScalarCover A) (ε : ℝ)
    (hε : 0 < ε) (hS : S.TerminalForms ε)
    (hmargin : ∀ j (N : AnnulusForm (S.piece j) ε),
      N.statePower = 1 → N.clockPower = 0 →
      ∃ margin : ℝ, 0 < margin ∧
        ∀ x ∈ (S.piece j).region, ∀ q, N.profiles.clockPower q ≠ 0 →
          margin ≤ |(N.profiles.clockPower q : ℝ) +
            (N.profiles.statePower q : ℝ) *
              N.amplitude (fun i => x (Fin.castAdd 2 i))|) :
    ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε ∧ Nonempty (ResonanceSubdivision S ε') := by
  classical
  have hwitness (j : Fin S.count) :
      Nonempty (PSum (PLift (∀ x ∈ (S.piece j).region,
        (S.piece j).scalar (fun i => x (Fin.castAdd 2 i)) ((S.piece j).coordinate x) = 0))
        (PSum (TerminalBoxForm (S.piece j) ε) (AnnulusForm (S.piece j) ε))) := by
    rcases hS j with hz | hb | ha
    · exact ⟨PSum.inl ⟨hz⟩⟩
    · exact ⟨PSum.inr (PSum.inl hb.some)⟩
    · exact ⟨PSum.inr (PSum.inr ha.some)⟩
  let witness (j : Fin S.count) := Classical.choice (hwitness j)
  let selected (j : Fin S.count) : Option (AnnulusForm (S.piece j) ε) :=
    match witness j with
    | PSum.inr (PSum.inr N) => some N
    | _ => none
  let margin (j : Fin S.count) : ℝ :=
    match selected j with
    | some N =>
        if h1 : N.statePower = 1 then
          if h0 : N.clockPower = 0 then (hmargin j N h1 h0).choose else 1
        else 1
    | none => 1
  have hmargin_pos : ∀ j, 0 < margin j := by
    intro j
    match hsel : selected j with
    | none => simp only [margin, hsel, zero_lt_one]
    | some N =>
        by_cases h1 : N.statePower = 1
        · by_cases h0 : N.clockPower = 0
          · have hspec := (hmargin j N h1 h0).choose_spec
            simpa only [margin, hsel, h1, h0, dite_true] using hspec.1
          · simp only [margin, hsel, h1, h0, dite_true, dite_false, zero_lt_one]
        · simp only [margin, hsel, h1, dite_false, zero_lt_one]
  have hother : ∀ j, selected j = none →
      (∀ x ∈ (S.piece j).region,
        (S.piece j).scalar (fun i => x (Fin.castAdd 2 i)) ((S.piece j).coordinate x) = 0) ∨
          Nonempty (TerminalBoxForm (S.piece j) ε) := by
    intro j hnone
    cases hw : witness j with
    | inl z =>
        exact Or.inl z.down
    | inr w =>
        cases w with
        | inl B => exact Or.inr ⟨B⟩
        | inr N =>
            simp only [selected, hw] at hnone
            cases hnone
  have hrates : ∀ j (N : AnnulusForm (S.piece j) ε), selected j = some N →
      N.statePower = 1 → N.clockPower = 0 →
      ∀ x ∈ (S.piece j).region, ∀ q, N.profiles.clockPower q ≠ 0 →
        margin j ≤ |(N.profiles.clockPower q : ℝ) +
          (N.profiles.statePower q : ℝ) *
            N.amplitude (fun i => x (Fin.castAdd 2 i))| := by
    intro j N hsel hs ht x hx q hq
    have hspec := (hmargin j N hs ht).choose_spec
    simpa only [margin, hsel, hs, ht, dite_true] using hspec.2 x hx q hq
  exact ⟨ε, hε, le_rfl, resonanceSubdivision_of_margins S ε hS selected hother
    margin hmargin_pos hrates⟩

#print axioms slope_abs_of_resonanceDistance
#print axioms exists_profileAwayMargin
#print axioms exists_linearAnnulus_small_margin
#print axioms linearAnnulus_away_margin
#print axioms linearAnnulus_observed_eq
#print axioms AnnulusForm.factor_near_one
#print axioms observed_amplitude_gap
#print axioms amplitude_separated_of_observed
#print axioms amplitude_near_of_observed
#print axioms AnnulusForm.restrict
#print axioms resonant_scalar_redo_of_linear_margins

end Hilbert16.ResonantRedo
