import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame2
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame3
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame4
import Hilbert16.Blueprint.Terminal.Smallness.FramedScalarCover
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
/-! # Larger tolerances keep a framed scalar cover -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint

/-- A terminal box at a tolerance remains a terminal box at every larger
tolerance. Profile smallness and the root gap only get weaker.
Source: 09-subdivision.tex:365–401. -/
def terminalBoxForm_of_le {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {η ε : ℝ} (hle : η ≤ ε) (N : TerminalBoxForm P η) :
    TerminalBoxForm P ε where
  profiles := N.profiles
  pure_time := N.pure_time
  factor := N.factor
  amplitude := N.amplitude
  amplitude_positive := N.amplitude_positive
  clockPower := N.clockPower
  profile_small := fun x hx j => lt_of_lt_of_le (N.profile_small x hx j) hle
  room := N.room
  identity := N.identity
  alternative := by
    rcases N.alternative with hnozero | ⟨root, c, hc, hroot, hprofile⟩
    · exact Or.inl hnozero
    · refine Or.inr ⟨root, c, hc, ?_, hprofile⟩
      intro x hx
      have hx' := hroot x hx
      dsimp only at hx'
      exact ⟨hx'.1, hx'.2.1, lt_of_lt_of_le hx'.2.2.1 hle, hx'.2.2.2.1, hx'.2.2.2.2⟩

/-- An annulus at a tolerance remains an annulus at every larger tolerance.
The profile bound and the logarithmic-derivative error only get weaker.
Source: 09-subdivision.tex:233–254. -/
def annulusForm_of_le {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {η ε : ℝ} (hle : η ≤ ε) (N : AnnulusForm P η) :
    AnnulusForm P ε where
  profiles := N.profiles
  factor := N.factor
  amplitude := N.amplitude
  clockPower := N.clockPower
  statePower := N.statePower
  amplitude_nonzero := N.amplitude_nonzero
  positive_state := N.positive_state
  normalized := N.normalized
  profile_only := N.profile_only
  bounds := by
    intro x hx
    have hb := N.bounds x hx
    dsimp only at hb
    exact ⟨fun j => lt_of_lt_of_le (hb.1 j) hle, hb.2.1, lt_of_lt_of_le hb.2.2 hle⟩
  identity := N.identity

theorem terminalBoxForm_of_le_fits {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {η ε : ℝ} {F : TerminalAnalyticFrame} (hle : η ≤ ε)
    (N : TerminalBoxForm P η) (hfit : N.FitsFrame F) :
    (terminalBoxForm_of_le hle N).FitsFrame F := by
  obtain ⟨hprofiles, hfactor, hclock, halt⟩ := hfit
  refine ⟨hprofiles, hfactor, hclock, ?_⟩
  rcases halt with ⟨center, hcenter⟩ | ⟨root, hroot, hprofile⟩
  · refine Or.inl ⟨center, ?_⟩
    intro x hx
    obtain ⟨hclose, hmargin⟩ := hcenter x hx
    exact ⟨lt_of_lt_of_le hclose hle, hmargin⟩
  · refine Or.inr ⟨root, ?_, hprofile⟩
    intro x hx
    have hx' := hroot x hx
    dsimp only at hx'
    exact ⟨hx'.1, hx'.2.1, lt_of_lt_of_le hx'.2.2.1 hle, hx'.2.2.2.1, hx'.2.2.2.2⟩

theorem annulusForm_of_le_fits {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {η ε : ℝ} {F : TerminalAnalyticFrame} (hle : η ≤ ε)
    (N : AnnulusForm P η) (hfit : N.FitsFrame F) :
    (annulusForm_of_le hle N).FitsFrame F := by
  obtain ⟨hprofiles, hfactor, hclock, hstate, hrate⟩ := hfit
  exact ⟨hprofiles, hfactor, hclock, hstate, hrate⟩

/-- Once a cover is framed at one positive tolerance, the same pieces and the
same frame remain framed at every larger tolerance. -/
theorem framedScalarCover_of_le {d a : ℕ} {A : PolynomialFieldFamily d a}
    {S : ScalarCover A} {F : TerminalAnalyticFrame} {η ε : ℝ} (hle : η ≤ ε)
    (C : FramedScalarCover S F η) : Nonempty (FramedScalarCover S F ε) := by
  let box' : ∀ j, Option (TerminalBoxForm (S.piece j) ε) :=
    fun j => (C.box j).map (terminalBoxForm_of_le hle)
  let annulus' : ∀ j, Option (AnnulusForm (S.piece j) ε) :=
    fun j => (C.annulus j).map (annulusForm_of_le hle)
  refine ⟨{
    box := box'
    annulus := annulus'
    zero := ?_
    box_fits := ?_
    box_atlas := ?_
    annulus_fits := ?_
    annulus_atlas := ?_
    box_amplitude := ?_
    annulus_amplitude := ?_
  }⟩
  · intro j hbox hann
    have hbox0 : C.box j = none := by
      unfold box' at hbox
      cases hC : C.box j with
      | none => rfl
      | some N =>
        exfalso
        rw [hC, Option.map_some] at hbox
        exact Option.some_ne_none _ hbox
    have hann0 : C.annulus j = none := by
      unfold annulus' at hann
      cases hC : C.annulus j with
      | none => rfl
      | some N =>
        exfalso
        rw [hC, Option.map_some] at hann
        exact Option.some_ne_none _ hann
    exact C.zero j hbox0 hann0
  · intro j N' hsome
    unfold box' at hsome
    cases hC : C.box j with
    | none =>
      rw [hC] at hsome
      exact absurd hsome (Option.some_ne_none N').symm
    | some N =>
      have hfit := C.box_fits j N hC
      rw [hC, Option.map_some] at hsome
      injection hsome with hsome
      subst hsome
      exact terminalBoxForm_of_le_fits hle N hfit
  · intro j N' hsome
    unfold box' at hsome
    cases hC : C.box j with
    | none =>
      rw [hC] at hsome
      exact absurd hsome (Option.some_ne_none N').symm
    | some N =>
      exact C.box_atlas j N hC
  · intro j N' hsome
    unfold annulus' at hsome
    cases hC : C.annulus j with
    | none =>
      rw [hC] at hsome
      exact absurd hsome (Option.some_ne_none N').symm
    | some N =>
      have hfit := C.annulus_fits j N hC
      rw [hC, Option.map_some] at hsome
      injection hsome with hsome
      subst hsome
      exact annulusForm_of_le_fits hle N hfit
  · intro j N' hsome
    unfold annulus' at hsome
    cases hC : C.annulus j with
    | none =>
      rw [hC] at hsome
      exact absurd hsome (Option.some_ne_none N').symm
    | some N =>
      exact C.annulus_atlas j N hC
  · intro j N' hsome
    unfold box' at hsome
    cases hC : C.box j with
    | none =>
      rw [hC] at hsome
      exact absurd hsome (Option.some_ne_none N').symm
    | some N =>
      have hamp := C.box_amplitude j N hC
      rw [hC, Option.map_some] at hsome
      injection hsome with hsome
      subst hsome
      exact hamp
  · intro j N' hsome
    unfold annulus' at hsome
    cases hC : C.annulus j with
    | none =>
      rw [hC] at hsome
      exact absurd hsome (Option.some_ne_none N').symm
    | some N =>
      have hamp := C.annulus_amplitude j N hC
      rw [hC, Option.map_some] at hsome
      injection hsome with hsome
      subst hsome
      exact hamp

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

/-- An annulus fits the frame when its exponents and factor fit and the
resonant linear case carries the frame's rate margin.
Source: 09-subdivision.tex:597–650. -/
theorem annulusForm_fits {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {ε : ℝ} {F : TerminalAnalyticFrame}
    (N : AnnulusForm P ε) (hprofiles : N.profiles.FitsFrame F)
    (hfactor : N.factor.FitsFrame F) (hclock : N.clockPower ∈ F.clockPowers)
    (hstate : N.statePower ∈ F.statePowers)
    (hrate : N.statePower = 1 → N.clockPower = 0 → ∀ x ∈ P.region, ∀ j,
      N.profiles.clockPower j ≠ 0 → F.rateMargin ≤
        |(N.profiles.clockPower j : ℝ) + (N.profiles.statePower j : ℝ) *
          N.amplitude (fun i => x (Fin.castAdd 2 i))|) : N.FitsFrame F :=
  ⟨hprofiles, hfactor, hclock, hstate, hrate⟩

#print axioms scalarRootProfileRoom_anti
#print axioms scalarRootProfileRoom_restrict
#print axioms terminalBoxForm_fits_of_root
#print axioms terminalBoxForm_fits_of_nozero
#print axioms annulusForm_fits
#print axioms terminalBoxForm_of_le
#print axioms annulusForm_of_le
#print axioms terminalBoxForm_of_le_fits
#print axioms annulusForm_of_le_fits
#print axioms framedScalarCover_of_le

end Hilbert16.TerminalModels
