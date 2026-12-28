import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame3
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame4
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.Preparation.DefinableComposition
import Hilbert16.Preparation.DefinableFunctions
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.BoxRecursion
import Hilbert16.ScalarSubdivision.CoverAssembly
/-! # One analytic frame for every later tolerance on one piece

A piece has a later frame when one finite analytic frame is fixed first,
and then every smaller tolerance admits a finite physical subdivision of
the piece whose subpieces carry framed terminal alternatives: a constant
state, a terminal box, or an annulus.
Source: 09-subdivision.tex:115–145,365–401,746–795.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.ScalarSubdivision

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The frame `G` accepts every form accepted by `F`: larger exponent
lists and count bounds, a larger analytic bound, and smaller room and
margins. -/
structure FrameCoarser (F G : TerminalAnalyticFrame) : Prop where
  clock : F.clockPowers ⊆ G.clockPowers
  state : F.statePowers ⊆ G.statePowers
  profile : F.profilePowers ⊆ G.profilePowers
  count : F.profileCountBound ≤ G.profileCountBound
  arguments : F.argumentCountBound ≤ G.argumentCountBound
  analytic : F.analyticBound ≤ G.analyticBound
  room : G.room ≤ F.room
  regular : G.regularMargin ≤ F.regularMargin
  rate : G.rateMargin ≤ F.rateMargin

/-- A framed terminal alternative on one piece at tolerance `η`. A selected
annulus keeps a globally subanalytic parameter amplitude on the piece, as the
prepared annulus data are: its amplitude is a rate and is never renormalized.
Source: 09-subdivision.tex:50–67,233–254. -/
def FramedPieceForm (Q : ScalarIdentityPiece A) (F : TerminalAnalyticFrame) (η : ℝ) :
    Prop :=
  ((∀ x ∈ Q.region, Q.scalar (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x) = 0) ∧
    Q.HasLiteralStateAtlas) ∨
    (∃ N : TerminalBoxForm Q η, N.FitsFrame F ∧ Q.HasLiteralChartAtlas) ∨
    (∃ N : AnnulusForm Q η, N.FitsFrame F ∧ Q.HasLiteralChartAtlas ∧
      Preparation.GloballySubanalyticOn Q.region
        (fun x => N.amplitude (fun i => x (Fin.castAdd 2 i))))

/-- A parameter function that is globally subanalytic on all parameters is
globally subanalytic on every piece, read through the parameter coordinates. -/
theorem parameter_definable_on_piece (Q : ScalarIdentityPiece A) {g : Space a → ℝ}
    (hg : Preparation.GloballySubanalyticOn Set.univ g) :
    Preparation.GloballySubanalyticOn Q.region (fun x => g (fun i => x (Fin.castAdd 2 i))) :=
  hg.comp Q.region_definable _
    (fun _ => Preparation.GloballySubanalyticOn.coordinate Q.region_definable _)
    (fun _ _ => Set.mem_univ _)

/-- One frame is fixed before every tolerance `η ≤ ε`; each such tolerance
then admits a finite framed subdivision of the piece.
Source: 09-subdivision.tex:115–145,365–401. -/
def HasLaterFrame (P : ScalarIdentityPiece A) (ε : ℝ) : Prop :=
  ∃ F : TerminalAnalyticFrame, ∀ η : ℝ, 0 < η → η ≤ ε →
    ∃ D : ScalarPieceSubdivision P, ∀ k, FramedPieceForm (D.piece k) F η

/-- A framed terminal alternative whose selected box or annulus also has a
globally subanalytic parameter amplitude on the piece, as all prepared
coefficient data are. Source: 09-subdivision.tex:50–67; 10-terminal.tex:350–356. -/
def DefinableFramedPieceForm (Q : ScalarIdentityPiece A) (F : TerminalAnalyticFrame)
    (η : ℝ) : Prop :=
  ((∀ x ∈ Q.region, Q.scalar (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x) = 0) ∧
    Q.HasLiteralStateAtlas) ∨
    (∃ N : TerminalBoxForm Q η, N.FitsFrame F ∧ Q.HasLiteralChartAtlas ∧
      Preparation.GloballySubanalyticOn Q.region
        (fun x => N.amplitude (fun i => x (Fin.castAdd 2 i)))) ∨
    (∃ N : AnnulusForm Q η, N.FitsFrame F ∧ Q.HasLiteralChartAtlas ∧
      Preparation.GloballySubanalyticOn Q.region
        (fun x => N.amplitude (fun i => x (Fin.castAdd 2 i))))

theorem DefinableFramedPieceForm.toFramedPieceForm {Q : ScalarIdentityPiece A}
    {F : TerminalAnalyticFrame} {η : ℝ} (h : DefinableFramedPieceForm Q F η) :
    FramedPieceForm Q F η := by
  rcases h with hzero | ⟨N, hN, hatlas, -⟩ | ⟨N, hN, hatlas, hamp⟩
  · exact Or.inl hzero
  · exact Or.inr (Or.inl ⟨N, hN, hatlas⟩)
  · exact Or.inr (Or.inr ⟨N, hN, hatlas, hamp⟩)

/-- One frame is fixed before every tolerance `η ≤ ε`; each such tolerance
then admits a finite framed subdivision of the piece whose selected forms
have globally subanalytic amplitudes.
Source: 09-subdivision.tex:50–67,115–145,365–401. -/
def HasDefinableLaterFrame (P : ScalarIdentityPiece A) (ε : ℝ) : Prop :=
  ∃ F : TerminalAnalyticFrame, ∀ η : ℝ, 0 < η → η ≤ ε →
    ∃ D : ScalarPieceSubdivision P, ∀ k, DefinableFramedPieceForm (D.piece k) F η

theorem HasDefinableLaterFrame.toHasLaterFrame {P : ScalarIdentityPiece A} {ε : ℝ}
    (h : HasDefinableLaterFrame P ε) : HasLaterFrame P ε := by
  obtain ⟨F, hF⟩ := h
  refine ⟨F, fun η hη hηε => ?_⟩
  obtain ⟨D, hD⟩ := hF η hη hηε
  exact ⟨D, fun k => (hD k).toFramedPieceForm⟩

/-- The frame with empty exponent lists and unit constants. -/
def unitFrame : TerminalAnalyticFrame where
  clockPowers := ∅
  statePowers := ∅
  profilePowers := ∅
  profileCountBound := 0
  argumentCountBound := 0
  analyticBound := 1
  analyticBound_positive := zero_lt_one
  room := 1
  room_positive := zero_lt_one
  regularMargin := 1
  regularMargin_positive := zero_lt_one
  rateMargin := 1
  rateMargin_positive := zero_lt_one

/-- A constant-state piece keeps its zero alternative for every tolerance.
Source: 09-subdivision.tex:749–757. -/
theorem zero_piece_later_frame {P : ScalarIdentityPiece A} (ε : ℝ)
    (hzero : ∀ x ∈ P.region,
      P.scalar (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) = 0)
    (hatlas : P.HasLiteralStateAtlas) :
    HasLaterFrame P ε :=
  ⟨unitFrame, fun _ _ _ => ⟨identityPieceSubdivision P, fun _ => Or.inl ⟨hzero, hatlas⟩⟩⟩

/-- A constant-state piece keeps its zero alternative for every tolerance;
it selects no box or annulus. Source: 09-subdivision.tex:749–757. -/
theorem zero_piece_definable_later_frame {P : ScalarIdentityPiece A} (ε : ℝ)
    (hzero : ∀ x ∈ P.region,
      P.scalar (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) = 0)
    (hatlas : P.HasLiteralStateAtlas) :
    HasDefinableLaterFrame P ε :=
  ⟨unitFrame, fun _ _ _ => ⟨identityPieceSubdivision P, fun _ => Or.inl ⟨hzero, hatlas⟩⟩⟩

/-- An empty piece is vacuously constant-state with an empty literal state atlas. -/
theorem empty_piece_later_frame {P : ScalarIdentityPiece A} (ε : ℝ)
    (hempty : ∀ x, x ∉ P.region) :
    HasLaterFrame P ε :=
  zero_piece_later_frame ε (fun x hx => False.elim (hempty x hx))
    (ScalarIdentityPiece.HasLiteralStateAtlas.of_empty P hempty)

theorem _root_.Hilbert16.Blueprint.ScalarIdentityPiece.HasLiteralChartAtlas.mono_eq
    {P Q : ScalarIdentityPiece A} (hP : P.HasLiteralChartAtlas)
    (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate) :
    Q.HasLiteralChartAtlas :=
  hP.mono hsub (fun x _ => congrFun hcoord x)

end Hilbert16.TerminalModels
