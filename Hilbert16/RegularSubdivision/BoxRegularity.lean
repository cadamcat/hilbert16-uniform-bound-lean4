import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.Covers.Certified
import Hilbert16.Blueprint.Subdivision.Covers.RootStateRoom
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.RegularRoomSubdivision
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.TerminalBoxRestriction
import Hilbert16.ScalarSubdivision.TerminalPieceRestriction
/-! # Terminal boxes with state rooms

A piece carries a terminal box with state room when it has a terminal box
form whose alternative is a nonvanishing lower bound or a simple root with
its state room. Restrictions to open physical subregions in the same chart
keep this property. Source: 09-subdivision.tex:365–401.
-/

noncomputable section

namespace Hilbert16.RegularSubdivision

open Set Hilbert16.Blueprint Hilbert16.ScalarSubdivision

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A terminal box form with a state room for its simple root. -/
def RegBox (P : ScalarIdentityPiece A) (ε : ℝ) : Prop :=
  ∃ N : TerminalBoxForm P ε, BoxStateRegular N

/-- A nonvanishing terminal box has a state room vacuously. -/
theorem regBox_of_nozero {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    {c : ℝ} (hc : 0 < c)
    (hbound : ∀ x ∈ P.region,
      c ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
        (P.coordinate x).2|) :
    RegBox P ε :=
  ⟨N, Or.inl ⟨c, hc, hbound⟩⟩

/-- The state room of a terminal box survives restriction to an open
physical subregion in the same chart. -/
theorem BoxStateRegular.restrictTo {P Q : ScalarIdentityPiece A} {ε : ℝ}
    {N : TerminalBoxForm P ε} (hN : BoxStateRegular N)
    (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
    (hscalar : Q.scalar = P.scalar) :
    BoxStateRegular (Hilbert16.ScalarSubdivision.TerminalBoxForm.restrictTo N hsub hcoord hscalar) := by
  rcases hN with ⟨c, hc, hb⟩ | ⟨root, c, hc, hb, ⟨r, hr, hprof⟩, hroom⟩
  · refine Or.inl ⟨c, hc, fun x hx => ?_⟩
    have h := hb x (hsub hx)
    rw [← hcoord] at h
    exact h
  · refine Or.inr ⟨root, c, hc, fun x hx => ?_, ⟨r, hr, fun x hx => ?_⟩, fun x hx => ?_⟩
    · have h := hb x (hsub hx)
      rw [← hcoord] at h
      exact h
    · have h := hprof x (hsub hx)
      rw [← hcoord] at h
      exact h
    · have h := hroom x (hsub hx)
      rw [← hcoord] at h
      exact h

/-- A terminal box with state room restricts to an open physical subregion in
the same chart. -/
theorem RegBox.restrictTo {P Q : ScalarIdentityPiece A} {ε : ℝ} (h : RegBox P ε)
    (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
    (hscalar : Q.scalar = P.scalar) : RegBox Q ε := by
  obtain ⟨N, hN⟩ := h
  exact ⟨_, hN.restrictTo hsub hcoord hscalar⟩

/-- A monomial annulus whose ordinary inputs and profile coefficients are
definable on the piece, and which is not linear with time exponent zero.
Source: 09-subdivision.tex:50–67,233–269,556–558. -/
def RegAnn (P : ScalarIdentityPiece A) (ε : ℝ) : Prop :=
  ∃ N : AnnulusForm P ε,
    (∀ k, Preparation.GloballySubanalyticOn P.region
      (fun x => N.factor.ordinary (fun i => x (Fin.castAdd 2 i)) k)) ∧
    (∀ j, Preparation.GloballySubanalyticOn P.region
      (fun x => N.profiles.coefficient j (fun i => x (Fin.castAdd 2 i)))) ∧
    (N.statePower = 1 → N.clockPower ≠ 0)

/-- A regular annulus restricts to an open physical subregion in the same
chart. -/
theorem RegAnn.restrictTo {P Q : ScalarIdentityPiece A} {ε : ℝ} (h : RegAnn P ε)
    (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
    (hscalar : Q.scalar = P.scalar) : RegAnn Q ε := by
  obtain ⟨N, ho, hc, hlin⟩ := h
  exact ⟨Hilbert16.ScalarSubdivision.AnnulusForm.restrictTo N hsub hcoord hscalar,
    fun k => Hilbert16.ScalarSubdivision.globallySubanalyticOn_mono (ho k) Q.region_definable hsub,
    fun j => Hilbert16.ScalarSubdivision.globallySubanalyticOn_mono (hc j) Q.region_definable hsub,
    hlin⟩

/-- A monomial annulus whose ordinary inputs and profile coefficients are
definable on the piece. Source: 09-subdivision.tex:50–67,233–269. -/
def DefAnn (P : ScalarIdentityPiece A) (ε : ℝ) : Prop :=
  ∃ N : AnnulusForm P ε,
    (∀ k, Preparation.GloballySubanalyticOn P.region
      (fun x => N.factor.ordinary (fun i => x (Fin.castAdd 2 i)) k)) ∧
    (∀ j, Preparation.GloballySubanalyticOn P.region
      (fun x => N.profiles.coefficient j (fun i => x (Fin.castAdd 2 i))))

theorem DefAnn.of_regAnn {P : ScalarIdentityPiece A} {ε : ℝ} (h : RegAnn P ε) : DefAnn P ε := by
  obtain ⟨N, ho, hc, -⟩ := h
  exact ⟨N, ho, hc⟩

/-- An annulus with definable data whose linear zero-time branch has profile
exponents in `L` and lies, in the same chart, inside a piece of the family
`W`. Source: 09-subdivision.tex:207–269,556–558. -/
def TagAnn (P : ScalarIdentityPiece A) (ε : ℝ) (W : Set (ScalarIdentityPiece A))
    (L : Set (ℚ × ℚ)) : Prop :=
  ∃ N : AnnulusForm P ε,
    (∀ k, Preparation.GloballySubanalyticOn P.region
      (fun x => N.factor.ordinary (fun i => x (Fin.castAdd 2 i)) k)) ∧
    (∀ j, Preparation.GloballySubanalyticOn P.region
      (fun x => N.profiles.coefficient j (fun i => x (Fin.castAdd 2 i)))) ∧
    (N.statePower = 1 → N.clockPower = 0 →
      (∀ j, (N.profiles.clockPower j, N.profiles.statePower j) ∈ L) ∧
      (∀ x ∈ P.region,
        let p := fun i : Fin a => x (Fin.castAdd 2 i)
        let X := N.profiles.value p (P.coordinate x).1 (P.coordinate x).2
        |∑ j, (N.profiles.clockPower j : ℝ) * X j *
          fderiv ℝ (fun Y => N.factor.value p Y 0) X (Pi.single j 1)| < ε) ∧
      ∃ Q ∈ W, P.region ⊆ Q.region ∧ P.coordinate = Q.coordinate ∧ P.scalar = Q.scalar)

theorem TagAnn.mono {P : ScalarIdentityPiece A} {ε : ℝ} {W W' : Set (ScalarIdentityPiece A)}
    {L L' : Set (ℚ × ℚ)} (h : TagAnn P ε W L) (hW : W ⊆ W') (hL : L ⊆ L') :
    TagAnn P ε W' L' := by
  obtain ⟨N, ho, hc, hlin⟩ := h
  refine ⟨N, ho, hc, fun hs ht => ?_⟩
  obtain ⟨hexp, hclock, Q, hQ, hsub, hcoord, hscalar⟩ := hlin hs ht
  exact ⟨fun j => hL (hexp j), hclock, Q, hW hQ, hsub, hcoord, hscalar⟩

theorem TagAnn.defAnn {P : ScalarIdentityPiece A} {ε : ℝ} {W : Set (ScalarIdentityPiece A)}
    {L : Set (ℚ × ℚ)} (h : TagAnn P ε W L) : DefAnn P ε := by
  obtain ⟨N, ho, hc, -⟩ := h
  exact ⟨N, ho, hc⟩

end Hilbert16.RegularSubdivision
