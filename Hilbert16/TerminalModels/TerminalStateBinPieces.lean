import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame2
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame4
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.StateBins
import Hilbert16.TerminalModels.TerminalTolerance
/-! # State bins of a terminal box

A terminal box keeps the actual state inside its fixed factor ball. That
interval is covered by finitely many centers of any prescribed width, and
each bin inherits the same box. A nozero lower bound then fits the frame
once the state lies in the center tube.
Source: 09-subdivision.tex:365–390.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.ScalarSubdivision Hilbert16.Blueprint Set Metric

/-- A terminal box passes to any piece that keeps the coordinate and the
scalar and sits inside the old region. Source: 09-subdivision.tex:365–401. -/
def terminalBoxForm_restrict {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P Q : ScalarIdentityPiece A} {ε : ℝ}
    (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
    (hscalar : Q.scalar = P.scalar) (N : TerminalBoxForm P ε) :
    TerminalBoxForm Q ε where
  profiles := N.profiles
  pure_time := N.pure_time
  factor := N.factor
  amplitude := N.amplitude
  amplitude_positive := fun x hx => N.amplitude_positive x (hsub hx)
  clockPower := N.clockPower
  profile_small := fun x hx j => by
    rw [hcoord]
    exact N.profile_small x (hsub hx) j
  room := fun x hx => by
    rw [hcoord]
    exact N.room x (hsub hx)
  identity := fun x hx => by
    rw [hcoord, hscalar]
    exact N.identity x (hsub hx)
  alternative := by
    rcases N.alternative with ⟨c, hc, hbound⟩ | ⟨root, c, hc, hroot, hprofile⟩
    · refine Or.inl ⟨c, hc, fun x hx => ?_⟩
      rw [hcoord]
      exact hbound x (hsub hx)
    · refine Or.inr ⟨root, c, hc, ?_,
        scalarRootProfileRoom_restrict hsub hcoord hprofile⟩
      intro x hx
      rw [hcoord]
      exact hroot x (hsub hx)

/-- The factor ball puts the actual state in a fixed real interval around
the last center coordinate. The interval does not depend on a later width.
Source: 09-subdivision.tex:365–390. -/
theorem terminalBoxForm_state_bound {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    {x : Space (a + 2)} (hx : x ∈ P.region) :
    |(P.coordinate x).2 -
        (N.factor.center (Fin.last (N.factor.ordinaryCount + N.profiles.count))).re|
      < N.factor.radius := by
  let n := N.factor.ordinaryCount + N.profiles.count
  let p := fun j : Fin a => x (Fin.castAdd 2 j)
  let X := N.profiles.value p (P.coordinate x).1 1
  let z := (P.coordinate x).2
  have hball := N.room x hx
  rw [Metric.mem_ball, dist_pi_lt_iff N.factor.radius_positive] at hball
  have hlast := hball (Fin.last n)
  have hidx : Fin.last n = Fin.natAdd n (0 : Fin 1) := Fin.ext (by simp)
  have harg : N.factor.arguments p X z (Fin.last n) = z := by
    unfold ScalarFactor.arguments
    rw [hidx, Fin.append_right]
  have hcomplex : complexify (N.factor.arguments p X z) (Fin.last n) = (z : ℂ) := by
    rw [complexify, harg]
  rw [hcomplex, Complex.dist_eq] at hlast
  exact (real_distance_le_pole_distance z (N.factor.center (Fin.last n))).trans_lt hlast

/-- Finitely many state bins cover a terminal box. Each bin keeps the
coordinate and the scalar, inherits the box, and stays inside its center.
Source: 09-subdivision.tex:365–390. -/
theorem exists_terminalBox_stateBinSubdivision {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ D : ScalarPieceSubdivision P, ∀ k, ∃ c : ℝ,
      D.piece k = stateBinPiece P c δ ∧
        (∀ x ∈ (D.piece k).region, |((D.piece k).coordinate x).2 - c| < δ) ∧
        Nonempty (TerminalBoxForm (D.piece k) ε) := by
  let pole := N.factor.center (Fin.last (N.factor.ordinaryCount + N.profiles.count))
  let lo := pole.re - N.factor.radius
  let hi := pole.re + N.factor.radius
  obtain ⟨q, center, hcover⟩ := exists_finite_real_bins lo hi hδ
  refine ⟨{
    count := q
    piece := fun k => stateBinPiece P (center k) δ
    subset := fun _ _ hx => hx.1
    dense := ?_ }, ?_⟩
  · intro p z hz
    have hstate := terminalBoxForm_state_bound N hz
    have hs : (P.coordinate (Fin.append p (planeCoordinates z))).2 ∈ Icc lo hi := by
      rw [abs_lt] at hstate
      exact ⟨le_of_lt (by linarith), le_of_lt (by linarith)⟩
    obtain ⟨k, hk⟩ := hcover _ hs
    refine mem_iUnion.mpr ⟨k, subset_closure ?_⟩
    change Fin.append p (planeCoordinates z) ∈ (stateBinPiece P (center k) δ).region
    refine ⟨hz, ?_, ?_⟩ <;> linarith [(abs_lt.mp hk).1, (abs_lt.mp hk).2]
  · intro k
    refine ⟨center k, rfl, ?_, ?_⟩
    · intro x hx
      rw [show (stateBinPiece P (center k) δ).coordinate = P.coordinate from rfl]
      exact stateBinRegion_abs P (center k) δ hx
    · exact ⟨terminalBoxForm_restrict (fun _ hx => hx.1) rfl rfl N⟩

/-- On a coordinate-preserving subpiece, a nozero box fits the frame as soon
as the state lies in a parameter-only center tube of the same tolerance.
Source: 09-subdivision.tex:365–390. -/
theorem terminalBox_subpiece_nozero_fits {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P Q : ScalarIdentityPiece A} {ε : ℝ} {F : TerminalAnalyticFrame}
    (N : TerminalBoxForm P ε) (hsub : Q.region ⊆ P.region)
    (hcoord : Q.coordinate = P.coordinate) (hscalar : Q.scalar = P.scalar)
    (hprofiles : N.profiles.FitsFrame F) (hfactor : N.factor.FitsFrame F)
    (hclock : N.clockPower ∈ F.clockPowers) (center : Space a → ℝ)
    (hclose : ∀ x ∈ Q.region,
      |(Q.coordinate x).2 - center (fun i => x (Fin.castAdd 2 i))| < ε)
    {c : ℝ} (hc : F.regularMargin ≤ c)
    (hbound : ∀ x ∈ P.region,
      let p := fun j : Fin a => x (Fin.castAdd 2 j)
      let X := N.profiles.value p (P.coordinate x).1 1
      c ≤ |N.factor.value p X (P.coordinate x).2|) :
    (terminalBoxForm_restrict hsub hcoord hscalar N).FitsFrame F := by
  refine terminalBoxForm_fits_of_nozero (terminalBoxForm_restrict hsub hcoord hscalar N)
    hprofiles hfactor hclock center hclose hc ?_
  intro x hx
  have hb := hbound x (hsub hx)
  dsimp only at hb
  rw [hcoord]
  exact hb

#print axioms terminalBoxForm_restrict
#print axioms terminalBoxForm_state_bound
#print axioms exists_terminalBox_stateBinSubdivision
#print axioms terminalBox_subpiece_nozero_fits

end Hilbert16.TerminalModels
