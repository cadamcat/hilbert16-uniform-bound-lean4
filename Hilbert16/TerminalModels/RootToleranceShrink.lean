import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame2
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame4
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.DefinableComplexProducts
import Hilbert16.ScalarSubdivision.DefinableOperations
import Hilbert16.ScalarSubdivision.DefinablePowers
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.TerminalModels.MixedSignSmall
import Hilbert16.TerminalModels.TerminalTolerance
/-! # A simple-root box on a later subpiece

The derivative margin and the root function are fixed before the later
tolerance. A coordinate-preserving subpiece that already meets the profile
bound and the root gap at that tolerance inherits the box. The same frame
still fits.
Source: 09-subdivision.tex:365–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.ScalarSubdivision Set
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A simple-root box passes to a coordinate-preserving subpiece at a
tolerance that already controls every profile and the root gap. The
derivative margin does not use the later tolerance.
Source: 09-subdivision.tex:365–401. -/
def terminalBoxForm_shrink_root {P Q : ScalarIdentityPiece A} {ε η : ℝ}
    (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
    (hscalar : Q.scalar = P.scalar) (N : TerminalBoxForm P ε)
    (hsmall : ∀ x ∈ Q.region, ∀ j,
      |N.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1 j| < η)
    (root : Space a → Space N.profiles.count → ℝ) (c : ℝ) (hc : 0 < c)
    (hroot : ∀ x ∈ P.region,
      let p := fun j : Fin a => x (Fin.castAdd 2 j)
      let X := N.profiles.value p (P.coordinate x).1 1
      N.factor.value p X (root p X) = 0 ∧
        c ≤ |deriv (N.factor.value p X) (root p X)| ∧
        |(P.coordinate x).2 - root p X| < ε ∧
        N.factor.value p 0 (root p 0) = 0 ∧
        c ≤ |deriv (N.factor.value p 0) (root p 0)|)
    (hclose : ∀ x ∈ Q.region,
      let p := fun j : Fin a => x (Fin.castAdd 2 j)
      let X := N.profiles.value p (P.coordinate x).1 1
      |(P.coordinate x).2 - root p X| < η)
    (hprofile : ScalarRootProfileRoom P N.profiles N.factor root c) :
    TerminalBoxForm Q η where
  profiles := N.profiles
  pure_time := N.pure_time
  factor := N.factor
  amplitude := N.amplitude
  amplitude_positive := fun x hx => N.amplitude_positive x (hsub hx)
  clockPower := N.clockPower
  profile_small := fun x hx j => by
    rw [hcoord]
    exact hsmall x hx j
  room := fun x hx => by
    rw [hcoord]
    exact N.room x (hsub hx)
  identity := fun x hx => by
    rw [hcoord, hscalar]
    exact N.identity x (hsub hx)
  alternative := by
    refine Or.inr ⟨root, c, hc, ?_, scalarRootProfileRoom_restrict hsub hcoord hprofile⟩
    intro x hx
    rw [hcoord]
    have hx' := hroot x (hsub hx)
    dsimp only at hx'
    have hnear := hclose x hx
    dsimp only at hnear
    exact ⟨hx'.1, hx'.2.1, hnear, hx'.2.2.2.1, hx'.2.2.2.2⟩

/-- The shrunk simple-root box fits any frame that already records the
original exponents, the factor room, and a regular margin at most the
derivative margin. Source: 09-subdivision.tex:380–398. -/
theorem terminalBoxForm_shrink_root_fits {P Q : ScalarIdentityPiece A} {ε η : ℝ}
    {F : TerminalAnalyticFrame}
    (hsub : Q.region ⊆ P.region) (hcoord : Q.coordinate = P.coordinate)
    (hscalar : Q.scalar = P.scalar) (N : TerminalBoxForm P ε)
    (hsmall : ∀ x ∈ Q.region, ∀ j,
      |N.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1 j| < η)
    (root : Space a → Space N.profiles.count → ℝ) (c : ℝ) (hc : 0 < c)
    (hroot : ∀ x ∈ P.region,
      let p := fun j : Fin a => x (Fin.castAdd 2 j)
      let X := N.profiles.value p (P.coordinate x).1 1
      N.factor.value p X (root p X) = 0 ∧
        c ≤ |deriv (N.factor.value p X) (root p X)| ∧
        |(P.coordinate x).2 - root p X| < ε ∧
        N.factor.value p 0 (root p 0) = 0 ∧
        c ≤ |deriv (N.factor.value p 0) (root p 0)|)
    (hclose : ∀ x ∈ Q.region,
      let p := fun j : Fin a => x (Fin.castAdd 2 j)
      let X := N.profiles.value p (P.coordinate x).1 1
      |(P.coordinate x).2 - root p X| < η)
    (hprofile : ScalarRootProfileRoom P N.profiles N.factor root c)
    (hprofiles : N.profiles.FitsFrame F) (hfactor : N.factor.FitsFrame F)
    (hclock : N.clockPower ∈ F.clockPowers) (hmargin : F.regularMargin ≤ c) :
    (terminalBoxForm_shrink_root hsub hcoord hscalar N hsmall root c hc hroot
      hclose hprofile).FitsFrame F := by
  refine terminalBoxForm_fits_of_root
    (terminalBoxForm_shrink_root hsub hcoord hscalar N hsmall root c hc hroot hclose hprofile)
    hprofiles hfactor hclock root hmargin ?_
    (scalarRootProfileRoom_restrict hsub hcoord hprofile)
  intro x hx
  rw [hcoord]
  have hx' := hroot x (hsub hx)
  dsimp only at hx'
  have hnear := hclose x hx
  dsimp only at hnear
  exact ⟨hx'.1, hx'.2.1, hnear, hx'.2.2.2.1, hx'.2.2.2.2⟩

/-- The all-small cut of a simple-root box meets a later tolerance on any
legal subset where the root gap is already that small. Profiles on the cut
are below the tolerance, and the original root data fit the frame.
Source: 09-subdivision.tex:113–146,365–401. -/
theorem terminalBoxForm_shrink_root_all_small
    {P : ScalarIdentityPiece A} {ε η : ℝ} {F : TerminalAnalyticFrame}
    (hε : 0 < ε) (hη : 0 < η) (N : TerminalBoxForm P ε)
    (root : Space a → Space N.profiles.count → ℝ) (c : ℝ) (hc : 0 < c)
    (hroot : ∀ x ∈ P.region,
      let p := fun j : Fin a => x (Fin.castAdd 2 j)
      let X := N.profiles.value p (P.coordinate x).1 1
      N.factor.value p X (root p X) = 0 ∧
        c ≤ |deriv (N.factor.value p X) (root p X)| ∧
        |(P.coordinate x).2 - root p X| < ε ∧
        N.factor.value p 0 (root p 0) = 0 ∧
        c ≤ |deriv (N.factor.value p 0) (root p 0)|)
    (U : Set (Space (a + 2))) (hU : U ⊆ mixedSignSmallRegion N η)
    (hopen : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ U})
    (hdef : GloballySubanalytic U)
    (hclose : ∀ x ∈ U,
      let p := fun j : Fin a => x (Fin.castAdd 2 j)
      let X := N.profiles.value p (P.coordinate x).1 1
      |(P.coordinate x).2 - root p X| < η)
    (hprofile : ScalarRootProfileRoom P N.profiles N.factor root c)
    (hprofiles : N.profiles.FitsFrame F) (hfactor : N.factor.FitsFrame F)
    (hclock : N.clockPower ∈ F.clockPowers) (hmargin : F.regularMargin ≤ c) :
    (terminalBoxForm_shrink_root
      (Q := restrictScalarPiece P U (fun _ hx => (hU hx).1) hopen hdef)
      (fun _ hx => (hU hx).1) rfl rfl N
      (fun _ hx j => mixedSignSmall_profile_lt hε hη N (hU hx) j)
      root c hc hroot hclose hprofile).FitsFrame F := by
  let Q := restrictScalarPiece P U (fun _ hx => (hU hx).1) hopen hdef
  exact terminalBoxForm_shrink_root_fits (Q := Q)
    (fun _ hx => (hU hx).1) rfl rfl N
    (fun _ hx j => mixedSignSmall_profile_lt hε hη N (hU hx) j)
    root c hc hroot hclose hprofile hprofiles hfactor hclock hmargin

/-- The original root, read along the chart clock. -/
abbrev rootChart {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    (root : Space a → Space N.profiles.count → ℝ) (x : Space (a + 2)) : ℝ :=
  root (fun i => x (Fin.castAdd 2 i))
    (N.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1)

/-- The all-small cut, further restricted by the later root gap. -/
def rootGapRegion {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    (root : Space a → Space N.profiles.count → ℝ) (η : ℝ) : Set (Space (a + 2)) :=
  {x | x ∈ mixedSignSmallRegion N η ∧ |(P.coordinate x).2 - rootChart N root x| < η}

theorem rootGapRegion_definable {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (root : Space a → Space N.profiles.count → ℝ)
    (hchart : GloballySubanalyticOn P.region (rootChart N root)) (η : ℝ) :
    GloballySubanalytic (rootGapRegion N root η) := by
  let S := mixedSignSmallRegion N η
  have hS : GloballySubanalytic S := mixedSignSmallRegion_definable N η
  have hsub : S ⊆ P.region := fun _ hx => hx.1
  have hchartS : GloballySubanalyticOn S (rootChart N root) :=
    globallySubanalyticOn_mono hchart hS hsub
  have hstate : GloballySubanalyticOn S (fun x => (P.coordinate x).2) := by
    simpa using globallySubanalyticOn_mono (P.coordinate_definable 1) hS hsub
  have hdiff : GloballySubanalyticOn S
      (fun x => (P.coordinate x).2 - rootChart N root x) :=
    globallySubanalyticOn_sub hstate hchartS
  have habs : GloballySubanalyticOn S
      (fun x => |(P.coordinate x).2 - rootChart N root x|) :=
    globallySubanalyticOn_abs hdiff
  have hconst : GloballySubanalyticOn S (fun _ => η) := by
    have h := globallySubanalyticOn_polynomial_operation hS
      (fun _ : Fin 1 => rootChart N root) (fun _ => hchartS) (MvPolynomial.C η)
    simpa using h
  convert globallySubanalytic_lt habs hconst using 1
  ext x
  rfl

theorem rootGapRegion_fiber_open {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (root : Space a → Space N.profiles.count → ℝ) (η : ℝ)
    (hcont : ∀ p, ContinuousOn
      (fun z : Plane => rootChart N root (Fin.append p (planeCoordinates z)))
      {z | Fin.append p (planeCoordinates z) ∈ P.region})
    (p : Space a) :
    IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ rootGapRegion N root η} := by
  let fiber : Set Plane := {z | Fin.append p (planeCoordinates z) ∈ P.region}
  have hstate : ContinuousOn
      (fun z : Plane => (P.coordinate (Fin.append p (planeCoordinates z))).2) fiber :=
    fun z hz => (P.coordinate_analytic p z hz).continuousAt.snd.continuousWithinAt
  have hgap : ContinuousOn
      (fun z : Plane => |(P.coordinate (Fin.append p (planeCoordinates z))).2 -
        rootChart N root (Fin.append p (planeCoordinates z))|) fiber :=
    (hstate.sub (hcont p)).abs
  have hband : IsOpen (fiber ∩
      (fun z : Plane => |(P.coordinate (Fin.append p (planeCoordinates z))).2 -
        rootChart N root (Fin.append p (planeCoordinates z))|) ⁻¹' Iio η) :=
    hgap.isOpen_inter_preimage (P.region_fiber_open p) (isOpen_Iio (a := η))
  have hsmall : IsOpen
      {z | Fin.append p (planeCoordinates z) ∈ mixedSignSmallRegion N η} :=
    mixedSignSmallRegion_fiber_open N η p
  convert hband.inter hsmall using 1
  ext z
  simp only [rootGapRegion, fiber, mem_inter_iff, mem_preimage, mem_Iio, mem_ofPred_eq]
  constructor
  · intro hz
    exact ⟨⟨hz.1.1, hz.2⟩, hz.1⟩
  · intro hz
    exact ⟨hz.2, hz.1.2⟩

/-- A subanalytic root chart that is continuous on each parameter fiber makes
the later root gap a legal subset of the all-small cut. The chart is fixed
before that tolerance. The shrunk box fits the original frame.
Source: 09-subdivision.tex:113–146,365–401. -/
theorem root_gap_all_small_fits {P : ScalarIdentityPiece A} {ε η : ℝ}
    {F : TerminalAnalyticFrame} (hε : 0 < ε) (hη : 0 < η) (N : TerminalBoxForm P ε)
    (root : Space a → Space N.profiles.count → ℝ) (c : ℝ) (hc : 0 < c)
    (hroot : ∀ x ∈ P.region,
      let p := fun j : Fin a => x (Fin.castAdd 2 j)
      let X := N.profiles.value p (P.coordinate x).1 1
      N.factor.value p X (root p X) = 0 ∧
        c ≤ |deriv (N.factor.value p X) (root p X)| ∧
        |(P.coordinate x).2 - root p X| < ε ∧
        N.factor.value p 0 (root p 0) = 0 ∧
        c ≤ |deriv (N.factor.value p 0) (root p 0)|)
    (hchart : GloballySubanalyticOn P.region (rootChart N root))
    (hcont : ∀ p, ContinuousOn
      (fun z : Plane => rootChart N root (Fin.append p (planeCoordinates z)))
      {z | Fin.append p (planeCoordinates z) ∈ P.region})
    (hprofile : ScalarRootProfileRoom P N.profiles N.factor root c)
    (hprofiles : N.profiles.FitsFrame F) (hfactor : N.factor.FitsFrame F)
    (hclock : N.clockPower ∈ F.clockPowers) (hmargin : F.regularMargin ≤ c) :
    (terminalBoxForm_shrink_root
      (Q := restrictScalarPiece P (rootGapRegion N root η)
        (fun _ hx => hx.1.1) (rootGapRegion_fiber_open N root η hcont)
        (rootGapRegion_definable N root hchart η))
      (fun _ hx => hx.1.1) rfl rfl N
      (fun _ hx j => mixedSignSmall_profile_lt hε hη N hx.1 j)
      root c hc hroot (fun _ hx => hx.2) hprofile).FitsFrame F :=
  terminalBoxForm_shrink_root_all_small hε hη N root c hc hroot
    (rootGapRegion N root η) (fun _ hx => hx.1)
    (rootGapRegion_fiber_open N root η hcont)
    (rootGapRegion_definable N root hchart η)
    (fun _ hx => hx.2) hprofile hprofiles hfactor hclock hmargin

#print axioms terminalBoxForm_shrink_root
#print axioms terminalBoxForm_shrink_root_fits
#print axioms terminalBoxForm_shrink_root_all_small
#print axioms rootGapRegion_definable
#print axioms rootGapRegion_fiber_open
#print axioms root_gap_all_small_fits

end Hilbert16.TerminalModels
