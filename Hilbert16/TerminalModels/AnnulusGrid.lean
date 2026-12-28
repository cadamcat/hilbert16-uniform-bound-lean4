import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.TerminalModels.AnnulusCharts
/-! # Relative bins along a definable coordinate

Cuts of a piece by strict inequalities between a fiberwise continuous
definable function and definable parameter-only bounds are open definable
subregions. A bounded ratio range is covered by finitely many overlapping
relative bins of a geometric grid.
Source: 09-subdivision.tex:130–146.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The cut of a region by `lo p < f x < hi p`. -/
def cutRegion (U : Set (Space (a + 2))) (f : Space (a + 2) → ℝ) (lo hi : Space a → ℝ) :
    Set (Space (a + 2)) :=
  {x | x ∈ U ∧ lo (fun i => x (Fin.castAdd 2 i)) < f x ∧ f x < hi (fun i => x (Fin.castAdd 2 i))}

theorem cutRegion_subset (U : Set (Space (a + 2))) (f : Space (a + 2) → ℝ)
    (lo hi : Space a → ℝ) : cutRegion U f lo hi ⊆ U := fun _ hx => hx.1

theorem cutRegion_definable {U : Set (Space (a + 2))} (hU : GloballySubanalytic U)
    {f : Space (a + 2) → ℝ} (hf : GloballySubanalyticOn U f) {lo hi : Space a → ℝ}
    (hlo : GloballySubanalyticOn univ lo) (hhi : GloballySubanalyticOn univ hi) :
    GloballySubanalytic (cutRegion U f lo hi) := by
  have h1 := globallySubanalytic_lt (parameter_definable_on hU hlo) hf
  have h2 := globallySubanalytic_lt hf (parameter_definable_on hU hhi)
  convert h1.inter h2 using 1
  ext x
  simp only [cutRegion, mem_ofPred_eq, mem_inter_iff]
  tauto

theorem cutRegion_fiber_open {U : Set (Space (a + 2))}
    (hU : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ U})
    {f : Space (a + 2) → ℝ}
    (hf : ∀ p, ContinuousOn (fun z : Plane => f (Fin.append p (planeCoordinates z)))
      {z | Fin.append p (planeCoordinates z) ∈ U})
    (lo hi : Space a → ℝ) (p : Space a) :
    IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ cutRegion U f lo hi} := by
  have hp : ∀ z : Plane, (fun i => (Fin.append p (planeCoordinates z) : Space (a + 2))
      (Fin.castAdd 2 i)) = p := fun z => by funext i; simp [Fin.append_left]
  have h := (hf p).isOpen_inter_preimage (hU p) (isOpen_Ioo (a := lo p) (b := hi p))
  convert h using 1
  ext z
  simp only [cutRegion, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioo, hp]

/-- The cut of a region by `lo p < f x`. -/
def cutAbove (U : Set (Space (a + 2))) (f : Space (a + 2) → ℝ) (lo : Space a → ℝ) :
    Set (Space (a + 2)) :=
  {x | x ∈ U ∧ lo (fun i => x (Fin.castAdd 2 i)) < f x}

theorem cutAbove_subset (U : Set (Space (a + 2))) (f : Space (a + 2) → ℝ) (lo : Space a → ℝ) :
    cutAbove U f lo ⊆ U := fun _ hx => hx.1

theorem cutAbove_definable {U : Set (Space (a + 2))} (hU : GloballySubanalytic U)
    {f : Space (a + 2) → ℝ} (hf : GloballySubanalyticOn U f) {lo : Space a → ℝ}
    (hlo : GloballySubanalyticOn univ lo) : GloballySubanalytic (cutAbove U f lo) :=
  globallySubanalytic_lt (parameter_definable_on hU hlo) hf

theorem cutAbove_fiber_open {U : Set (Space (a + 2))}
    (hU : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ U})
    {f : Space (a + 2) → ℝ}
    (hf : ∀ p, ContinuousOn (fun z : Plane => f (Fin.append p (planeCoordinates z)))
      {z | Fin.append p (planeCoordinates z) ∈ U})
    (lo : Space a → ℝ) (p : Space a) :
    IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ cutAbove U f lo} := by
  have hp : ∀ z : Plane, (fun i => (Fin.append p (planeCoordinates z) : Space (a + 2))
      (Fin.castAdd 2 i)) = p := fun z => by funext i; simp [Fin.append_left]
  have h := (hf p).isOpen_inter_preimage (hU p) (isOpen_Ioi (a := lo p))
  convert h using 1
  ext z
  simp only [cutAbove, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi, hp]

/-- Fiberwise continuity of the coordinates of a piece. -/
theorem coordinate_fst_continuousOn (Q : ScalarIdentityPiece A) (p : Space a) :
    ContinuousOn (fun z : Plane => (Q.coordinate (Fin.append p (planeCoordinates z))).1)
      {z | Fin.append p (planeCoordinates z) ∈ Q.region} :=
  fun z hz => (Q.coordinate_analytic p z hz).continuousAt.fst.continuousWithinAt

theorem coordinate_snd_continuousOn (Q : ScalarIdentityPiece A) (p : Space a) :
    ContinuousOn (fun z : Plane => (Q.coordinate (Fin.append p (planeCoordinates z))).2)
      {z | Fin.append p (planeCoordinates z) ∈ Q.region} :=
  fun z hz => (Q.coordinate_analytic p z hz).continuousAt.snd.continuousWithinAt

theorem coordinate_fst_definable (Q : ScalarIdentityPiece A) :
    GloballySubanalyticOn Q.region (fun x => (Q.coordinate x).1) := by
  simpa using Q.coordinate_definable 0

theorem coordinate_snd_definable (Q : ScalarIdentityPiece A) :
    GloballySubanalyticOn Q.region (fun x => (Q.coordinate x).2) := by
  simpa using Q.coordinate_definable 1

/-- A ratio in `[1, Λ]` lies strictly inside one of finitely many
overlapping geometric bins `(ρ^(n-1), ρ^(n+1))`. -/
theorem exists_grid_bin {ρ Λ : ℝ} (hρ : 1 < ρ) :
    ∃ I : ℕ, ∀ y : ℝ, 1 ≤ y → y ≤ Λ → ∃ n : Fin I, ρ ^ (n : ℕ) / ρ < y ∧ y < ρ ^ (n : ℕ) * ρ := by
  obtain ⟨I, hI⟩ := pow_unbounded_of_one_lt Λ hρ
  refine ⟨I, fun y hy1 hyΛ => ?_⟩
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hy1 hρ
  have hnI : n < I := by
    by_contra h
    have : ρ ^ I ≤ ρ ^ n := pow_le_pow_right₀ hρ.le (not_lt.mp h)
    linarith
  have hρ0 : 0 < ρ := by linarith
  refine ⟨⟨n, hnI⟩, ?_, ?_⟩
  · have h1 : ρ ^ n / ρ < ρ ^ n := div_lt_self (pow_pos hρ0 n) hρ
    simp only
    linarith
  · simpa [pow_succ] using hn2

end Hilbert16.TerminalModels
