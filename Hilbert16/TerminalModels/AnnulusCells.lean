import Hilbert16.Blueprint.Subdivision.Covers.Regular2
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.DefinablePowers
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.TerminalModels.AnnulusCellBin
import Hilbert16.TerminalModels.AnnulusDefs
import Hilbert16.TerminalModels.AnnulusFramed
import Hilbert16.TerminalModels.AnnulusGrid
/-! # Bounded cells of a monomial annulus

On a part of an annulus where the clock and the state both stay within a
fixed ratio of definable parameter-only values, relative bins in the clock
and in the state pin every generator. In the chart of the relative clock
and the relative state each bin is an annulus whose only generators are the
two relative coordinates; its factor is the original factor at the pinned
generators, so one frame serves every ratio and every later tolerance.
Source: 09-subdivision.tex:130–146,233–254.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Bounded cells of an annulus: one frame, fixed before the ratio and the
later tolerance, frames every coordinate-preserving subpiece on which the
clock and the state stay within a fixed ratio of definable parameter-only
values. Source: 09-subdivision.tex:130–146,233–254. -/
theorem annulus_cell_framed {P : ScalarIdentityPiece A} {ε : ℝ} (hε : 0 < ε)
    (hε4 : ε ≤ 1 / 4) (N : AnnulusForm P ε) (hN : N.Regular) (hatlas : P.HasLiteralChartAtlas) :
    ∃ F : TerminalAnalyticFrame, ∀ η : ℝ, 0 < η → η ≤ ε →
      ∀ (Λ : ℝ) (τ₀ z₀ : Space a → ℝ), GloballySubanalyticOn univ τ₀ →
        GloballySubanalyticOn univ z₀ →
        ∀ Q : ScalarIdentityPiece A, Q.region ⊆ P.region → Q.coordinate = P.coordinate →
          Q.scalar = P.scalar → (∀ x ∈ Q.region, CellBounds P Λ τ₀ z₀ x) →
          HasFramedSubdivision Q F η := by
  classical
  obtain ⟨F, θ, hθ, hθ8, hbin⟩ := annulus_cellBin_framed hε4 N hN hatlas
  refine ⟨F, fun η hη hηε Λ τ₀ z₀ hτ₀ hz₀ Q hsub hcoord hscalar hcell => ?_⟩
  have hη1 : η ≤ 1 := by linarith
  set h := θ * η / 3 with hhdef
  have hθη : θ * η ≤ 1 / 8 := (mul_le_of_le_one_right hθ.le hη1).trans hθ8
  have hh : 0 < h := by positivity
  have hh1 : h ≤ 1 := by rw [hhdef]; linarith
  set ρ := 1 + h with hρdef
  have hρ : 1 < ρ := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hρ2 : ρ * ρ ≤ 1 + θ * η := by
    have : h * h ≤ h := mul_le_of_le_one_right hh.le hh1
    rw [hρdef]; nlinarith
  obtain ⟨I, hI⟩ := exists_grid_bin (Λ := Λ) hρ
  let τc : Fin I → Space a → ℝ := fun n p => |τ₀ p| * (ρ ^ (n : ℕ) / ρ)
  let zc : Fin I → Space a → ℝ := fun n p => |z₀ p| * (ρ ^ (n : ℕ) / ρ)
  have hτc : ∀ n, GloballySubanalyticOn univ (τc n) := fun n =>
    globallySubanalyticOn_mul (globallySubanalyticOn_abs hτ₀)
      (GloballySubanalyticOn.const (globallySubanalytic_univ a) _)
  have hzc : ∀ n, GloballySubanalyticOn univ (zc n) := fun n =>
    globallySubanalyticOn_mul (globallySubanalyticOn_abs hz₀)
      (GloballySubanalyticOn.const (globallySubanalytic_univ a) _)
  have hτc2 : ∀ n, GloballySubanalyticOn univ (fun p => τc n p * (ρ * ρ)) := fun n =>
    globallySubanalyticOn_mul (hτc n) (GloballySubanalyticOn.const (globallySubanalytic_univ a) _)
  have hzc2 : ∀ n, GloballySubanalyticOn univ (fun p => zc n p * (ρ * ρ)) := fun n =>
    globallySubanalyticOn_mul (hzc n) (GloballySubanalyticOn.const (globallySubanalytic_univ a) _)
  let V : Fin I → Set (Space (a + 2)) := fun n =>
    cutRegion Q.region (fun x => (Q.coordinate x).1) (τc n) (fun p => τc n p * (ρ * ρ))
  have hVdef : ∀ n, GloballySubanalytic (V n) := fun n =>
    cutRegion_definable Q.region_definable (coordinate_fst_definable Q) (hτc n) (hτc2 n)
  have hVopen : ∀ n p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ V n} := fun n =>
    cutRegion_fiber_open Q.region_fiber_open (coordinate_fst_continuousOn Q) _ _
  let U : Fin I × Fin I → Set (Space (a + 2)) := fun ij =>
    cutRegion (V ij.1) (fun x => (Q.coordinate x).2) (zc ij.2) (fun p => zc ij.2 p * (ρ * ρ))
  have hUsub : ∀ ij, U ij ⊆ Q.region := fun ij =>
    (cutRegion_subset _ _ _ _).trans (cutRegion_subset _ _ _ _)
  have hUdef : ∀ ij, GloballySubanalytic (U ij) := fun ij =>
    cutRegion_definable (hVdef ij.1)
      (globallySubanalyticOn_mono (coordinate_snd_definable Q) (hVdef ij.1)
        (cutRegion_subset _ _ _ _)) (hzc ij.2) (hzc2 ij.2)
  have hUopen : ∀ ij p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ U ij} :=
    fun ij => cutRegion_fiber_open (hVopen ij.1)
      (fun p => (coordinate_snd_continuousOn Q p).mono fun z hz => hz.1) _ _
  let e := (finProdFinEquiv : Fin I × Fin I ≃ Fin (I * I))
  refine hasFramedSubdivision_of_cover (fun k => U (e.symm k)) (fun k => hUsub _)
    (fun k => hUopen _) (fun k => hUdef _) ?_ (fun k => ?_)
  · intro x hx
    obtain ⟨hτ0, hz0, h1, h2, h3, h4⟩ := hcell x hx
    rw [← hcoord] at h1 h2 h3 h4
    set p : Space a := fun i => x (Fin.castAdd 2 i)
    obtain ⟨n, hn1, hn2⟩ := hI ((Q.coordinate x).1 / τ₀ p) ((one_le_div hτ0).mpr h1)
      ((div_le_iff₀ hτ0).mpr (by linarith))
    obtain ⟨m, hm1, hm2⟩ := hI ((Q.coordinate x).2 / z₀ p) ((one_le_div hz0).mpr h3)
      ((div_le_iff₀ hz0).mpr (by linarith))
    refine mem_iUnion.mpr ⟨e (n, m), ?_⟩
    rw [Equiv.symm_apply_apply]
    have hτa : |τ₀ p| = τ₀ p := abs_of_pos hτ0
    have hza : |z₀ p| = z₀ p := abs_of_pos hz0
    rw [lt_div_iff₀ hτ0, div_lt_iff₀ hτ0] at *
    rw [lt_div_iff₀ hz0, div_lt_iff₀ hz0] at *
    refine ⟨⟨hx, ?_, ?_⟩, ?_, ?_⟩
    · show |τ₀ p| * (ρ ^ (n : ℕ) / ρ) < _; rw [hτa]; linarith
    · show _ < |τ₀ p| * (ρ ^ (n : ℕ) / ρ) * (ρ * ρ); rw [hτa]
      have : τ₀ p * (ρ ^ (n : ℕ) / ρ) * (ρ * ρ) = ρ ^ (n : ℕ) * ρ * τ₀ p := by field_simp
      linarith
    · show |z₀ p| * (ρ ^ (m : ℕ) / ρ) < _; rw [hza]; linarith
    · show _ < |z₀ p| * (ρ ^ (m : ℕ) / ρ) * (ρ * ρ); rw [hza]
      have : z₀ p * (ρ ^ (m : ℕ) / ρ) * (ρ * ρ) = ρ ^ (m : ℕ) * ρ * z₀ p := by field_simp
      linarith
  · set ij := e.symm k
    refine hbin η hη hη1 (τc ij.1) (zc ij.2) (hτc ij.1) (hzc ij.2) (U ij)
      ((hUsub ij).trans hsub) (hUopen ij) (hUdef ij) (fun x hx => ?_) _ rfl
    obtain ⟨⟨hxQ, ht1, ht2⟩, hz1, hz2⟩ := hx
    obtain ⟨hτ0, hz0, -, -, -, -⟩ := hcell x hxQ
    rw [← hcoord]
    have hpn : 0 < ρ ^ ((ij.1 : ℕ)) / ρ := by positivity
    have hpm : 0 < ρ ^ ((ij.2 : ℕ)) / ρ := by positivity
    refine ⟨mul_pos (abs_pos.mpr hτ0.ne') hpn, mul_pos (abs_pos.mpr hz0.ne') hpm, ht1, ?_, hz1, ?_⟩
    · have hc : 0 < τc ij.1 (fun i => x (Fin.castAdd 2 i)) := mul_pos (abs_pos.mpr hτ0.ne') hpn
      exact lt_of_lt_of_le ht2 (mul_le_mul_of_nonneg_left hρ2 hc.le)
    · have hc : 0 < zc ij.2 (fun i => x (Fin.castAdd 2 i)) := mul_pos (abs_pos.mpr hz0.ne') hpm
      exact lt_of_lt_of_le hz2 (mul_le_mul_of_nonneg_left hρ2 hc.le)

#print axioms annulus_cell_framed

end Hilbert16.TerminalModels
