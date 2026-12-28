import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
/-! # Selecting the regular derivative direction of the leading germ -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {n : ℕ} {f : Space n → ℝ} {b : Space n}

/-- An analytic function with zero Taylor coefficients on every
line vanishes in a genuine ordinary neighborhood.
Source: `05-elimination.tex:710–718`. -/
theorem vanishes_of_diagonals (hf : AnalyticAt ℝ f b)
    (diag : ∀ (j : ℕ) (v : Space n), iteratedFDeriv ℝ j f b (fun _ => v) = 0) :
    f =ᶠ[𝓝 b] (fun _ => 0) := by
  obtain ⟨_,_,series⟩ := hf
  have shift : Tendsto (fun x : Space n => x - b) (𝓝 b) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 b)).sub (tendsto_const_nhds (x := b))
  filter_upwards [shift.eventually (Metric.eball_mem_nhds _ series.r_pos)] with x hx
  have val := series.hasSum_iteratedFDeriv hx
  simp only [diag, smul_zero, add_sub_cancel] at val
  exact val.unique (hasSum_zero)

/-- The first nonzero homogeneous Taylor term gives a direction,
with all lower-order directional derivatives zero.
Source: `05-elimination.tex:710–718`. -/
theorem first_direction (hf : AnalyticAt ℝ f b) (nonzero : realCoefficientGerm f hf ≠ 0)
    (zero : f b = 0) :
    ∃ (j : ℕ) (v : Space n), v ≠ 0 ∧
      (∀ i ≤ j, ∀ w : Space n, iteratedFDeriv ℝ i f b (fun _ => w) = 0) ∧
      iteratedFDeriv ℝ (j + 1) f b (fun _ => v) ≠ 0 := by
  classical
  have someOrder : ∃ j : ℕ, ∃ v : Space n, iteratedFDeriv ℝ j f b (fun _ => v) ≠ 0 := by
    by_contra! h
    apply nonzero
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [vanishes_of_diagonals hf h] with z hz
    exact (congrArg Complex.ofReal hz).trans Complex.ofReal_zero
  have pos : 0 < Nat.find someOrder := by
    by_contra h
    obtain ⟨v,hv⟩ := Nat.find_spec someOrder
    rw [show Nat.find someOrder = 0 by omega, iteratedFDeriv_zero_apply] at hv
    exact hv zero
  obtain ⟨j, ord⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have top := Nat.find_spec someOrder
  rw [ord] at top
  obtain ⟨v, hv⟩ := top
  refine ⟨j, v, ?_, ?_, hv⟩
  · intro eq
    exact hv ((iteratedFDeriv ℝ (j + 1) f b).map_coord_zero (0 : Fin (j+1)) eq)
  · intro i hi w
    by_contra ne
    exact Nat.find_min someOrder (show i < Nat.find someOrder by omega) ⟨w,ne⟩

/-- Coordinate words in the distinguished direction evaluate the
ordinary Taylor derivative on the repeated basis vector.
Source: `04-calculus.tex:95–109`, `05-elimination.tex:710–724`. -/
theorem repeated_jet (hf : AnalyticAt ℝ f b) (i : Fin n) (j : ℕ) :
    ambientJet (List.replicate j i) f b =
      iteratedFDeriv ℝ j f b (fun _ => Pi.single i 1) := by
  induction j generalizing b with
  | zero => simp [ambientJet]
  | succ j ih =>
    have eq : ambientJet (List.replicate j i) f =ᶠ[𝓝 b]
        fun x => iteratedFDeriv ℝ j f x (fun _ => Pi.single i 1) :=
      hf.eventually_analyticAt.mono fun _ hx => ih hx
    have jet : AnalyticAt ℝ (iteratedFDeriv ℝ j f) b :=
      (show AnalyticOnNhd ℝ f {x | AnalyticAt ℝ f x} from fun _ hx => hx).iteratedFDeriv j b hf
    simp only [List.replicate_succ, ambientJet]
    rw [eq.fderiv_eq, iteratedFDeriv_succ_apply_left]
    exact fderiv_continuousMultilinear_apply_const_apply jet.differentiableAt
      (fun _ => Pi.single i 1) (Pi.single i 1)

#print axioms first_direction
#print axioms repeated_jet

end Hilbert16.CleanRoom
