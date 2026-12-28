import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Direction
/-! # Putting the distinguished ordinary direction in the last slot -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {n : ℕ}

/-- An elementary change of basis sends the last axis to the
nonzero direction selected by the Taylor series.
Source: `05-elimination.tex:710–718`. -/
theorem last_axis (v : Space (n + 1)) (ne : v ≠ 0) :
    ∃ L : Space (n + 1) ≃L[ℝ] Space (n + 1), L (Pi.single (Fin.last n) 1) = v := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact ne (funext h)
  let e : Space (n + 1) := Pi.single i 1
  let L : Space (n + 1) →L[ℝ] Space (n + 1) := ContinuousLinearMap.id ℝ _ +
    (ContinuousLinearMap.proj i : Space (n + 1) →L[ℝ] ℝ).smulRight (v - e)
  have formula (x : Space (n + 1)) : L x = x + x i • (v - e) := rfl
  have trivial_kernel (x : Space (n + 1)) (h : L x = 0) : x = 0 := by
    rw [formula] at h
    have h₀ : x i + x i * (v i - 1) = 0 := by
      simpa [e] using congrFun h i
    have hx : x i = 0 := (mul_eq_zero.mp (show x i * v i = 0 by linarith)).resolve_right hi
    simpa [hx] using h
  have inj : Function.Injective L.toLinearMap := by
    intro x y he
    exact sub_eq_zero.mp (trivial_kernel _ ((map_sub L x y).trans (sub_eq_zero.mpr he)))
  have surj : Function.Surjective L.toLinearMap := LinearMap.injective_iff_surjective.mp inj
  let A := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr surj)
  let S := (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (n + 1) => ℝ)
    (Equiv.swap i (Fin.last n))).symm
  have send : S (Pi.single (Fin.last n) 1) = e := by
    funext j
    change (Pi.single (Fin.last n) (1 : ℝ) : Space (n + 1))
      (Equiv.swap i (Fin.last n) j) = e j
    simp [e, Pi.single_apply, Equiv.swap_apply_eq_iff]
  refine ⟨S.trans A, ?_⟩
  change L (S (Pi.single (Fin.last n) 1)) = v
  rw [send, formula, show e i = 1 by simp [e], one_smul]
  abel

theorem affine_diagonal {f : Space n → ℝ} {b : Space n} (hf : AnalyticAt ℝ f b)
    (L : Space n ≃L[ℝ] Space n) (i : Fin n) (j : ℕ) :
    ambientJet (List.replicate j i) (f ∘ affineOrdinaryMap b 0 L) 0 =
      iteratedFDeriv ℝ j f b (fun _ => L (Pi.single i 1)) := by
  have analytic : AnalyticAt ℝ (f ∘ affineOrdinaryMap b 0 L) 0 := by
    apply AnalyticAt.comp _ (affineOrdinaryMap_analytic b 0 L 0)
    simpa using hf
  rw [repeated_jet analytic]
  have pull := L.iteratedFDerivWithin_comp_right (fun x => f (b + x))
    uniqueDiffOn_univ (x := 0) (mem_univ _) j
  simp only [preimage_univ, iteratedFDerivWithin_univ, map_zero, iteratedFDeriv_comp_add_left,
    add_zero] at pull
  have eq : f ∘ affineOrdinaryMap b 0 L = (fun x => f (b + x)) ∘ L := by
    funext x
    simp [affineOrdinaryMap]
  rw [eq, pull, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rfl

/-- After an actual affine change of the independent inputs the
coordinate of the limiting germ has a simple final derivative at
the chosen preceding order. Source: `05-elimination.tex:710–724`. -/
theorem regular_direction {f : Space (n + 1) → ℝ} {b : Space (n + 1)}
    (hf : AnalyticAt ℝ f b) (nonzero : realCoefficientGerm f hf ≠ 0) (zero : f b = 0) :
    ∃ (L : Space (n + 1) ≃L[ℝ] Space (n + 1)) (j : ℕ),
      (∀ i ≤ j, ambientJet (List.replicate i (Fin.last n))
        (f ∘ affineOrdinaryMap b 0 L) 0 = 0) ∧
      ambientJet (List.replicate (j+1) (Fin.last n)) (f ∘ affineOrdinaryMap b 0 L) 0 ≠ 0 := by
  obtain ⟨j,v,ne,prev,top⟩ := first_direction hf nonzero zero
  obtain ⟨L,hL⟩ := last_axis v ne
  refine ⟨L,j,fun i hi => ?_, ?_⟩
  · rw [affine_diagonal hf, hL]
    exact prev i hi _
  · rw [affine_diagonal hf, hL]
    exact top

#print axioms regular_direction

end Hilbert16.CleanRoom
