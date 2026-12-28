import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PackedTrialComparison
import Hilbert16.CleanRoom.PackedTrialFreeze
import Hilbert16.CleanRoom.RetainedInputsInverse
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.TrialEquation
/-! # Second derivatives in the trial unknown on the frozen trial slice -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

/-- The embedding of the appended unknown block, with the leading block zero. -/
def appendRight (a e : ℕ) : Space e →L[ℝ] Space (a + e) :=
  (appendCoordinates a e).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    ContinuousLinearMap.inr ℝ (Space a) (Space e)

theorem appendRight_apply (a e : ℕ) (w : Space e) : appendRight a e w = Fin.append 0 w := rfl

theorem appendRight_norm_le (a e : ℕ) : ‖appendRight a e‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
  change ‖appendCoordinates a e ((0 : Space a), w)‖ ≤ 1 * ‖w‖
  rw [LinearIsometryEquiv.norm_map, one_mul, Prod.norm_def, norm_zero]
  exact max_le (norm_nonneg w) le_rfl

/-- Varying only the appended unknown block costs no derivative norm.
Source lines `05-elimination.tex:528–567`. -/
theorem norm_iteratedFDeriv_append_right_le {a e N : ℕ} {f : Space (a + e) → Space N}
    {s : Set (Space (a + e))} (hs : IsOpen s) (j : ℕ) (hf : ContDiffOn ℝ j f s)
    {y : Space a} {v : Space e} (hv : Fin.append y v ∈ s) :
    ‖iteratedFDeriv ℝ j (fun w => f (Fin.append y w)) v‖ ≤
      ‖iteratedFDeriv ℝ j f (Fin.append y v)‖ := by
  let c : Space (a + e) := Fin.append y 0
  let ι := appendRight a e
  have shift (w : Space e) : Fin.append y w = c + ι w := by
    rw [show ι w = Fin.append 0 w from rfl]
    funext i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp only [c, Pi.add_apply, Fin.append_left, Pi.zero_apply, add_zero]
    · simp only [c, Pi.add_apply, Fin.append_right, Pi.zero_apply, zero_add]
  let g : Space (a + e) → Space N := fun z => f (c + z)
  let t : Set (Space (a + e)) := (fun z => c + z) ⁻¹' s
  have tOpen : IsOpen t := hs.preimage (continuous_const.add continuous_id)
  have shiftSmooth : ContDiff ℝ j (fun z : Space (a + e) => c + z) :=
    contDiff_const.add contDiff_id
  have gSmooth : ContDiffOn ℝ j g t := hf.comp shiftSmooth.contDiffOn (fun z hz => hz)
  have pullOpen : IsOpen (ι ⁻¹' t) := tOpen.preimage ι.continuous
  have inside : ι v ∈ t := by
    change c + ι v ∈ s
    rw [← shift]
    exact hv
  have composite : (fun w => f (Fin.append y w)) = g ∘ ι := by
    funext w
    simp only [Function.comp_apply, g, shift]
  have gDerivative : iteratedFDeriv ℝ j g (ι v) = iteratedFDeriv ℝ j f (Fin.append y v) := by
    rw [shift v]
    exact iteratedFDeriv_comp_add_left j c (ι v)
  rw [composite, ← iteratedFDerivWithin_of_isOpen j pullOpen inside,
    ι.iteratedFDerivWithin_comp_right gSmooth tOpen.uniqueDiffOn pullOpen.uniqueDiffOn inside le_rfl,
    iteratedFDerivWithin_of_isOpen j tOpen inside, gDerivative]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (appendRight_norm_le a e))

theorem norm_iteratedFDeriv_append_right_le_of_analyticAt {a e N : ℕ}
    {f : Space (a + e) → Space N} {y : Space a} {v : Space e}
    (hf : AnalyticAt ℝ f (Fin.append y v)) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun w => f (Fin.append y w)) v‖ ≤
      ‖iteratedFDeriv ℝ j f (Fin.append y v)‖ := by
  obtain ⟨ε, εpos, hball⟩ := hf.exists_ball_analyticOnNhd
  exact norm_iteratedFDeriv_append_right_le Metric.isOpen_ball j
    (hball.contDiffOn Metric.isOpen_ball.uniqueDiffOn) (Metric.mem_ball_self εpos)

/-- The second derivative in the unknown block alone is bounded by the full
second derivative. -/
theorem norm_fderiv_fderiv_append_right_le_of_analyticAt {a e N : ℕ}
    {f : Space (a + e) → Space N} {y : Space a} {v : Space e}
    (hf : AnalyticAt ℝ f (Fin.append y v)) :
    ‖fderiv ℝ (fderiv ℝ (fun w => f (Fin.append y w))) v‖ ≤
      ‖iteratedFDeriv ℝ 2 f (Fin.append y v)‖ := by
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  exact norm_iteratedFDeriv_append_right_le_of_analyticAt hf 2

/-- A function's jets are bounded by those of a comparison function plus
the jets of the difference. -/
theorem norm_iteratedFDeriv_le_add_sub {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {f g : E → G} {z : E}
    (hg : AnalyticAt ℝ g z) (hf : AnalyticAt ℝ f z) (j : ℕ) :
    ‖iteratedFDeriv ℝ j g z‖ ≤
      ‖iteratedFDeriv ℝ j f z‖ + ‖iteratedFDeriv ℝ j (fun y => g y - f y) z‖ := by
  have difference : iteratedFDeriv ℝ j (fun y => g y - f y) z =
      iteratedFDeriv ℝ j g z - iteratedFDeriv ℝ j f z :=
    iteratedFDeriv_sub_apply hg.contDiffAt hf.contDiffAt
  rw [difference]
  have := norm_sub_norm_le (iteratedFDeriv ℝ j g z) (iteratedFDeriv ℝ j f z)
  linarith

/-- The unknown-block second derivative of a function is bounded by the
second jets of a comparison function and of the difference. -/
theorem append_second_bound {a e N : ℕ} {g f : Space (a + e) → Space N} {x : Space a}
    {v : Space e} {K₁ K₂ : ℝ} (hg : AnalyticAt ℝ g (Fin.append x v))
    (hf : AnalyticAt ℝ f (Fin.append x v))
    (fBound : ‖iteratedFDeriv ℝ 2 f (Fin.append x v)‖ ≤ K₁)
    (dBound : ‖iteratedFDeriv ℝ 2 (fun y => g y - f y) (Fin.append x v)‖ ≤ K₂) :
    AnalyticAt ℝ (fun z : Space a × Space e => g (Fin.append z.1 z.2)) (x, v) ∧
      ‖fderiv ℝ (fderiv ℝ (fun w => g (Fin.append x w))) v‖ ≤ K₁ + K₂ := by
  refine ⟨?_, ?_⟩
  · let append := (appendCoordinates a e).toContinuousLinearEquiv.toContinuousLinearMap
    exact hg.comp_of_eq (append.analyticAt (x, v)) rfl
  · have unknown := norm_fderiv_fderiv_append_right_le_of_analyticAt hg
    have split := norm_iteratedFDeriv_le_add_sub hg hf 2
    exact unknown.trans (split.trans (add_le_add fBound dBound))

#print axioms appendRight_norm_le
#print axioms norm_iteratedFDeriv_append_right_le
#print axioms norm_fderiv_fderiv_append_right_le_of_analyticAt
#print axioms norm_iteratedFDeriv_le_add_sub
#print axioms append_second_bound

end Hilbert16.CleanRoom

namespace Hilbert16.CleanRoom.Segment

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E U W : Endpoint source} {l l' q extra d d' : ℕ} (C : Segment X I E)

/-- On the trial tube the second-derivative loss of the lifted equation in
its unknown is at most that of the projected center equation plus the
second jets of the compared difference, measured in the same packed frozen
coordinates as the trial comparison. Source lines `05-elimination.tex:528–567`. -/
theorem packed_frozen_new_second_bound (p : CommonInputs U W extra)
    (oldSize : U.n = l + q) (newSize : W.n = l' + q)
    (indices : Fin q → Fin (d + 1)) (hd : d = U.d)
    (indices' : Fin q → Fin (d' + 1)) (hd' : d' = W.d) (a : ℕ)
    {x : Space (l' + W.k)} {v : Space q} {K₁ K₂ : ℝ}
    (newAnalytic : AnalyticAt ℝ (W.packedEquation newSize indices' hd' ∘ C.packedFreeze newSize a)
      (Fin.append x v))
    (oldAnalytic : AnalyticAt ℝ
      (p.pulledPackedEquation oldSize newSize indices hd ∘ C.packedFreeze newSize a)
      (Fin.append x v))
    (oldBound : ‖iteratedFDeriv ℝ 2
      (p.pulledPackedEquation oldSize newSize indices hd ∘ C.packedFreeze newSize a)
      (Fin.append x v)‖ ≤ K₁)
    (differenceBound : ‖iteratedFDeriv ℝ 2
      ((fun y => W.packedEquation newSize indices' hd' y -
        p.pulledPackedEquation oldSize newSize indices hd y) ∘ C.packedFreeze newSize a)
      (Fin.append x v)‖ ≤ K₂) :
    AnalyticAt ℝ (fun z : Space (l' + W.k) × Space q =>
        W.packedEquation newSize indices' hd' (C.packedFreeze newSize a (Fin.append z.1 z.2)))
        (x, v) ∧
      ‖fderiv ℝ (fderiv ℝ (fun w =>
        W.packedEquation newSize indices' hd' (C.packedFreeze newSize a (Fin.append x w)))) v‖ ≤
        K₁ + K₂ := by
  simp only [Function.comp_def] at newAnalytic oldAnalytic oldBound differenceBound
  exact append_second_bound newAnalytic oldAnalytic oldBound differenceBound

#print axioms packed_frozen_new_second_bound

end Hilbert16.CleanRoom.Segment
