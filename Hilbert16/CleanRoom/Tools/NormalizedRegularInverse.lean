import Hilbert16.CleanRoom.Tools.BoundedCurveComposition
import Hilbert16.CleanRoom.Tools.SinglePartJet
/-! # The transverse normalized jet of a regular inverse coordinate -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Function
open scoped Topology ContDiff

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

set_option maxHeartbeats 3000000 in
/-- The nonzero derivative of a regular transverse equation
converts the normalized linear jet by its reciprocal. Its higher
normalized inverse jets vanish, since every nontrivial partition
contains at least two derivatives on the vanishing width scale. -/
theorem normalized_regular_inverse_jets (f : A → ℝ) (g : ℕ → ℝ → A) (h : ℕ → ℝ → ℝ)
    (σ : ℕ → ℝ) (v : A) (order : ℕ) (top : ℝ) (nonzero : top ≠ 0)
    (pos : ∀ a, 0 < σ a) (decay : Tendsto σ atTop (𝓝 0))
    (fSmooth : ∀ a, ContDiffAt ℝ order f (g a 0))
    (gSmooth : ∀ a, ContDiffAt ℝ order (g a) 0)
    (bounded : ∀ q, 0 < q → q ≤ order → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ a in atTop, ‖iteratedFDeriv ℝ q f (g a 0)‖ ≤ K)
    (regular : Tendsto (fun a => fderiv ℝ f (g a 0) v) atTop (𝓝 top))
    (outer : ∀ q, 0 < q → q ≤ order → Tendsto (fun a => iteratedDeriv q (f ∘ g a) 0 / σ a)
      atTop (𝓝 (if q=1 then 1 else 0)))
    (other : ∀ q, 0 < q → q ≤ order → Tendsto (fun a => (σ a)⁻¹ •
      (iteratedDeriv q (g a) 0 - iteratedDeriv q (h a) 0 • v)) atTop (𝓝 0)) :
    ∀ q, 0 < q → q ≤ order → Tendsto (fun a => iteratedDeriv q (h a) 0 / σ a)
      atTop (𝓝 (if q=1 then top⁻¹ else 0)) := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq bound
    let H (d : ℕ) (a : ℕ) := iteratedDeriv d (h a) 0 / σ a
    let limits (d : ℕ) := (if d=1 then top⁻¹ else 0) • v
    have lower (d : ℕ) (hd : 0 < d) (lt : d < q) :
        Tendsto (fun a => (σ a)⁻¹ • iteratedDeriv d (g a) 0) atTop (𝓝 (limits d)) := by
      have hx := ih d lt hd (lt.le.trans bound)
      have hsum := (other d hd (lt.le.trans bound)).add (hx.smul_const v)
      rw [zero_add] at hsum
      refine hsum.congr fun a => ?_
      change (σ a)⁻¹ • (iteratedDeriv d (g a) 0 - iteratedDeriv d (h a) 0 • v) +
        H d a • v = _
      rw [smul_sub,smul_smul]
      simp only [H,div_eq_mul_inv,mul_comm (σ a)⁻¹]
      abel
    let single := OrderedFinpartition.indiscrete hq
    let term (part : OrderedFinpartition q) (a : ℕ) :=
      iteratedFDeriv ℝ part.length f (g a 0) (fun i => iteratedDeriv (part.partSize i) (g a) 0) / σ a
    let error (part : OrderedFinpartition q) (a : ℕ) := if part=single then 0 else term part a
    have small (part : OrderedFinpartition q) : Tendsto (error part) atTop (𝓝 0) := by
      by_cases eq : part=single
      · simpa only [error,eq,if_true] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
      · have positive := part.length_pos hq
        have many : 1 < part.length := by
          by_contra! h
          exact eq (part.eq_indiscrete hq (by omega))
        obtain ⟨K,hK,paid⟩ := bounded _ positive (part.length_le.trans bound)
        simpa only [error,eq,if_false,term] using bounded_partition_vanishes f g σ q part many pos decay hK paid limits lower
    have errors : Tendsto (fun a => ∑ part, error part a) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ (fun part _ => small part)
    let rest (a : ℕ) := (σ a)⁻¹ • (iteratedDeriv q (g a) 0 - iteratedDeriv q (h a) 0 • v)
    let C₀ (a : ℕ) := fderiv ℝ f (g a 0) v
    let B₀ (a : ℕ) := fderiv ℝ f (g a 0) (rest a)
    obtain ⟨K,hK,paid⟩ := bounded 1 one_pos (hq.trans_le bound)
    have bLimit : Tendsto B₀ atTop (𝓝 0) := by
      apply squeeze_zero_norm' _ (by simpa only [norm_zero,mul_zero] using (other q hq bound).norm.const_mul K)
      filter_upwards [paid] with a ha
      rw [norm_iteratedFDeriv_one] at ha
      exact ((fderiv ℝ f (g a 0)).le_opNorm (rest a)).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
    have singleTerm (a : ℕ) : term single a = C₀ a * H q a + B₀ a := by
      change iteratedFDeriv ℝ 1 f (g a 0) (fun _ => iteratedDeriv q (g a) 0) / σ a = _
      rw [iteratedFDeriv_one_apply]
      let D := fderiv ℝ f (g a 0)
      have read : iteratedDeriv q (g a) 0 = σ a • rest a + iteratedDeriv q (h a) 0 • v := by
        simp [rest,smul_smul,(pos a).ne']
      change D (iteratedDeriv q (g a) 0) / σ a = D v * H q a + D (rest a)
      calc D (iteratedDeriv q (g a) 0) / σ a = D (σ a • rest a + iteratedDeriv q (h a) 0 • v) / σ a :=
          congrArg (fun z => D z / σ a) read
        _ = _ := by
          rw [map_add,map_smul,map_smul]
          simp only [smul_eq_mul,H]
          field_simp [(pos a).ne'] <;> simp only [map_smul,smul_eq_mul] <;> ring
    have jet (a : ℕ) : iteratedDeriv q (f ∘ g a) 0 / σ a = C₀ a * H q a + B₀ a + ∑ part, error part a := by
      have fs : ContDiffAt ℝ q f (g a 0) := (fSmooth a).of_le (by exact_mod_cast bound)
      have gs : ContDiffAt ℝ q (g a) 0 := (gSmooth a).of_le (by exact_mod_cast bound)
      rw [iteratedDeriv_vcomp_eq_sum_orderedFinpartition fs gs le_rfl,Finset.sum_div,← singleTerm]
      change (∑ part,term part a) = term single a + ∑ part,error part a
      have pay : (∑ part, (if part=single then term part a else 0)) = term single a := by simp
      rw [← pay,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro part _
      by_cases eq : part=single <;> simp [error,eq]
    have numer : Tendsto (fun a => iteratedDeriv q (f ∘ g a) 0 / σ a-B₀ a-∑ part,error part a)
        atTop (𝓝 (if q=1 then 1 else 0)) := by
      simpa only [sub_zero] using ((outer q hq bound).sub bLimit).sub errors
    have quotient := numer.div regular nonzero
    have limit : (if q=1 then (1:ℝ) else 0) / top = if q=1 then top⁻¹ else 0 := by split <;> simp_all [one_div]
    rw [limit] at quotient
    refine quotient.congr' ?_
    filter_upwards [regular.eventually_ne nonzero] with a ha
    change (iteratedDeriv q (f ∘ g a) 0 / σ a-B₀ a-∑ part,error part a) / C₀ a = H q a
    apply (div_eq_iff ha).mpr
    rw [jet]
    ring

#print axioms normalized_regular_inverse_jets

end Hilbert16.CleanRoom
