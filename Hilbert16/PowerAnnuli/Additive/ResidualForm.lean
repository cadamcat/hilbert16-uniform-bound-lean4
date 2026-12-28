import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.PowerAnnuli.Additive.AnnularShift
import Hilbert16.PowerAnnuli.Additive.Pending.DiagInputProps
import Hilbert16.PowerAnnuli.Additive.Pending.MaskEuler
import Hilbert16.PowerAnnuli.Additive.Pending.ResidualField
import Hilbert16.PowerAnnuli.Additive.ResidualBase
import Hilbert16.PowerAnnuli.Additive.ResidualLemmas
import Hilbert16.PowerAnnuli.AnnularDiagonal
/-!
# Uniform residual data: assembly

The pure part of a normalized factor near a real center, its annular
diagonal (precomposed with the pure mask), the shift and the residual field,
all restricted to a common base box, give uniform residual data whose radii
and bounds depend only on the dimension bound, the finite list of profile
powers, the factor bound and the room.
Source: 10-terminal.tex:470-517.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint
open Hilbert16.BoxKernels (argOrdC argProfC baseBoxC polyC rateEuler mkArgC conjC)

theorem norm_bounds_of_near {z : ℂ} (h : ‖z - 1‖ ≤ 1 / 2) : 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 3 / 2 := by
  have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
  constructor
  · have := norm_sub_norm_le (1 : ℂ) z
    rw [norm_sub_rev] at this
    linarith
  · have := norm_add_le (z - 1) 1
    rw [sub_add_cancel] at this
    linarith

/-- A bounded holomorphic factor with value `1` at a real center has uniform
residual data there for every profile power list of a finite set.
Source: 10-terminal.tex:470-517. -/
theorem exists_annular_residual (D : ℕ) (Q : Finset (ℚ × ℚ)) (M₀ ρ : ℝ) (hM₀ : 0 < M₀)
    (hρ : 0 < ρ) :
    ∃ ρ₁ ρ₃ M C : ℝ, 0 < ρ₁ ∧ ρ₁ ≤ ρ ∧ 0 < ρ₃ ∧ 0 < M ∧ 1 ≤ C ∧
      ∀ (k r : ℕ), k + r + 1 ≤ D → ∀ (a b : Fin r → ℚ), (∀ j, (a j, b j) ∈ Q) →
      (∀ j, a j ≠ 0 ∨ b j ≠ 0) →
      ∀ (E : BoundedAnalyticField (k + r + 1)), E.bound ≤ M₀ →
      ∀ (ω₀ : Space k), polyC (complexify ω₀) 0 ρ ⊆ E.domain →
        E.value (mkArgC (complexify ω₀) 0 0) = 1 →
        Nonempty (AnnularResidual E.value a b (complexify ω₀) ρ₁ ρ₃ M C) := by
  set ρa := ρ / (4 * M₀ + 4) with hρa
  have hρa0 : 0 < ρa := by positivity
  have hρaρ : ρa ≤ ρ := div_le_self hρ.le (by linarith)
  obtain ⟨ρb, Kh, hρb, hρba, hKh, hdiag⟩ :=
    annular_diagonal D (insert 1 (Q.image Prod.fst)) ρa (3 / 2) (1 / 2) hρa0 (by norm_num)
      (by norm_num)
  obtain ⟨ρc, Ks, hρc, hρcb, hKs, hKsρ, hshift⟩ :=
    annular_shift ρb Kh (1 / 2) hρb hKh (by norm_num)
  have hρca : ρc ≤ ρa := hρcb.trans hρba
  have hρcρ : ρc ≤ ρ := hρca.trans hρaρ
  obtain ⟨ρ₄, ρ₃, M, C, hρ₄, hρ₄c, hρ₃, hM, hC, hres⟩ :=
    exists_residual_field D Q ρ M₀ ρc Kh Ks (1 / 2) hρ hM₀ hρc hρcρ hKh hKs (by norm_num) hKsρ
  refine ⟨ρ₄, ρ₃, M, max C Ks, hρ₄, hρ₄c.trans hρcρ, hρ₃, hM, hC.trans (le_max_left _ _), ?_⟩
  intro k r hk a b hQ hnc E hE ω₀ hpoly hone
  obtain ⟨hdread, hdan, -, hdnear, hdreal, hdconj⟩ :=
    diag_input_props b E M₀ ρ hM₀ hρ hE ω₀ hpoly hone
  have hrt : ∀ j, diagRates a b j ≠ 0 ∧ diagRates a b j ∈ insert 1 (Q.image Prod.fst) := by
    intro j
    unfold diagRates
    split_ifs with hb
    · refine ⟨?_, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, hQ j, rfl⟩)⟩
      rcases hnc j with h | h
      · exact h
      · exact absurd hb h
    · exact ⟨one_ne_zero, Finset.mem_insert_self _ _⟩
  obtain ⟨pot₀, rest₀, hpr, hrr, hpan, hran, hpeq, hreul, hpb, hpdiff, hrb, hprreal⟩ :=
    hdiag k r hk (diagRates a b) hrt ω₀ (diagInput E.value b) hdread hdan
      (fun w hw => norm_bounds_of_near (hdnear w hw)) hdreal hdconj
  set c := complexify ω₀ with hc
  -- the masked potential and resonant part
  set pot : ComplexSpace (k + r + 1) → ℂ := fun w => pot₀ (pureMask b w) with hpot
  set rest : ComplexSpace (k + r + 1) → ℂ := fun w => rest₀ (pureMask b w) with hrest
  have hmem : ∀ {ρ' : ℝ} {w : ComplexSpace (k + r + 1)}, ρ' ≤ ρb → w ∈ baseBoxC c ρ' →
      pureMask b w ∈ baseBoxC c ρb :=
    fun h hw => pureMask_mem_baseBox b (baseBoxA_mono h hw)
  have hprofm : ∀ w : ComplexSpace (k + r + 1), ‖argProfC (pureMask b w)‖ ≤ ‖argProfC w‖ :=
    fun w => by rw [profA_pureMask]; exact norm_maskProf_le b _
  have pot_read : ∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → pot w = pot w' :=
    fun w w' h1 h2 => read_comp_pureMask b hpr w w' h1 h2
  have rest_read : ∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' →
      rest w = rest w' :=
    fun w w' h1 h2 => read_comp_pureMask b hrr w w' h1 h2
  have pot_pure : ∀ w, pot w = pot (pureMask b w) := fun w => by
    simp only [hpot, pureMask_pureMask]
  have rest_pure : ∀ w, rest w = rest (pureMask b w) := fun w => by
    simp only [hrest, pureMask_pureMask]
  have pot_an : AnalyticOnNhd ℂ pot (baseBoxC c ρb) := fun w hw => by
    have h := (hpan _ (hmem le_rfl hw)).comp ((pureMaskL (k := k) b).analyticAt w)
    exact h
  have rest_an : AnalyticOnNhd ℂ rest (baseBoxC c ρb) := fun w hw => by
    have h := (hran _ (hmem le_rfl hw)).comp ((pureMaskL (k := k) b).analyticAt w)
    exact h
  have pot_zero : ∀ w, pot (zeroProfA w) = pot₀ (zeroProfA (pureMask b w)) := fun w => by
    simp only [hpot, pureMask_zeroProfA]
  have rest₀_zero : ∀ w ∈ baseBoxC c ρb, rest₀ (zeroProfA w) = 0 := fun w hw => by
    have h := hrb _ (zeroProfA_mem hρb hw)
    rw [zeroProfA, profA_mkArgC, norm_zero, mul_zero] at h
    exact norm_le_zero_iff.mp h
  have pot₀_base : ∀ w ∈ baseBoxC c ρb, pot₀ (zeroProfA w) = diagInput E.value b (zeroProfA w) :=
    fun w hw => by
      have h := hpeq _ (zeroProfA_mem hρb hw)
      rwa [rateEuler_zeroProfA, rest₀_zero w hw, add_zero, add_zero] at h
  have hbase : ∀ w ∈ baseBoxC c ρb, pot (zeroProfA w) = diagInput E.value b (zeroProfA w) :=
    fun w hw => by
      rw [pot_zero, pot₀_base _ (hmem le_rfl hw), ← pureMask_zeroProfA, diagInput_pureMask]
  have hmb : ∀ w ∈ baseBoxC c ρb, 1 / 2 ≤ ‖pot (zeroProfA w)‖ := fun w hw => by
    rw [hbase w hw]
    exact (norm_bounds_of_near (hdnear _ (baseBoxA_mono hρba (zeroProfA_mem hρb hw)))).1
  have pot_bd : ∀ w ∈ baseBoxC c ρb, ‖pot w‖ ≤ Kh := fun w hw => hpb _ (hmem le_rfl hw)
  have pot_diff : ∀ w ∈ baseBoxC c ρb, ‖pot w - pot (zeroProfA w)‖ ≤ Kh * ‖argProfC w‖ :=
    fun w hw => by
      rw [pot_zero]
      exact (hpdiff _ (hmem le_rfl hw)).trans (mul_le_mul_of_nonneg_left (hprofm w) hKh.le)
  have rest_bd : ∀ w ∈ baseBoxC c ρb, ‖rest w‖ ≤ Kh * ‖argProfC w‖ := fun w hw =>
    (hrb _ (hmem le_rfl hw)).trans (mul_le_mul_of_nonneg_left (hprofm w) hKh.le)
  have hreal_mask : ∀ x : Space (k + r + 1), ∃ x' : Space (k + r + 1),
      pureMask b (complexify x) = complexify x' :=
    fun x => ⟨_, pureMask_complexify b x⟩
  have pr_real : ∀ x : Space (k + r + 1), complexify x ∈ baseBoxC c ρb →
      (pot (complexify x)).im = 0 ∧ (rest (complexify x)).im = 0 := fun x hx => by
    obtain ⟨x', hx'⟩ := hreal_mask x
    have hm := hmem le_rfl hx
    rw [hx'] at hm
    simp only [hpot, hrest, hx']
    exact hprreal x' hm
  have pot_eq : ∀ w ∈ baseBoxC c ρb,
      pot w + rateEuler (diagRates a b) pot w + rest w = diagInput E.value b w := fun w hw => by
    have hm := hmem le_rfl hw
    have hE1 : rateEuler (diagRates a b) pot w = rateEuler (diagRates a b) pot₀ (pureMask b w) :=
      rateEuler_pureMask _ b pot₀ w (hpan _ hm).differentiableAt
    rw [hE1, ← diagInput_pureMask]
    exact hpeq _ hm
  have rest_euler : ∀ w ∈ baseBoxC c ρb, rateEuler (diagRates a b) rest w = -rest w :=
    fun w hw => by
      have hm := hmem le_rfl hw
      have hE1 : rateEuler (diagRates a b) rest w =
          rateEuler (diagRates a b) rest₀ (pureMask b w) :=
        rateEuler_pureMask _ b rest₀ w (hran _ hm).differentiableAt
      rw [hE1]
      exact hreul _ hm
  -- the shift
  obtain ⟨shift₀, hsr, hsan, hseq, hsnear, hsreal⟩ :=
    hshift k r ω₀ pot rest pot_read rest_read pot_an rest_an pot_bd pot_diff rest_bd hmb pr_real
  set shift : ComplexSpace (k + r + 1) → ℂ := fun w => shift₀ (pureMask b w) with hshdef
  have hmemc : ∀ {ρ' : ℝ} {w : ComplexSpace (k + r + 1)}, ρ' ≤ ρc → w ∈ baseBoxC c ρ' →
      pureMask b w ∈ baseBoxC c ρc :=
    fun h hw => pureMask_mem_baseBox b (baseBoxA_mono h hw)
  have shift_read : ∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' →
      shift w = shift w' :=
    fun w w' h1 h2 => read_comp_pureMask b hsr w w' h1 h2
  have shift_pure : ∀ w, shift w = shift (pureMask b w) := fun w => by
    simp only [hshdef, pureMask_pureMask]
  have shift_an : AnalyticOnNhd ℂ shift (baseBoxC c ρc) := fun w hw => by
    have h := (hsan _ (hmemc le_rfl hw)).comp ((pureMaskL (k := k) b).analyticAt w)
    exact h
  have shift_eq : ∀ w ∈ baseBoxC c ρc,
      pot w = pot (zeroProfA w) * shift w + rest w * Complex.log (shift w) := fun w hw => by
    have h := hseq _ (hmemc le_rfl hw)
    rw [← pot_pure, ← rest_pure] at h
    have hz : pot (zeroProfA (pureMask b w)) = pot (zeroProfA w) := by
      rw [pot_zero, pot_zero, pureMask_pureMask]
    rw [hz] at h
    exact h
  have shift_lin : ∀ w ∈ baseBoxC c ρc, ‖shift w - 1‖ ≤ Ks * ‖argProfC w‖ := fun w hw =>
    (hsnear _ (hmemc le_rfl hw)).trans (mul_le_mul_of_nonneg_left (hprofm w) hKs.le)
  have shift_real : ∀ x : Space (k + r + 1), complexify x ∈ baseBoxC c ρc →
      (shift (complexify x)).im = 0 := fun x hx => by
    obtain ⟨x', hx'⟩ := hreal_mask x
    have hm := hmemc le_rfl hx
    rw [hx'] at hm
    simp only [hshdef, hx']
    exact hsreal x' hm
  -- the residual field
  have hdnear_c : ∀ w ∈ baseBoxC c ρc, ‖diagInput E.value b w - 1‖ ≤ 1 / 2 :=
    fun w hw => hdnear w (baseBoxA_mono hρca hw)
  have hcb : ∀ {w : ComplexSpace (k + r + 1)}, w ∈ baseBoxC c ρc → w ∈ baseBoxC c ρb :=
    fun hw => baseBoxA_mono hρcb hw
  obtain ⟨resid, hrbd, hroom, hrzero, hslot, hratio, hreq⟩ :=
    hres k r hk a b hQ E hE ω₀ hpoly hdnear_c pot rest shift pot_read rest_read shift_read
      pot_pure rest_pure shift_pure (fun w hw => pot_an w (hcb hw)) (fun w hw => rest_an w (hcb hw))
      shift_an (fun w hw => pot_bd w (hcb hw)) (fun w hw => rest_bd w (hcb hw))
      (fun w hw => hmb w (hcb hw)) shift_lin
      (fun x hx => ⟨(pr_real x (hcb hx)).1, (pr_real x (hcb hx)).2, shift_real x hx⟩)
  have h4b : ∀ {w : ComplexSpace (k + r + 1)}, w ∈ baseBoxC c ρ₄ → w ∈ baseBoxC c ρb :=
    fun hw => baseBoxA_mono (hρ₄c.trans hρcb) hw
  have h4c : ∀ {w : ComplexSpace (k + r + 1)}, w ∈ baseBoxC c ρ₄ → w ∈ baseBoxC c ρc :=
    fun hw => baseBoxA_mono hρ₄c hw
  exact ⟨{
    pot := pot
    rest := rest
    shift := shift
    pot_read := pot_read
    rest_read := rest_read
    shift_read := shift_read
    pot_pure := pot_pure
    rest_pure := rest_pure
    shift_pure := shift_pure
    pot_analytic := fun w hw => pot_an w (h4b hw)
    rest_analytic := fun w hw => rest_an w (h4b hw)
    shift_analytic := fun w hw => shift_an w (h4c hw)
    pot_eq := fun w hw => pot_eq w (h4b hw)
    rest_euler := fun w hw => rest_euler w (h4b hw)
    diag_near := fun w hw => hdnear w (baseBoxA_mono (hρ₄c.trans hρca) hw)
    base_eq := fun w hw => hbase w (h4b hw)
    shift_eq := fun w hw => shift_eq w (h4c hw)
    shift_near := fun w hw => by
      refine (shift_lin w (h4c hw)).trans ?_
      have h1 : ‖argProfC w‖ ≤ ρc := hw.2.le.trans hρ₄c
      nlinarith
    shift_lin := fun w hw => (shift_lin w (h4c hw)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    slot_size := fun w hw j => (hslot w hw j).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    ratio_size := fun w hw => (hratio w hw).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    resid := resid
    resid_bound := hrbd
    resid_room := hroom
    resid_zero := hrzero
    resid_eq := fun w hw z hX hz => hreq w hw z (lt_of_lt_of_le hX
      (div_le_div_of_nonneg_left hρ₃.le (by linarith) (le_max_left _ _))) hz
    pot_real := fun x hx => (pr_real x (h4b hx)).1
    rest_real := fun x hx => (pr_real x (h4b hx)).2
    shift_real := fun x hx => shift_real x (h4c hx) }⟩

end Hilbert16.PowerAnnuli
