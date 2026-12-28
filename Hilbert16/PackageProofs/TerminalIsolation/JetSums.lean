import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.PackageProofs.TerminalIsolation.IndependentJets
/-!
# Independent jets of finite sums

Source: 03-separation.tex:132–147,1065–1116; 04-calculus.tex:101–109.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

theorem terminalIndependentJet_smooth {d : ℕ}
    {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (word : List (ComplexDerivativeSlot d)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (complexIndependentJet word f) U := by
  induction word with
  | nil => exact hf
  | cons slot rest ih =>
      exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

theorem terminalSmooth_listSum {d : ℕ} {ι : Type}
    (L : List ι) (f : ι → ComplexSpace d → ℂ) (U : Set (ComplexSpace d))
    (hf : ∀ i ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) (f i) U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (L.map fun i => f i x).sum) U := by
  induction L with
  | nil => simpa only [List.map_nil, List.sum_nil] using
      (contDiffOn_const (c := (0 : ℂ)))
  | cons i L ih =>
      have ht := ih (fun j hj => hf j (List.mem_cons_of_mem i hj))
      simpa only [List.map_cons, List.sum_cons] using
        (hf i List.mem_cons_self).add ht

theorem terminalFderiv_listSum_apply {d : ℕ} {ι : Type}
    (L : List ι) (f : ι → ComplexSpace d → ℂ) {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ∀ i ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) (f i) U)
    {x : ComplexSpace d} (hx : x ∈ U) (v : ComplexSpace d) :
    fderiv ℝ (fun y => (L.map fun i => f i y).sum) x v =
      (L.map fun i => fderiv ℝ (f i) x v).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
      have ht : ∀ j ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) (f j) U :=
        fun j hj => hf j (List.mem_cons_of_mem i hj)
      have hdi := ((hf i List.mem_cons_self).contDiffAt (hU.mem_nhds hx)).differentiableAt
        (by simp)
      have hdt := ((terminalSmooth_listSum L f U ht).contDiffAt
        (hU.mem_nhds hx)).differentiableAt (by simp)
      change fderiv ℝ (fun y => f i y + (L.map fun j => f j y).sum) x v = _
      rw [fderiv_fun_add hdi hdt, add_apply, ih ht]
      rfl

theorem terminalIndependentJet_listSum {d : ℕ} {ι : Type}
    (L : List ι) (f : ι → ComplexSpace d → ℂ) {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ∀ i ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) (f i) U)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word (fun y => (L.map fun i => f i y).sum) x =
      (L.map fun i => complexIndependentJet word (f i) x).sum := by
  induction word generalizing x with
  | nil => simp [complexIndependentJet]
  | cons slot rest ih =>
      have hlocal : complexIndependentJet rest
          (fun y => (L.map fun i => f i y).sum) =ᶠ[𝓝 x]
          fun y => (L.map fun i => complexIndependentJet rest (f i) y).sum := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih hy
      have hderiv : ∀ i ∈ L,
          ContDiffOn ℝ (⊤ : ℕ∞) (complexIndependentJet rest (f i)) U := by
        intro i hi
        exact terminalIndependentJet_smooth hU (hf i hi) rest
      change fderiv ℝ (complexIndependentJet rest
        (fun y => (L.map fun i => f i y).sum)) x
          (Pi.single slot.1 (if slot.2 then Complex.I else 1)) = _
      rw [hlocal.fderiv_eq]
      rw [terminalFderiv_listSum_apply L
        (fun i => complexIndependentJet rest (f i)) hU hderiv hx
        (Pi.single slot.1 (if slot.2 then Complex.I else 1))]
      simp only [List.map_map, Function.comp_def, complexIndependentJet]

end Hilbert16.PackageProofs.TerminalIsolation
