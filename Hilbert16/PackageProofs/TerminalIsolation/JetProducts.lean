import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.PackageProofs.TerminalIsolation.JetSums
/-!
# The product rule for independent jet words

Source: 03-separation.tex:132–147,1065–1116; 04-calculus.tex:101–109.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

def terminalDerivativePartitions {α : Type} :
    List α → List (List α × List α)
  | [] => [([], [])]
  | slot :: rest =>
      (terminalDerivativePartitions rest).map (fun q => (slot :: q.1, q.2)) ++
        (terminalDerivativePartitions rest).map (fun q => (q.1, slot :: q.2))

theorem terminalDerivativePartitions_length {α : Type}
    (word : List α) :
    (terminalDerivativePartitions word).length = 2 ^ word.length := by
  induction word with
  | nil => rfl
  | cons slot rest ih =>
      simp [terminalDerivativePartitions, ih, pow_succ, Nat.mul_two]

theorem terminalIndependentJet_mul {d : ℕ}
    {f g : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word (fun y => f y * g y) x =
      ((terminalDerivativePartitions word).map
        (fun q => complexIndependentJet q.1 f x * complexIndependentJet q.2 g x)).sum := by
  induction word generalizing x with
  | nil => simp [complexIndependentJet, terminalDerivativePartitions]
  | cons slot rest ih =>
      have hlocal : complexIndependentJet rest (fun y => f y * g y) =ᶠ[𝓝 x]
          fun y => ((terminalDerivativePartitions rest).map
            (fun q => complexIndependentJet q.1 f y * complexIndependentJet q.2 g y)).sum := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih hy
      have htermSmooth (q : List (ComplexDerivativeSlot d) ×
          List (ComplexDerivativeSlot d)) :
          ContDiffOn ℝ (⊤ : ℕ∞)
            (fun y => complexIndependentJet q.1 f y * complexIndependentJet q.2 g y) U :=
        (terminalIndependentJet_smooth hU hf q.1).mul
          (terminalIndependentJet_smooth hU hg q.2)
      change fderiv ℝ (complexIndependentJet rest (fun y => f y * g y)) x
          (Pi.single slot.1 (if slot.2 then Complex.I else 1)) = _
      rw [hlocal.fderiv_eq]
      rw [terminalFderiv_listSum_apply (terminalDerivativePartitions rest)
        (fun q => fun y => complexIndependentJet q.1 f y * complexIndependentJet q.2 g y)
        hU (fun q hq => htermSmooth q) hx
        (Pi.single slot.1 (if slot.2 then Complex.I else 1))]
      simp only [terminalDerivativePartitions, List.map_append, List.sum_append,
        List.map_map, Function.comp_def]
      rw [← List.sum_map_add]
      apply congrArg List.sum
      apply List.map_congr_left
      intro q hq
      have hdf := ((terminalIndependentJet_smooth hU hf q.1).contDiffAt
        (hU.mem_nhds hx)).differentiableAt (by simp)
      have hdg := ((terminalIndependentJet_smooth hU hg q.2).contDiffAt
        (hU.mem_nhds hx)).differentiableAt (by simp)
      rw [fderiv_fun_mul hdf hdg]
      simp only [Function.comp_def, complexIndependentJet, add_apply, smul_apply, smul_eq_mul]
      ring

theorem terminalIndependentJet_add {d : ℕ}
    {f g : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word (fun y => f y + g y) x =
      complexIndependentJet word f x + complexIndependentJet word g x := by
  induction word generalizing x with
  | nil => rfl
  | cons slot rest ih =>
      have hlocal : complexIndependentJet rest (fun y => f y + g y) =ᶠ[𝓝 x]
          fun y => complexIndependentJet rest f y + complexIndependentJet rest g y := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih hy
      have hdf := ((terminalIndependentJet_smooth hU hf rest).contDiffAt
        (hU.mem_nhds hx)).differentiableAt (by simp)
      have hdg := ((terminalIndependentJet_smooth hU hg rest).contDiffAt
        (hU.mem_nhds hx)).differentiableAt (by simp)
      change fderiv ℝ (complexIndependentJet rest (fun y => f y + g y)) x
        (Pi.single slot.1 (if slot.2 then Complex.I else 1)) = _
      rw [hlocal.fderiv_eq, fderiv_fun_add hdf hdg, add_apply]
      rfl

end Hilbert16.PackageProofs.TerminalIsolation
