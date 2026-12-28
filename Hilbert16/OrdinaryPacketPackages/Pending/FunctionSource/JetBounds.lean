import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.PacketCalculus.Pending.OrdinaryCoefficientJetBound
/-! # Finite ordinary derivative bounds on compact argument rooms -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.FunctionSource

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {b : Space n}

/-- A fixed ordinary jet is bounded on each compact subset of the holomorphic
domain, with no restriction on the independent free coordinates.
Source: 04-calculus.tex:623–652. -/
theorem Input.jet_bounded (A : Input n b) {K : Set (ComplexSpace n)} (hK : IsCompact K)
    (hKU : K ⊆ A.domain) (word : List (ComplexDerivativeSlot (n + k))) :
    ∃ M : ℝ, ∀ x : ComplexSpace (n + k),
      (fun j => x (Fin.castAdd k j)) ∈ K →
        ‖complexIndependentJet word (A.liftedValue k) x‖ ≤ M :=
  PacketCalculus.ordinaryCoefficient_jet_bounded A.coefficient hK hKU word

/-- One constant bounds a fixed finite collection of raw jets on a compact
ordinary room. The constant is chosen before the independent tests.
Source: 04-calculus.tex:101–127,623–652. -/
theorem Input.raw_jets_bounded (A : Input n b) {K : Set (ComplexSpace n)} (hK : IsCompact K)
    (hKU : K ⊆ A.domain) (words : Finset (List (ComplexDerivativeSlot (n + k)))) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (α : PacketLabel m) (word), word ∈ words → ∀ (x : ComplexSpace (n + k)),
      (fun j => x (Fin.castAdd k j)) ∈ K → ‖complexIndependentJet word (A.rawValue k α) x‖ ≤ M := by
  classical
  have hzero (word : List (ComplexDerivativeSlot (n + k))) :
      complexIndependentJet word (fun _ : ComplexSpace (n + k) => (0 : ℂ)) = 0 := by
    induction word with
    | nil => rfl
    | cons slot rest ih =>
      funext x
      change fderiv ℝ (complexIndependentJet rest (fun _ : ComplexSpace (n + k) => (0 : ℂ))) x _ = 0
      rw [ih]
      change fderiv ℝ (fun _ : ComplexSpace (n + k) => (0 : ℂ)) x _ = 0
      rw [fderiv_const_apply]
      rfl
  induction words using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, by simp⟩
  | @insert word words hnot ih =>
    obtain ⟨M, hbound⟩ := A.jet_bounded hK hKU word
    obtain ⟨N, hN, hNb⟩ := ih
    refine ⟨max (max 1 M) N, (le_max_left 1 M).trans (le_max_left _ _), ?_⟩
    intro α w hw x hx
    rcases Finset.mem_insert.mp hw with rfl | hw
    · by_cases hα : α.2 = 0
      · have hf : A.rawValue k α = A.liftedValue k := by
          funext y
          exact if_pos hα
        rw [hf]
        exact (hbound x hx).trans ((le_max_right 1 M).trans (le_max_left _ _))
      · have hf : A.rawValue k α = (fun _ => 0) := by
          funext y
          exact if_neg hα
        rw [hf, hzero]
        simp only [Pi.zero_apply, norm_zero]
        exact zero_le_one.trans ((le_max_left 1 M).trans (le_max_left _ _))
    · exact (hNb α w hw x hx).trans (le_max_right _ _)

end Hilbert16.OrdinaryPacketPackages.FunctionSource
