import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.RateDefects
/-! # A common bound for the actual background path defects -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

/-- The selected differentiated bounds control the background path defect
on its ready usable band. The actual source labels retain their own costs
and support; the bound uses only their common count and prefactor.
Source: 03-separation.tex:91–147,174–205; 04-calculus.tex:101–127,141–158. -/
theorem graphBackground_pathDefect_le (B : DifferentiatedPacketBounds A E)
    (empty : [] ∈ R.derivatives) (i : ι) (sign : Bool) (j r : Fin m) {z : ℂ}
    (inside : z ∈ ((A.test i).geometry.room sign j).belowSide)
    (ready : (A.test i).InWindow B.threshold z.re) :
    ‖pathDefect (fun w => ((A.test i).geometry.determination sign j).background w r) z‖ ≤
      (B.sourceCount : ℝ) * B.constant := by
  let D := B.sources i sign j (.background sign j r) (Or.inr (Or.inl ⟨r, rfl⟩)) [] empty .path
  have actual : (fun w => ((A.test i).geometry.determination sign j).background w r) =ᶠ[𝓝 z]
      ((E i).background sign j r).jet [] := by
    filter_upwards [(bandRoom_domain_isOpen ((A.test i).geometry.room sign j)).mem_nhds inside.1]
      with w hw
    exact ((E i).background_identity sign j r w hw).symm
  have exactSum : pathDefect (((E i).background sign j r).jet []) z = ∑ p, (D.source p).value z :=
    D.exact_sum z ⟨⟨inside, ready⟩, trivial⟩
  rw [pathDefect_congr actual, exactSum]
  have within (p : Fin D.count) : ‖(D.source p).value z‖ ≤ B.constant := by
    by_cases active : (D.source p).value z = 0
    · simpa only [active, norm_zero] using B.constant_positive.le
    have cost := (D.source p).cost_positive z inside.1 ready.2 active
    have estimate := (D.source p).estimate z inside.1 ready.2
    have short : Real.exp (-(D.source p).precision * (D.source p).cost z) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (D.source p).precision_positive.le) cost.le)
    have prefactor := B.source_prefactor i sign j (.background sign j r)
      (Or.inr (Or.inl ⟨r, rfl⟩)) [] empty .path p
    exact estimate.trans ((mul_le_mul_of_nonneg_left short (D.source p).prefactor_positive.le).trans
      (by simpa only [mul_one] using prefactor))
  have count : (D.count : ℝ) ≤ B.sourceCount := by
    exact_mod_cast B.source_count i sign j (.background sign j r) (Or.inr (Or.inl ⟨r, rfl⟩)) [] empty .path
  calc
    _ ≤ ∑ p : Fin D.count, ‖(D.source p).value z‖ := norm_sum_le _ _
    _ ≤ ∑ _p : Fin D.count, B.constant := Finset.sum_le_sum fun p _ => within p
    _ = (D.count : ℝ) * B.constant := by simp
    _ ≤ (B.sourceCount : ℝ) * B.constant := mul_le_mul_of_nonneg_right count B.constant_positive.le

#print axioms graphBackground_pathDefect_le

end Hilbert16.CleanRoom
