import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.TargetFamiliesData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Heights of the closed terminal domains

Every point of a closed terminal domain has height at most `bound² e^{−Re z}`: it lies in a room
of a band `j ≤ p` of the narrowed geometry, whose heights are at most `constant / Λ_j`, and
`Λ_j ≥ Λ_p ≥ f_p / constant = e^{Re z} / constant` (the last reference logarithm is `e^u`).
Source: 02-flags.tex:581–634; 03-separation.tex:1128–1147,1410–1427.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}


/-- The closed terminal domains have heights at most `bound² e^{−Re z}`.
Source: 02-flags.tex:581–634; 03-separation.tex:1128–1147,1410–1427. -/
theorem terminal_domain_closure_bounds {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m}
    {ell : Space m} {a : ℝ} {last : p.val + 1 = m} (T : ControlledTerminalFamily V p ell a last)
    (q : ℕ) {z : ℂ} (hz : z ∈ closure (T.domain q)) :
    |z.im| ≤ T.bound ^ 2 * Real.exp (-z.re) := by
  have hclosed : IsClosed {w : ℂ | |w.im| ≤ T.bound ^ 2 * Real.exp (-w.re)} :=
    isClosed_le (continuous_abs.comp Complex.continuous_im)
      (continuous_const.mul (Real.continuous_exp.comp Complex.continuous_re.neg))
  have hsub : T.domain q ⊆ {w : ℂ | |w.im| ≤ T.bound ^ 2 * Real.exp (-w.re)} := by
    intro w hw
    obtain ⟨⟨sign, h_inner⟩, _⟩ := hw
    let G := (T.isolated q).narrowing.geometry
    let P := (T.isolated q).next.test.path
    obtain ⟨j, hj_le, hj_dom, _⟩ := h_inner.1.1
    have hu_start : (G.room sign j).start < w.re := hj_dom.1
    have h_width : |w.im| ≤ G.constant / P.rate j w.re :=
      G.angular_width sign j w hj_dom
    have hrate_le : P.rate p w.re ≤ P.rate j w.re := by
      rcases hj_le.lt_or_eq with hjp | rfl
      · exact (G.real_rate_order sign j j p w.re hu_start hjp).le
      · exact le_rfl
    have h_bounds : P.referenceLog p w.re / G.constant ≤ P.rate p w.re :=
      (G.real_rate_bounds sign j p w.re hu_start).1
    have hp_eq : p = P.smallestNode := by
      ext
      have h1 := P.smallest_last
      omega
    have hP_start : P.start < w.re := by
      have hc : G.commonStart < w.re := by
        rw [← G.common_start sign j]
        exact hu_start
      exact lt_of_le_of_lt G.path_start hc
    have href_p : P.referenceLog p w.re = Real.exp w.re := by
      rw [hp_eq]
      exact P.smallest_log w.re hP_start
    have h_rate_p : Real.exp w.re / G.constant ≤ P.rate p w.re := by
      rw [← href_p]
      exact h_bounds
    have h_exp_le : Real.exp w.re / G.constant ≤ P.rate j w.re :=
      h_rate_p.trans hrate_le
    have h_const_pos : 0 < G.constant := G.constant_positive
    have h_denom_pos : 0 < Real.exp w.re / G.constant :=
      div_pos (Real.exp_pos w.re) h_const_pos
    have h_rate_div : G.constant / P.rate j w.re ≤ G.constant / (Real.exp w.re / G.constant) :=
      div_le_div_of_nonneg_left h_const_pos.le h_denom_pos h_exp_le
    have h_alg : G.constant / (Real.exp w.re / G.constant) = G.constant ^ 2 * Real.exp (-w.re) := by
      rw [div_div_eq_mul_div, ← sq, div_eq_mul_inv, ← Real.exp_neg]
    have h_bound_le : G.constant ^ 2 * Real.exp (-w.re) ≤ T.bound ^ 2 * Real.exp (-w.re) := by
      have hsq_le : G.constant ^ 2 ≤ T.bound ^ 2 :=
        pow_le_pow_left₀ h_const_pos.le (T.geometry_bound q) 2
      exact mul_le_mul_of_nonneg_right hsq_le (Real.exp_pos (-w.re)).le
    calc
      |w.im| ≤ G.constant / P.rate j w.re := h_width
      _ ≤ G.constant / (Real.exp w.re / G.constant) := h_rate_div
      _ = G.constant ^ 2 * Real.exp (-w.re) := h_alg
      _ ≤ T.bound ^ 2 * Real.exp (-w.re) := h_bound_le
  exact (closure_minimal hsub hclosed) hz

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
