import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
/-! # Original clock distances in both nested endpoint middles -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint

/-- A secondary cut in either endpoint has two controlled original
clock distances. The farther distance uses the original central interval;
the nearer one is exactly the charge scale times the secondary cut.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem mixed_nested_endpoint_clock_distances (L δ q D A s : ℝ) (left : Bool)
    (hL : 0 ≤ L) (hδ : δ ∈ Icc (0 : ℝ) 1) (hq : 0 < q)
    (hclock : L*δ = D*q) (hA : 0 ≤ A) (hcut : 2*A ≤ q)
    (hfar : D*A ≤ L*(1-δ)) (hs : s ∈ Icc (0 : ℝ) 1) :
    let t := mixedEndpointTime δ left (layerMiddleTime (A/q) s)
    t ∈ Icc (0 : ℝ) 1 ∧ D*A ≤ L*t ∧ D*A ≤ L*(1-t) := by
  have hshift := layerMiddleShift_mem hA hq hcut
  have ht := layerMiddleTime_mem hshift hs
  have hl : A/q ≤ layerMiddleTime (A/q) s := by
    dsimp only [layerMiddleTime]
    nlinarith [mul_nonneg (show 0 ≤ 1-2*(A/q) by linarith [hshift.2]) hs.1]
  have hr : A/q ≤ 1-layerMiddleTime (A/q) s := by
    rw [layerMiddleTime_complement]
    dsimp only [layerMiddleTime]
    nlinarith [mul_nonneg (show 0 ≤ 1-2*(A/q) by linarith [hshift.2])
      (show 0 ≤ 1-s by linarith [hs.2])]
  have hid : L*δ*(A/q) = D*A := by
    rw [hclock]
    field_simp
    <;> ring
  have hnearL := mul_le_mul_of_nonneg_left hl (mul_nonneg hL hδ.1)
  have hnearR := mul_le_mul_of_nonneg_left hr (mul_nonneg hL hδ.1)
  have hupper := mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hL hδ.1)
  have hlower := mul_nonneg (mul_nonneg hL hδ.1) ht.1
  refine ⟨mixedEndpointTime_mem δ left hδ _ ht,?_⟩
  cases left <;> simp only [mixedEndpointTime,Bool.false_eq_true,ite_false,ite_true,zero_add] <;>
    constructor <;> nlinarith [hid]

end Hilbert16.RawPackets
