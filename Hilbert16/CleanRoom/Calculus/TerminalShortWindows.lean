import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.Pending.TerminalValueClosure
import Hilbert16.Separation.TerminalComparisonPackage
/-! # Short terminal windows in the last logarithm -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint.ControlledTerminalFamily

open Filter Set Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}

variable (A : ControlledTerminalFamily V p ell a last)

/-- An inner terminal window with a prescribed positive radius. -/
def shortWindow (r : ℝ) (q : ℕ) : Set ℂ := A.domain q ∩ {z | |z.re - A.anchor q| < r}

theorem shortWindow_subset (q : ℕ) {r : ℝ} (r1 : r ≤ 1) :
    A.shortWindow r q ⊆ A.window q :=
  fun _ hz => ⟨hz.1, hz.2.trans_le r1⟩

theorem shortWindow_closure_re (q : ℕ) {r : ℝ} {z : ℂ} (hz : z ∈ closure (A.shortWindow r q)) :
    |z.re - A.anchor q| ≤ r := by
  have closed : IsClosed {w : ℂ | |w.re - A.anchor q| ≤ r} :=
    isClosed_le (continuous_abs.comp (Complex.continuous_re.sub continuous_const)) continuous_const
  have subset : A.shortWindow r q ⊆ {w : ℂ | |w.re - A.anchor q| ≤ r} := by
    intro w hw
    change |w.re - A.anchor q| ≤ r
    exact hw.2.le
  exact closure_minimal subset closed hz

private theorem coordinate_re_close (q : ℕ) {z : ℂ} (hz : z ∈ closure (A.domain q)) :
    |(A.coordinate q z).re - Real.exp z.re| ≤ A.geometryError.value z.re := by
  obtain ⟨after, sign, coupled⟩ := (terminalFamily_value_closure A q).1 z hz
  let I := A.isolated q
  let G := I.narrowing.geometry
  let P := I.next.test.path
  have inside : z ∈ coupledDomain G sign p := coupled.1
  obtain ⟨j, hj, hjRoom, _⟩ := inside
  have free := (G.determination sign j).free_identity z (G.domain_inside sign j hjRoom) I.lastFree
  rw [I.last_free] at free
  have coord : A.coordinate q z = (G.determination sign j).logarithm p z := free.symm
  have node : P.smallestNode = p := by
    apply Fin.ext
    have := P.smallest_last
    omega
  have ref : P.referenceLog p z.re = Real.exp z.re := by
    rw [← node]
    exact P.smallest_log z.re (I.left_after_start.trans after)
  rw [coord, ← ref]
  exact (G.angular_real sign j p z hj hjRoom).trans
    (A.geometry_error q z.re (G.commonStart_lt_of_mem_room hjRoom))

/-- Closing a shorter window introduces only its new vertical ends.
The existing collar receipt still describes every other frontier point. -/
theorem shortWindow_frontier (B : TerminalCauchyWindows A) {r : ℝ} (r1 : r ≤ 1) :
    ∀ᶠ q in atTop, ∀ z ∈ frontier (A.shortWindow r q),
      |z.re - A.anchor q| = r ∨ ∃ sign,
        z = atHeight sign z.re (((A.isolated q).narrowing.geometry.room sign p).good z.re) := by
  filter_upwards [B.window_frontier] with q front z hz
  have hc : z ∈ closure (A.shortWindow r q) := frontier_subset_closure hz
  rcases (A.shortWindow_closure_re q hc).lt_or_eq with strict | edge
  · have openShort : IsOpen (A.shortWindow r q) :=
      (B.domain_open q).inter (isOpen_lt (continuous_abs.comp (Complex.continuous_re.sub continuous_const))
        continuous_const)
    have oldFront : z ∈ frontier (A.window q) := by
      refine ⟨closure_mono (A.shortWindow_subset q r1) hc, fun oldInside => hz.2 ?_⟩
      rw [openShort.interior_eq]
      exact ⟨(interior_subset oldInside).1, strict⟩
    exact Or.inr ((front z oldFront).resolve_left (ne_of_lt (strict.trans_le r1)))
  · exact Or.inl edge

/-- At every fixed positive radius the two end distances in the real
part of the last logarithm diverge as the anchor recedes.
Source: `02-flags.tex:288–364`; `03-separation.tex:1168–1197`. -/
theorem shortWindow_endDistances {r : ℝ} (r0 : 0 < r) (r1 : r ≤ 1) :
    ∃ distance : ℕ → ℝ, Tendsto distance atTop atTop ∧
      (∀ᶠ q in atTop, ∀ z ∈ closure (A.shortWindow r q), z.re = A.anchor q - r →
        ∀ w ∈ closure (A.shortWindow r q), w.re = A.anchor q →
          distance q ≤ (A.coordinate q w).re - (A.coordinate q z).re) ∧
      (∀ᶠ q in atTop, ∀ z ∈ closure (A.shortWindow r q), z.re = A.anchor q + r →
        ∀ w ∈ closure (A.shortWindow r q), w.re = A.anchor q →
          distance q ≤ (A.coordinate q z).re - (A.coordinate q w).re) := by
  let distance (q : ℕ) := Real.exp (A.anchor q - 1) * (Real.exp r - 1) - 2
  have factor : 0 < Real.exp r - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr r0)
  have anchorFar : Tendsto (fun q => A.anchor q - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1) A.anchors_far
  have grows : Tendsto distance atTop atTop := by
    have growth := (Real.tendsto_exp_atTop.comp anchorFar).atTop_mul_const factor
    simpa only [distance, Function.comp_def, sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-2) growth
  have error : ∀ᶠ q in atTop, ∀ u : ℝ, A.anchor q - 1 ≤ u → A.geometryError.value u ≤ 1 := by
    obtain ⟨U, after⟩ := eventually_atTop.mp (A.geometryError.tends_zero.eventually
      (eventually_lt_nhds zero_lt_one))
    filter_upwards [A.anchors_far.eventually_ge_atTop (U + 1)] with q anchor u near
    exact (after u (by linarith)).le
  have sides : ∀ᶠ q in atTop, ∀ z ∈ closure (A.shortWindow r q),
      ∀ w ∈ closure (A.shortWindow r q), w.re = z.re + r →
        distance q ≤ (A.coordinate q w).re - (A.coordinate q z).re := by
    filter_upwards [error] with q err z hz w hw re
    have start (v : ℂ) (hv : v ∈ closure (A.shortWindow r q)) : A.anchor q - 1 ≤ v.re := by
      have := (abs_le.mp (A.shortWindow_closure_re q hv)).1
      linarith
    have close (v : ℂ) (hv : v ∈ closure (A.shortWindow r q)) :
        |(A.coordinate q v).re - Real.exp v.re| ≤ 1 :=
      (A.coordinate_re_close q (closure_mono inter_subset_left hv)).trans (err v.re (start v hv))
    have bound := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (start z hz)) factor.le
    have expDiff : Real.exp w.re - Real.exp z.re = Real.exp z.re * (Real.exp r - 1) := by
      rw [re, Real.exp_add]
      ring
    dsimp [distance]
    linarith [bound, (abs_le.mp (close z hz)).2, (abs_le.mp (close w hw)).1]
  refine ⟨distance, grows, ?_, ?_⟩
  · filter_upwards [sides] with q read z hz left w hw middle
    exact read z hz w hw (by linarith)
  · filter_upwards [sides] with q read z hz right w hw middle
    exact read w hw z hz (by linarith)

#print axioms shortWindow_frontier
#print axioms shortWindow_endDistances

end Hilbert16.Blueprint.ControlledTerminalFamily
