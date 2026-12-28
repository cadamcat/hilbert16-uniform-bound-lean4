import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveInsideFree
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.TrialPointReads
/-! # Heights of room points ready at growing levels

At the level `q` every band speed is at least `q` and the logarithm of the smallest node, the exponential of the real
part, is at least `q`. So the real parts of room points ready at growing levels tend to infinity, the angular errors of a
controlled family fall below `1 / 100` by its common modulus, and the heights are at most twice the inverse speed:
at most `2 / q`. Source: `02-flags.tex:352–364,581–619`; `04-calculus.tex:50–54`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- At the level `q` every band speed is at least `q`. -/
theorem rateGapLevelThreshold_speed_ge {P : FreePath F} {u q : ℝ} (ready : (rateGapLevelThreshold m q).Ready P u) (j : Fin m) :
    q ≤ P.rate j u := by
  have h := ready (RateExpression.speed j, q)
    (List.mem_map.mpr ⟨_, mem_allRateGapExpressions (Or.inr (Or.inl ⟨j, rfl⟩)), rfl⟩)
  simpa [RateExpression.eval] using h

#print axioms rateGapLevelThreshold_speed_ge

/-- Along room points of a controlled family ready at the levels `q`, the heights are eventually at most `2 / q`.
Source: `02-flags.tex:352–364,581–619`; `04-calculus.tex:50–54`. -/
theorem eventually_abs_im_le_of_level {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (x : ℕ → ι × Bool × Fin m) (z : ℕ → ℂ)
    (room : ∀ q, z q ∈ ((A.test (x q).1).geometry.room (x q).2.1 (x q).2.2).domain)
    (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (A.test (x q).1).path (z q).re) :
    ∀ᶠ q : ℕ in atTop, |(z q).im| ≤ 2 / q := by
  obtain ⟨U, hU⟩ : ∃ U : ℝ, ∀ u, U ≤ u → A.geometry_error.value u ≤ 1 / 100 := by
    have h := A.geometry_error.tends_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100))
    exact Filter.eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (⌈Real.exp U⌉₊ + 1)] with q hq
  have hz := room q
  set T := A.test (x q).1
  have past : T.geometry.commonStart < (z q).re := T.geometry.commonStart_lt_of_mem_room hz
  have pstart : T.path.start < (z q).re := T.geometry.path_start.trans_lt past
  have hlog := rateGapLevelThreshold_log_ge (ready q) T.path.smallestNode
  rw [T.path.smallest_log _ pstart] at hlog
  have hqU : Real.exp U < (q : ℝ) := by
    have h1 : Real.exp U ≤ (⌈Real.exp U⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈Real.exp U⌉₊ + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    push_cast at h2
    linarith
  have hReU : U ≤ (z q).re := by
    have : Real.exp U < Real.exp (z q).re := hqU.trans_le hlog
    exact (Real.exp_lt_exp.mp this).le
  have herr : T.geometry.error.value (z q).re ≤ 1 / 100 :=
    (A.geometry_error_le_of_mem_room hz).trans (hU _ hReU)
  have hheight := Hilbert16.CleanRoom.AngularGeometry.room_height_le T.geometry hz herr
  have hrate := rateGapLevelThreshold_speed_ge (ready q) (x q).2.2
  have hqpos : (0 : ℝ) < q := lt_of_le_of_lt (Real.exp_pos U).le hqU
  exact hheight.trans (div_le_div_of_nonneg_left (by norm_num) hqpos hrate)

#print axioms eventually_abs_im_le_of_level

end Hilbert16.CleanRoom
