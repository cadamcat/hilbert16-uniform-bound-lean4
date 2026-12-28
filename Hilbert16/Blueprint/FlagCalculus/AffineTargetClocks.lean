import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.InitialSourceUnitJets
import Hilbert16.Blueprint.FlagCalculus.OneScaleAnchorTests
import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Actual free coordinates and anchor clocks on the affine source -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- The original principal logarithm identifies the flag scale with the
actual positive free coordinate of each real target. -/
theorem PacketTargets.affine_free_scale
    {C : PacketCore Unit singleFreeSignature 1 (0 : Space 1)}
    {R : PacketRequest 1 1 1 (0 : Space 1)}
    (domain : C.realDomain = {x | 0 < x (Fin.natAdd 1 (0 : Fin 1))})
    (logarithm_value : ∀ sign j l r x, x ∈ (C.logarithm sign j l).domain r →
      (C.logarithm sign j l).value r x = Complex.log (x (Fin.natAdd 1 (0 : Fin 1))))
    (T : PacketTargets C R) (q : ℕ) :
    T.flag.scale q 0 = T.point q (Fin.natAdd 1 (0 : Fin 1)) := by
  have hx : 0 < T.point q (Fin.natAdd 1 (0 : Fin 1)) := by
    have h := T.point_admissible q
    rw [domain] at h
    exact h
  have hl : (T.logarithm q 0).value =
      Complex.log (T.point q (Fin.natAdd 1 (0 : Fin 1)) : ℂ) :=
    logarithm_value true T.firstBand 0 (T.logarithm q 0).representative _
      (T.logarithm q 0).contains
  rw [T.flag_scale, hl, Complex.log_re, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hx, Real.exp_log hx]

/-- The anchor clock is the twice-logarithmic parameter of the one free
scale, and diverges on every actual target sequence. -/
def PacketTargets.single_anchor {Tag : Type} {n : ℕ}
    {C : PacketCore Tag singleFreeSignature n (0 : Space n)}
    {R : PacketRequest 1 n 1 (0 : Space n)} (T : PacketTargets C R) (q : ℕ) : ℝ :=
  Real.log (Real.log (T.flag.scale q 0))

theorem PacketTargets.single_anchor_diverges {Tag : Type} {n : ℕ}
    {C : PacketCore Tag singleFreeSignature n (0 : Space n)}
    {R : PacketRequest 1 n 1 (0 : Space n)} (T : PacketTargets C R) :
    Tendsto T.single_anchor atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (T.flag.diverges 0))

/-- Exponentiating the clock twice recovers the unchanged original free
scale on a genuine sufficiently late tail. -/
theorem PacketTargets.single_anchor_free_eventually {Tag : Type} {n : ℕ}
    {C : PacketCore Tag singleFreeSignature n (0 : Space n)}
    {R : PacketRequest 1 n 1 (0 : Space n)} (T : PacketTargets C R) :
    ∀ᶠ q in atTop, Real.exp (Real.exp (T.single_anchor q)) = T.flag.scale q 0 := by
  filter_upwards [(T.flag.diverges 0).eventually (eventually_gt_atTop 1)] with q hq
  dsimp only [PacketTargets.single_anchor]
  rw [Real.exp_log (Real.log_pos hq), Real.exp_log (lt_trans zero_lt_one hq)]

/-- The initial plan admits every target ordinary value in a fixed unit
ball. No ordinary convergence assumption on PacketTargets is used. -/
theorem PacketTargets.initial_source_ordinary_unit {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {C : PacketCore Tag F n (0 : Space n)}
    {R : PacketRequest m n k (0 : Space n)} (P : InitialSourcePlan C R)
    (T : PacketTargets C P.working) (q : ℕ) :
    ‖fun j : Fin n => T.point q (Fin.castAdd k j)‖ ≤ 1 := by
  have hcomplex := P.ordinary_norm_le_one
    (P.working.ordinary.closure_inside (subset_closure (T.ordinary_range q)))
  apply (pi_norm_le_iff_of_nonneg zero_le_one).2
  intro j
  have h := (norm_le_pi_norm (fun l : Fin n =>
    (T.point q (Fin.castAdd k l) : ℂ)) j).trans hcomplex
  simpa only [Complex.norm_real] using h

/-- The forward backstep guard places the actual working anchor in every
root-band room. Source: 03-separation.tex:78–112. -/
theorem PacketTest.root_anchor_room {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (j : Fin m) (hroot : j.val = 0) (sign : Bool) :
    (T.workingAnchor : ℂ) ∈ (T.geometry.room sign j).domain :=
  T.root_ray_of_anchor_le j hroot sign le_rfl

#print axioms PacketTargets.affine_free_scale
#print axioms PacketTargets.single_anchor_diverges
#print axioms PacketTargets.single_anchor_free_eventually
#print axioms PacketTargets.initial_source_ordinary_unit
#print axioms PacketTest.root_anchor_room

end Hilbert16.Blueprint
