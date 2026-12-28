import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.UnboundedFloorReplay
import Hilbert16.CleanRoom.Tools.UnboundedVisible
/-! # The unbounded transverse branch in the exact and negligible modes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X Z : Endpoint source}

/-- If the quotient by a positive power of a visible width has a
nonzero limit, the original samples cannot be negligible. -/
theorem visible_of_transverse_limit {δ : NumericalWidth} {v w : ℕ → ℝ} {p : ℕ} {c : ℝ}
    (visible : Visible δ w) (hc : c ≠ 0)
    (lim : Tendsto (fun a => v a / |w a| ^ p) atTop (𝓝 c)) : Visible δ v := by
  obtain ⟨K,hK,bound⟩ := visible
  have pos : 0 < |c| / 2 := half_pos (abs_pos.mpr hc)
  have nonzero := (lim.abs.eventually (lt_mem_nhds (half_lt_self (abs_pos.mpr hc))))
  refine ⟨K*p+1,Nat.succ_pos _,?_⟩
  filter_upwards [bound,nonzero,δ.tends_zero.eventually (gt_mem_nhds pos)] with a hw hq hδ
  have wpos : 0 < |w a| := (pow_pos (δ.positive a) K).trans_le hw
  have hpow : δ.value a ^ (K*p) ≤ |w a| ^ p := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_pos (δ.positive a) K).le hw p
  have hquot : |c| / 2 * |w a| ^ p ≤ |v a| := by
    rw [abs_div,abs_of_pos (pow_pos wpos p)] at hq
    exact (lt_div_iff₀ (pow_pos wpos p)).mp hq |>.le
  calc
    δ.value a ^ (K*p+1) = δ.value a * δ.value a ^ (K*p) := by rw [pow_succ,mul_comm]
    _ ≤ (|c| / 2) * |w a| ^ p :=
      mul_le_mul hδ.le hpow (pow_nonneg (δ.positive a).le _) pos.le
    _ ≤ |v a| := hquot

/-- A transverse floor in the negligible mode is visible at that mode's
own floor on the selected physical sample clock. -/
theorem transverse.coarse_visible {δ θ : NumericalWidth} {s : ℕ → ℕ} {w : ℕ → ℝ}
    (h : transverse (.coarse δ) s w θ) :
    ∃ hs : StrictMono s, Visible (alongFloor δ s hs) w := by
  rcases h.2 with impossible | ⟨δ',hs,mode,vis⟩
  · cases impossible
  · rcases mode with impossible | eq
    · cases impossible
    · cases eq
      exact ⟨hs,vis⟩

/-- The nonzero Taylor reading at the actual physical hits contradicts
the zero and negligible requests. The latter uses visibility at the
original floor, transported to exactly the selected clock. -/
theorem unbounded_nonvisible_contradiction {i : Fin (X.d+1)} {p : ℕ}
    {mode : Mode} {s t : ℕ → ℕ} {w : ℕ → ℝ} {θ : NumericalWidth}
    (ask : asks X i mode) (only : ∀ δ, mode ≠ .visible δ)
    (transverse : transverse mode s w θ) (ht : StrictMono t)
    {c : ℝ} (hc : c ≠ 0)
    (lim : Tendsto (fun a => X.samples i (s (t a)) / |w (t a)| ^ p) atTop (𝓝 c)) : False := by
  cases mode with
  | zeros =>
    have zero : ∀ a, X.samples i (s (t a)) / |w (t a)| ^ p = 0 := by
      intro a
      rw [ask,zero_div]
    simp_rw [zero] at lim
    exact hc (tendsto_nhds_unique lim tendsto_const_nhds)
  | visible δ => exact only δ rfl
  | coarse δ =>
    obtain ⟨hs,vis⟩ := transverse.coarse_visible
    have visible := visible_of_transverse_limit (vis.reindex t ht) hc
      (show Tendsto (fun a => (X.samples i ∘ s ∘ t) a / |(w ∘ t) a| ^ p) atTop (𝓝 c) from lim)
    exact visible.not_negligible (negligible_reindex (negligible_reindex ask s hs) t ht)

/-- A Taylor replay at original physical hits suffices for the two
nonvisible branches, independently of any output-chart realization. -/
theorem unbounded_nonvisible_of_limit {i : Fin (X.d+1)} {p : ℕ}
    {mode : Mode} {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ} {w : ℕ → ℝ} {θ : NumericalWidth}
    (act : active X i mode p) (only : ∀ δ, mode ≠ .visible δ)
    (call : centerCall X i p mode Z j l s w θ) (visible : Visible θ (Z.samples j))
    (output : VisibleOutput Z j) (unbounded : ¬ boundedRatio Z j l w)
    (limit : ∃ (t : ℕ → ℕ) (c : ℝ), StrictMono t ∧ c ≠ 0 ∧
      Tendsto (fun a => X.samples i (s (t a)) / |w (t a)| ^ p) atTop (𝓝 c)) :
    answer X i mode := by
  have transverse := transverse_of_unbounded j l call.1.2.2.2.1 mode s w θ call.2.1 visible output unbounded
  obtain ⟨t,c,ht,hc,lim⟩ := limit
  exact False.elim (unbounded_nonvisible_contradiction act.1 only transverse ht hc lim)

#print axioms visible_of_transverse_limit
#print axioms transverse.coarse_visible
#print axioms unbounded_nonvisible_of_limit

end Hilbert16.CleanRoom.InductionCases
