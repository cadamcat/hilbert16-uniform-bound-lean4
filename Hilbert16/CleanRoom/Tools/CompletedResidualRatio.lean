import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundedResidual
import Hilbert16.CleanRoom.BoundedTransfer
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.OrdinaryColumns
import Hilbert16.CleanRoom.ResidualPartials
import Hilbert16.CleanRoom.ResidualTransfer
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
/-! # The normalized derivative on a tracking reference regime -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m k n d r : ℕ} {F : FlagSignature m k} {b : Space (n+1)}
  {p : Promotion n m k} {P : RealPacketField T F (n+1) b}
  {B : PacketRegimeWitness P.core} {node : Fin r ↪o Fin m}
  {j : Fin n}

set_option maxHeartbeats 6000000 in
/-- The limiting terminal background derivative is unchanged by a
tracking displacement. Consequently the normalized logarithmic
partial has the same limit. The direct bound is eventually one:
for the empty chain it is exact, and a nonempty scale product
becomes arbitrarily large. -/
theorem soleChain.bounded_transfer_ratio
    (h : soleChain F p node B.point P.core.realDomain (Fin.castAdd k j.castSucc)
      (fun i y => P.core.realBackgroundFunction y i) True)
    (bounded : p.residual = .bounded j)
    (dep : ∀ i, node i ∉ range F.freeNode)
    (first : ∀ i : Fin r, i.val = 0 → |p.exponent (node i)| = 1)
    (adj : ∀ i j : Fin r, j.val = i.val + 1 → |F.coefficient (node i) (node j)| = 1)
    (unit : r = 0 → |p.remainder j.castSucc| = 1)
    (base : Fin d → Space ((n+1)+k) → ℝ)
    (partialLimit : ∀ i, i ∉ range F.freeNode → TrackedPartial B i)
    (test : Tendsto (fun t =>
      |fderiv ℝ (Real.log ∘ p.width.formula.eval base P.scale) (B.point t)
        (Pi.single (Fin.castAdd k j.castSucc) 1)| /
      ∏ i, P.scale (B.point t) (node i)) atTop (𝓝 1))
    {x : ℕ → Space ((n+1)+k)} {s : ℕ → ℕ} (tr : Tracks B.point b x s)
    (inside : ∀ᶠ t in atTop, x t ∈ P.core.realDomain)
    (large : ∀ i, Tendsto (fun t => P.scale (x t) i) atTop atTop) :
    (Tendsto (fun t =>
      |fderiv ℝ (Real.log ∘ p.width.formula.eval base P.scale) (x t)
        (Pi.single (Fin.castAdd k j.castSucc) 1)| /
      ∏ i, P.scale (x t) (node i)) atTop (𝓝 1)) ∧
    ∀ᶠ t in atTop, 1 ≤ |fderiv ℝ (Real.log ∘ p.width.formula.eval base P.scale)
      (x t) (Pi.single (Fin.castAdd k j.castSucc) 1)| := by
  obtain ⟨d₀,hd⟩ := terminalFactor.common_limit partialLimit dep j
  have self : Tracks B.point b B.point id := Tracks.self tendsto_id B.ordinary_converges
  have ok : ∀ᶠ t in atTop, B.point t ∈ P.core.realDomain := Eventually.of_forall B.admissible
  have at_anchor := h.bounded_product bounded dep first adj unit base self.1 ok
    (self.tendsto_sub B.ordinary_converges)
  have one : d₀ = 1 := by
    refine tendsto_nhds_unique ((hd self ok).congr' ?_) test
    filter_upwards [at_anchor] with t ht
    have pos : 0 < ∏ i, P.scale (B.point t) (node i) := by
      refine Finset.prod_pos fun i _ => ?_
      rw [RealPacketField.scale_eq_real _ _ (B.admissible t),P.core.realScale_identity _ (B.admissible t)]
      exact Real.exp_pos _
    rw [ht,mul_div_cancel_left₀ _ pos.ne']
  have lim := hd tr inside
  rw [one] at lim
  have at_input := h.bounded_product bounded dep first adj unit base tr.1 inside
    (tr.tendsto_sub B.ordinary_converges)
  refine ⟨lim.congr' ?_,?_⟩
  · filter_upwards [at_input,inside] with t ht hx
    have pos : 0 < ∏ i, P.scale (x t) (node i) := by
      refine Finset.prod_pos fun i _ => ?_
      rw [RealPacketField.scale_eq_real _ _ hx,P.core.realScale_identity _ hx]
      exact Real.exp_pos _
    rw [ht,mul_div_cancel_left₀ _ pos.ne']
  · cases r with
    | zero =>
      filter_upwards [at_input] with t ht
      rw [ht]
      simp [terminalFactor]
    | succ r =>
      have scales : ∀ᶠ t in atTop, ∀ i : Fin (r+1), 2 ≤ P.scale (x t) (node i) :=
        eventually_all.mpr fun i => (large (node i)).eventually (eventually_ge_atTop _)
      filter_upwards [at_input,scales,lim.eventually (lt_mem_nhds (by norm_num : (1/2 : ℝ)<1))] with t ht hs low
      have tail : 1 ≤ ∏ i : Fin r, P.scale (x t) (node i.succ) := by
        exact Finset.prod_induction _ (fun z : ℝ => 1 ≤ z)
          (fun _ _ ha hb => ha.trans (le_mul_of_one_le_right (zero_le_one.trans ha) hb))
          le_rfl fun i _ => (by norm_num : (1:ℝ) ≤ 2).trans (hs i.succ)
      have prod : 2 ≤ ∏ i : Fin (r+1), P.scale (x t) (node i) := by
        rw [Fin.prod_univ_succ]
        exact (hs 0).trans (le_mul_of_one_le_right (by linarith [hs 0]) tail)
      rw [ht]
      nlinarith [mul_nonneg (sub_nonneg.mpr prod) (sub_nonneg.mpr low.le)]

#print axioms soleChain.bounded_transfer_ratio

end Hilbert16.CleanRoom
