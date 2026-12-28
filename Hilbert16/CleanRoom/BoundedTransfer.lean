import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundedResidual
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.OrdinaryColumns
import Hilbert16.CleanRoom.ResidualPartials
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedBackground
import Hilbert16.CleanRoom.TrackedRegime
/-! # The direct bound at a later hit

Use the normalized derivative test at the prescribed anchors only.
The terminal background has the same limiting derivative at the
tracked inputs. The scale product at these inputs is eventually at
least one, with no comparison to the product at the initial anchors.
Source: `05-elimination.tex:120–175,319–332,354–372`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n d r : ℕ} {F : FlagSignature m k} {b : Space (n + 1)}
  {p : Promotion n m k} {P : RealPacketField T F (n + 1) b}
  {B : PacketRegimeWitness P.core} {node : Fin r ↪o Fin m}
  {j : Fin n}

theorem terminalFactor.common_limit
    (partialLimit : ∀ i, i ∉ range F.freeNode → TrackedPartial B i)
    (dep : ∀ i, node i ∉ range F.freeNode) (j : Fin n) :
    ∃ d : ℝ, ∀ {y : ℕ → Space ((n + 1) + k)} {s : ℕ → ℕ},
      Tracks B.point b y s → (∀ᶠ t in atTop, y t ∈ P.core.realDomain) →
      Tendsto (fun t => terminalFactor (Target.backgroundPartial P.core (y t)
        (Pi.single (Fin.castAdd k j.castSucc) 1)) node) atTop (𝓝 d) := by
  cases r with
  | zero => exact ⟨1, fun _ _ => tendsto_const_nhds⟩
  | succ r =>
    obtain ⟨d, hd⟩ := partialLimit _ (dep (Fin.last r)) j.castSucc
    exact ⟨|d|, fun tr inside => (hd tr inside).abs⟩

theorem scale_product_lower {a : ℕ → Space m}
    (large : ∀ i, Tendsto (fun t => a t i) atTop atTop) (node : Fin r ↪o Fin m) :
    ∀ᶠ t in atTop, 1 ≤ ∏ i, a t (node i) := by
  have above : ∀ᶠ t in atTop, ∀ i, 1 ≤ a t i :=
    eventually_all.mpr fun i => (large i).eventually (eventually_ge_atTop _)
  filter_upwards [above] with t ht
  exact Finset.prod_induction _ (fun z : ℝ => 1 ≤ z)
    (fun _ _ ha hb => ha.trans (le_mul_of_one_le_right (zero_le_one.trans ha) hb))
    le_rfl fun _ _ => ht _

theorem soleChain.bounded_transfer
    (h : soleChain F p node B.point P.core.realDomain (Fin.castAdd k j.castSucc)
      (fun i y => P.core.realBackgroundFunction y i) True)
    (bounded : p.residual = .bounded j)
    (dep : ∀ i, node i ∉ range F.freeNode)
    (first : ∀ i : Fin r, i.val = 0 → |p.exponent (node i)| = 1)
    (adj : ∀ i j : Fin r, j.val = i.val + 1 → |F.coefficient (node i) (node j)| = 1)
    (unit : r = 0 → |p.remainder j.castSucc| = 1)
    (base : Fin d → Space ((n + 1) + k) → ℝ)
    (partialLimit : ∀ i, i ∉ range F.freeNode → TrackedPartial B i)
    (test : Tendsto (fun t =>
      |fderiv ℝ (Real.log ∘ p.width.formula.eval base P.scale) (B.point t)
        (Pi.single (Fin.castAdd k j.castSucc) 1)| /
      ∏ i, P.scale (B.point t) (node i)) atTop (𝓝 1))
    {x : ℕ → Space ((n + 1) + k)} {s : ℕ → ℕ} (tr : Tracks B.point b x s)
    (inside : ∀ᶠ t in atTop, x t ∈ P.core.realDomain)
    (large : ∀ i, Tendsto (fun t => P.scale (x t) i) atTop atTop) :
    ∀ᶠ t in atTop, 1 / 2 ≤ |fderiv ℝ (Real.log ∘ p.width.formula.eval base P.scale)
      (x t) (Pi.single (Fin.castAdd k j.castSucc) 1)| := by
  obtain ⟨d, hd⟩ := terminalFactor.common_limit partialLimit dep j
  have self : Tracks B.point b B.point id := Tracks.self tendsto_id B.ordinary_converges
  have ok : ∀ᶠ t in atTop, B.point t ∈ P.core.realDomain := Eventually.of_forall B.admissible
  have at_anchor := h.bounded_product bounded dep first adj unit base self.1 ok
    (self.tendsto_sub B.ordinary_converges)
  have one : d = 1 := by
    refine tendsto_nhds_unique ((hd self ok).congr' ?_) test
    filter_upwards [at_anchor] with t ht
    have pos : 0 < ∏ i, P.scale (B.point t) (node i) := by
      refine Finset.prod_pos fun i _ => ?_
      rw [RealPacketField.scale_eq_real _ _ (B.admissible t), P.core.realScale_identity _ (B.admissible t)]
      exact Real.exp_pos _
    rw [ht, mul_div_cancel_left₀ _ pos.ne']
  have lim := hd tr inside
  rw [one] at lim
  have at_input := h.bounded_product bounded dep first adj unit base tr.1 inside
    (tr.tendsto_sub B.ordinary_converges)
  filter_upwards [at_input, scale_product_lower large node,
    lim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with t hx ht low
  rw [hx]
  exact low.le.trans (le_mul_of_one_le_left (le_trans (by norm_num) low.le) ht)

#print axioms terminalFactor.common_limit
#print axioms scale_product_lower
#print axioms soleChain.bounded_transfer

end Hilbert16.CleanRoom
