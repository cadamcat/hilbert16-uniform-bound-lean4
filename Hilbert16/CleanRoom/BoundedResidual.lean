import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ResidualLog
import Hilbert16.CleanRoom.ResidualPartials
import Hilbert16.CleanRoom.ResidualProduct
import Hilbert16.CleanRoom.ResidualRows
import Hilbert16.CleanRoom.StartComparison
/-! # The bounded residual at the actual inputs

At a direct occurrence the affine remainder supplies the derivative.
For a nonempty chain divide out the current scales. The remaining
factor is the ordinary derivative of the last background.
Source: `02-flags.tex:159–188`, `05-elimination.tex:138–175,354–372`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n d r : ℕ} {F : FlagSignature m k} {b : Space (n + 1)}
  {p : Promotion n m k} {P : RealPacketField T F (n + 1) b}
  {a : ℕ → Space ((n + 1) + k)} {node : Fin r ↪o Fin m}
  {j : Fin n}

def terminalFactor (g : Space m) : {r : ℕ} → (Fin r ↪o Fin m) → ℝ
  | 0, _ => 1
  | r + 1, nodes => |g (nodes (Fin.last r))|

theorem soleChain.bounded_product
    (h : soleChain F p node a P.core.realDomain (Fin.castAdd k j.castSucc)
      (fun i y => P.core.realBackgroundFunction y i) True)
    (bounded : p.residual = .bounded j)
    (dep : ∀ i, node i ∉ range F.freeNode)
    (first : ∀ i : Fin r, i.val = 0 → |p.exponent (node i)| = 1)
    (adj : ∀ i j : Fin r, j.val = i.val + 1 → |F.coefficient (node i) (node j)| = 1)
    (unit : r = 0 → |p.remainder j.castSucc| = 1)
    (base : Fin d → Space ((n + 1) + k) → ℝ)
    {x : ℕ → Space ((n + 1) + k)} {s : ℕ → ℕ} (ht : Tendsto s atTop atTop)
    (inside : ∀ᶠ i in atTop, x i ∈ P.core.realDomain)
    (near : Tendsto (fun i => x i - a (s i)) atTop (𝓝 0)) :
    ∀ᶠ t in atTop,
      |fderiv ℝ (Real.log ∘ p.width.formula.eval base P.scale) (x t)
        (Pi.single (Fin.castAdd k j.castSucc) 1)| =
      (∏ i, P.scale (x t) (node i)) *
        terminalFactor (Target.backgroundPartial P.core (x t)
          (Pi.single (Fin.castAdd k j.castSucc) 1)) node := by
  filter_upwards [inside, h.background_rows bounded ht inside near] with t hx last
  have eq := Target.ordinary_direction P.core hx j.castSucc
  have pos (i : Fin m) : 0 < P.core.realScaleFunction (x t) i := by
    rw [P.core.realScale_identity _ hx]
    exact Real.exp_pos _
  rw [p.log_ordinary P base hx, RealPacketField.scale_eq_real _ _ hx]
  cases r with
  | zero =>
    rw [h.empty_sum eq last, neg_zero, add_zero, abs_neg, unit rfl]
    simp [terminalFactor]
  | succ r =>
    rw [h.2.2.2.1 j bounded (Nat.succ_pos _), neg_zero, zero_add, abs_neg]
    exact soleChain.product dep (first 0 rfl) adj h eq last pos

theorem terminalFactor.tendsto {g : Space m} {u : ℕ → Space m}
    (hu : ∀ i, Tendsto (fun t => u t i) atTop (𝓝 (g i))) (nodes : Fin r ↪o Fin m) :
    Tendsto (fun t => terminalFactor (u t) nodes) atTop (𝓝 (terminalFactor g nodes)) := by
  cases r with
  | zero => exact tendsto_const_nhds
  | succ r => exact (hu _).abs

#print axioms soleChain.bounded_product
#print axioms terminalFactor.tendsto

end Hilbert16.CleanRoom
